import Experiment.Skeleton.Builder.ReferenceArrays

namespace Veir.SkeletonPrototype.RecursiveMaterializer

variable {Code : Type} [HasOpInfo Code]

structure ReferencesAt (ctx : WfIRContext Code) (p : Placement) (path : OpPath) (op : Operation Code) : Prop where
  operands : (p.operation path).getOperands! ctx.raw = op.label.operands.map p.value
  successors : (p.operation path).getSuccessors! ctx.raw = op.label.successors.map p.block

/-- The node-local prefix of `wiringAlgebra`, before visiting children. -/
def nodeAction (layout : OperationLayout) (label : Label Code) (path : OpPath) : BuildM Code Unit := do
  let op ← require "missing operation" (layout.at path)
  label.operands.forM (pushValue layout op.pointer)
  label.successors.forM (pushSuccessor layout op.pointer)

attribute [local simp] StateT.run StateT.bind StateT.get StateT.set StateT.pure StateT.lift
  bind pure get getThe MonadState.get MonadStateOf.get set MonadStateOf.set
  Except.pure Except.bind throw throwThe MonadExceptOf.throw

theorem wire_node_spec {source : Operation Code} {layout : OperationLayout}
    (domain : LayoutDomain source layout) (valid : ReferencesInBounds source)
    {initial ctx : WfIRContext Code}
    (shape : (proofPlacement layout).Realizes initial (eraseReferences source))
    (frame : StaticFrame initial ctx) {path : OpPath} {op : Operation Code}
    (hp : source.at path = some op)
    (empty : ((proofPlacement layout).operation path).getOperands! ctx.raw = #[] ∧
      ((proofPlacement layout).operation path).getSuccessors! ctx.raw = #[]) :
    ∃ out, (nodeAction layout op.label path).run ctx = .ok ((), out) ∧ StaticFrame ctx out ∧
      ReferencesAt out (proofPlacement layout) path op ∧
      (∀ other : OperationPtr, other ≠ (proofPlacement layout).operation path →
        other.getOperands! out.raw = other.getOperands! ctx.raw ∧
        other.getSuccessors! out.raw = other.getSuccessors! ctx.raw) := by
  have nodePresent : (layout.at path).isSome := by rw [← domain.operations]; simp [hp]
  obtain ⟨node, nodeLookup⟩ := Option.isSome_iff_exists.mp nodePresent
  have ptr := proofPlacement_operation nodeLookup
  have old := shape.operations path (eraseReferences op) (by simp [eraseReferences_at, hp])
  have nodeIn := frame.bounds (.operation _) old.inBounds
  have refs := valid path op hp
  have valueBounds : ∀ ref ∈ op.label.operands.toList, ((proofPlacement layout).value ref).InBounds ctx.raw := by
    intro ref hr
    apply frame.bounds (.value _)
    exact represented_value_inBounds shape (by rw [eraseReferences_valueType]; exact refs.1 ref (by simpa using hr))
  obtain ⟨valuesCtx, valuesRun, valuesFrame, operands, sameSuccessors, otherOperands⟩ :=
    wire_values_spec op.label.operands.toList layout (proofPlacement layout)
      (fun ref hr => domain.value_lookup (refs.1 ref (by simpa using hr)))
      ctx _ nodeIn valueBounds
  have successorBounds : ∀ ref ∈ op.label.successors.toList,
      ((proofPlacement layout).block ref).InBounds valuesCtx.raw := by
    intro ref hr
    obtain ⟨block, hb⟩ := Option.isSome_iff_exists.mp (refs.2 ref (by simpa using hr))
    have oldBlock := shape.blocks ref ⟨block.arguments, block.operations.map eraseReferences⟩
      (by simp [eraseReferences_blockAt, hb])
    exact (frame.trans valuesFrame).bounds (.block _) oldBlock.inBounds
  have successorLookup : ∀ ref ∈ op.label.successors.toList,
      ∃ block, layout.blockAt ref = some block ∧ block.pointer = (proofPlacement layout).block ref := by
    intro ref hr
    have present : (layout.blockAt ref).isSome := by rw [← domain.blocks]; exact refs.2 ref (by simpa using hr)
    obtain ⟨block, hb⟩ := Option.isSome_iff_exists.mp present
    exact ⟨block, hb, (proofPlacement_block hb).symm⟩
  obtain ⟨out, successorsRun, successorsFrame, successors, sameOperands, otherSuccessors⟩ :=
    wire_successors_spec op.label.successors.toList layout (proofPlacement layout) successorLookup
      valuesCtx _ (valuesFrame.bounds (.operation _) nodeIn) successorBounds
  refine ⟨out, ?_, valuesFrame.trans successorsFrame, ?_, ?_⟩
  · simp only [StateT.run, List.forM_eq_forM] at valuesRun successorsRun
    simp [nodeAction, require, nodeLookup, ← ptr, array_forM_list, valuesRun, successorsRun]
  · exact ⟨by simpa [empty.1, ← Array.toList_map] using (sameOperands _).trans operands,
      by simpa [sameSuccessors, empty.2, ← Array.toList_map] using successors⟩
  · intro other hn
    exact ⟨(sameOperands other).trans (otherOperands other hn),
      (otherSuccessors other hn).trans (sameSuccessors other)⟩

end Veir.SkeletonPrototype.RecursiveMaterializer
