import Experiment.Skeleton.Builder.StaticFrame
import Experiment.Skeleton.Builder.LayoutLemmas

namespace Veir.SkeletonPrototype.RecursiveMaterializer

variable {Code : Type} [HasOpInfo Code]
variable {source : Operation Code} {layout : OperationLayout} {p : Placement} {ctx : WfIRContext Code}

/-- Erasure changes uses, never the types or locations of definitions. -/
theorem eraseReferences_valueType (s : Operation Code) (ref : ValueRef) :
    (eraseReferences s).valueType ref = s.valueType ref := by
  cases ref with
  | argument path i =>
    simp only [Operation.valueType, eraseReferences_blockAt]
    cases s.blockAt path <;> simp
  | result path i =>
    simp only [Operation.valueType, eraseReferences_at]
    cases s.at path with
    | none => simp
    | some op => cases op; simp [eraseReferences_mk, Operation.label]

theorem represented_value_inBounds (shape : p.Realizes ctx source)
    (valid : (source.valueType ref).isSome) : (p.value ref).InBounds ctx.raw := by
  obtain ⟨type, ht⟩ := Option.isSome_iff_exists.mp valid
  cases ref with
  | argument path i =>
    obtain ⟨block, hb, hi⟩ := Option.bind_eq_some_iff.mp ht
    have obs := shape.blocks path block hb
    simp only [Placement.value]
    grind [BlockRealizes, ValuePtr.InBounds, BlockArgumentPtr.inBounds_def]
  | result path i =>
    obtain ⟨op, ho, hi⟩ := Option.bind_eq_some_iff.mp ht
    have obs := shape.operations path op ho
    simp only [Placement.value]
    grind [OperationRealizes, ValuePtr.InBounds, OpResultPtr.inBounds_def]

theorem LayoutDomain.value_lookup (domain : LayoutDomain source layout)
    (valid : (source.valueType ref).isSome) : layout.value ref = some ((proofPlacement layout).value ref) := by
  obtain ⟨type, ht⟩ := Option.isSome_iff_exists.mp valid
  cases ref with
  | argument path i =>
    obtain ⟨block, hb, _⟩ := Option.bind_eq_some_iff.mp ht
    have present : (layout.blockAt path).isSome := by rw [← domain.blocks]; simp [hb]
    obtain ⟨node, hn⟩ := Option.isSome_iff_exists.mp present
    simp [OperationLayout.value, Placement.value, proofPlacement_block hn, hn]
  | result path i =>
    obtain ⟨op, ho, _⟩ := Option.bind_eq_some_iff.mp ht
    have present : (layout.at path).isSome := by rw [← domain.operations]; simp [ho]
    obtain ⟨node, hn⟩ := Option.isSome_iff_exists.mp present
    simp [OperationLayout.value, Placement.value, proofPlacement_operation hn, hn]

/-- Static observations recover the unchanged public representation once every
operation's reference arrays have been filled. -/
theorem StaticFrame.restoreReferences {before after : WfIRContext Code}
    (frame : StaticFrame before after) (shape : p.Realizes before (eraseReferences source))
    (refs : ∀ path op, source.at path = some op →
      (p.operation path).getOperands! after.raw = op.label.operands.map p.value ∧
      (p.operation path).getSuccessors! after.raw = op.label.successors.map p.block) :
    p.Realizes after source := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨ops, regions, blocks⟩ := shape.injective
    refine ⟨?_, ?_, ?_⟩
    · intro a b ha hb he
      exact ops a b (by simpa [eraseReferences_at] using ha) (by simpa [eraseReferences_at] using hb) he
    · intro a b ha hb he
      exact regions a b (by rwa [eraseReferences_regionAt_isSome]) (by rwa [eraseReferences_regionAt_isSome]) he
    · intro a b ha hb he
      exact blocks a b (by rwa [eraseReferences_blockAt_isSome]) (by rwa [eraseReferences_blockAt_isSome]) he
  · intro path op hp
    have old := shape.operations path (eraseReferences op) (by simp [eraseReferences_at, hp])
    have references := refs path op hp
    cases op with
    | mk label regions =>
      simp only [eraseReferences_mk] at old
      exact ⟨frame.bounds (.operation _) old.inBounds,
        (frame.code _ old.inBounds).trans old.code,
        (frame.properties _ _ old.inBounds).trans old.properties,
        (frame.attributes _ old.inBounds).trans old.attributes,
        (frame.results _ old.inBounds).trans old.results,
        references.1, references.2, (frame.regions _ old.inBounds).trans (by simpa [Operation.regions] using old.regions)⟩
  · intro path region hp
    have old := shape.regions path ⟨region.blocks.map (fun b => ⟨b.arguments, b.operations.map eraseReferences⟩)⟩
      (by simp [eraseReferences_regionAt, hp])
    refine ⟨frame.bounds (.region _) old.inBounds,
      (frame.regionParent _ old.inBounds).trans old.parent, ?_⟩
    simpa using frame.blockChains old.blocks
  · intro path block hp
    have old := shape.blocks path ⟨block.arguments, block.operations.map eraseReferences⟩
      (by simp [eraseReferences_blockAt, hp])
    refine ⟨frame.bounds (.block _) old.inBounds,
      (frame.blockParent _ old.inBounds).trans old.parent,
      (frame.arguments _ old.inBounds).trans old.arguments, ?_⟩
    simpa using frame.opChains old.operations

end Veir.SkeletonPrototype.RecursiveMaterializer
