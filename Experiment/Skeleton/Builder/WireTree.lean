import Experiment.Skeleton.Builder.WireNode
import Experiment.Skeleton.Builder.ChildEdges
import Experiment.Skeleton.Builder.Induction

namespace Veir.SkeletonPrototype.RecursiveMaterializer

variable {Code : Type} [HasOpInfo Code]

/-- The existing wiring fold, started at an arbitrary structural path. -/
def wireAt (source : Operation Code) (layout : OperationLayout) (path : OpPath) : BuildM Code Unit :=
  source.fold (wiringAlgebra layout) path

theorem wireAt_mk (label : Label Code) (regions : List (Region (Operation Code)))
    (layout : OperationLayout) (path : OpPath) :
    wireAt (.mk label regions) layout path = (do
      nodeAction layout label path
      forM (childEdges regions) (fun (step, child) => wireAt child layout (path ++ [step]))) := by
  rw [childEdges_forM regions (fun step child => wireAt child layout (path ++ [step]))]
  simp [wireAt, Operation.fold, wiringAlgebra, nodeAction, foldRegions_eq_map,
    List.zipIdx_map, List.forM_map, bind_assoc]

def EmptyBelow (full : Operation Code) (p : Placement) (ctx : WfIRContext Code) (path : OpPath) : Prop :=
  ∀ suffix op, full.at (path ++ suffix) = some op →
    (p.operation (path ++ suffix)).getOperands! ctx.raw = #[] ∧
    (p.operation (path ++ suffix)).getSuccessors! ctx.raw = #[]

def CompleteBelow (full : Operation Code) (p : Placement) (ctx : WfIRContext Code) (path : OpPath) : Prop :=
  ∀ suffix op, full.at (path ++ suffix) = some op → ReferencesAt ctx p (path ++ suffix) op

structure WiredBelow (full : Operation Code) (p : Placement) (path : OpPath)
    (before after : WfIRContext Code) : Prop where
  frame : StaticFrame before after
  complete : CompleteBelow full p after path
  outside : ∀ other op, full.at other = some op → ¬path.IsPrefix other →
    (p.operation other).getOperands! after.raw = (p.operation other).getOperands! before.raw ∧
    (p.operation other).getSuccessors! after.raw = (p.operation other).getSuccessors! before.raw

theorem ReferencesAt.unchanged {before after : WfIRContext Code} {p : Placement} {path op}
    (h : ReferencesAt before p path op)
    (same : (p.operation path).getOperands! after.raw = (p.operation path).getOperands! before.raw ∧
      (p.operation path).getSuccessors! after.raw = (p.operation path).getSuccessors! before.raw) :
    ReferencesAt after p path op := ⟨same.1.trans h.operands, same.2.trans h.successors⟩

private theorem child_not_prefix {parent : OpPath} {a b : Step} {suffix : OpPath} (different : a ≠ b) :
    ¬(parent ++ [a]).IsPrefix (parent ++ [b] ++ suffix) := by
  simpa [List.append_assoc] using different

attribute [local simp] StateT.run StateT.bind StateT.get StateT.set StateT.pure StateT.lift
  bind pure get getThe MonadState.get MonadStateOf.get set MonadStateOf.set
  Except.pure Except.bind throw throwThe MonadExceptOf.throw

/-- One sibling induction for the pure immediate-edge list. Separation is a
fixed property of those structural steps, never a mutable visited set. -/
theorem wire_children_spec (edges : List (Step × Operation Code)) (layout : OperationLayout)
    (full : Operation Code) (parent : OpPath)
    (distinct : edges.Pairwise (fun a b => a.1 ≠ b.1))
    {initial ctx : WfIRContext Code} (frame : StaticFrame initial ctx)
    (each : ∀ edge ∈ edges, ∀ before : WfIRContext Code, StaticFrame initial before →
      EmptyBelow full (proofPlacement layout) before (parent ++ [edge.1]) →
      ∃ out, (wireAt edge.2 layout (parent ++ [edge.1])).run before = .ok ((), out) ∧
        WiredBelow full (proofPlacement layout) (parent ++ [edge.1]) before out)
    (empty : ∀ edge ∈ edges, EmptyBelow full (proofPlacement layout) ctx (parent ++ [edge.1])) :
    ∃ out, (forM edges (fun edge : Step × Operation Code => wireAt edge.2 layout (parent ++ [edge.1]))).run ctx = .ok ((), out) ∧
      StaticFrame ctx out ∧
      (∀ edge ∈ edges, CompleteBelow full (proofPlacement layout) out (parent ++ [edge.1])) ∧
      (∀ other op, full.at other = some op → (∀ edge ∈ edges, ¬(parent ++ [edge.1]).IsPrefix other) →
        ((proofPlacement layout).operation other).getOperands! out.raw = ((proofPlacement layout).operation other).getOperands! ctx.raw ∧
        ((proofPlacement layout).operation other).getSuccessors! out.raw = ((proofPlacement layout).operation other).getSuccessors! ctx.raw) := by
  induction edges generalizing ctx with
  | nil => exact ⟨ctx, by simp, .refl _, by simp, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
  | cons edge rest ih =>
    obtain ⟨headCtx, headRun, headProof⟩ := each edge (by simp) ctx frame (empty edge (by simp))
    have separate := List.pairwise_cons.mp distinct
    have nextEmpty : ∀ next ∈ rest, EmptyBelow full (proofPlacement layout) headCtx (parent ++ [next.1]) := by
      intro next hn suffix op hp
      have same := headProof.outside _ op hp (child_not_prefix (separate.1 next hn))
      have old := empty next (by simp [hn]) suffix op hp
      exact ⟨same.1.trans old.1, same.2.trans old.2⟩
    obtain ⟨out, tailRun, tailFrame, complete, outside⟩ := ih separate.2 (frame.trans headProof.frame)
      (fun child hm before frame empty => each child (by simp [hm]) before frame empty) nextEmpty
    refine ⟨out, ?_, headProof.frame.trans tailFrame, ?_, ?_⟩
    · cases edge
      simp only [StateT.run] at headRun tailRun
      simp [headRun, tailRun]
    · intro child hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · intro suffix op hp
        apply (headProof.complete suffix op hp).unchanged
        exact outside _ op hp (fun next hn => child_not_prefix (Ne.symm (separate.1 next hn)))
      · exact complete child hm
    · intro other op hp absent
      have a := headProof.outside other op hp (absent edge (by simp))
      have b := outside other op hp (fun next hn => absent next (by simp [hn]))
      exact ⟨b.1.trans a.1, b.2.trans a.2⟩

end Veir.SkeletonPrototype.RecursiveMaterializer
