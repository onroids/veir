import Experiment.Skeleton.Builder.Allocate
import Experiment.Skeleton.Builder.Wire

namespace Veir.SkeletonPrototype.RecursiveMaterializer

variable {Code : Type} [HasOpInfo Code]

attribute [local simp] StateT.run StateT.bind StateT.get StateT.set StateT.pure StateT.lift
  bind pure get getThe MonadState.get MonadStateOf.get set MonadStateOf.set
  Except.pure Except.bind throw throwThe MonadExceptOf.throw

/-- Every bounded-reference skeleton builds from empty and independently
represents the original source, including forward references and cycles. -/
theorem build_spec (source : Operation Code) (valid : ReferencesInBounds source) :
    ∃ out root, build source = .ok (out, root) ∧ Represents out root source := by
  obtain ⟨allocated, layout, allocationRun, allocationProof⟩ := allocate_fromEmpty source
  have empty : EmptyBelow source (proofPlacement layout) allocated [] := by
    intro path op hp
    have old := allocationProof.shape.operations path (eraseReferences op) (by simpa [eraseReferences_at] using congrArg (Option.map eraseReferences) hp)
    cases op with
    | mk label regions =>
      exact ⟨by simpa [eraseReferences_mk, Operation.label] using old.operands,
        by simpa [eraseReferences_mk, Operation.label] using old.successors⟩
  obtain ⟨out, wiringRun, wiringProof⟩ := wire_subtree_spec allocationProof.domain valid
    allocationProof.shape source allocated [] (.refl _) rfl empty
  have finalShape := wiringProof.frame.restoreReferences allocationProof.shape (by
    intro path op hp
    have refs := wiringProof.complete path op hp
    exact ⟨refs.operands, refs.successors⟩)
  refine ⟨out, layout.pointer, ?_, valid, proofPlacement layout, ?_, finalShape⟩
  · have wireRun : wire source layout allocated = .ok ((), out) := wiringRun
    simp only [StateT.run] at allocationRun
    simp [build, allocationRun, wireRun]
  · simp [proofPlacement, OperationLayout.at]

/-- The public total interface bakes in the empty starting arena. The checked
implementation is retained internally; its error branch is unreachable here. -/
def buildTotal (source : Operation Code) (valid : ReferencesInBounds source) :
    WfIRContext Code × OperationPtr :=
  match result : build source with
  | .ok pair => pair
  | .error _ => False.elim (by
      obtain ⟨out, root, success, _⟩ := build_spec source valid
      rw [result] at success
      contradiction)

theorem buildTotal_run (source : Operation Code) (valid : ReferencesInBounds source) :
    build source = .ok (buildTotal source valid) := by
  unfold buildTotal
  split
  · rename_i pair hp
    exact hp
  · rename_i err hp
    obtain ⟨out, root, success, _⟩ := build_spec source valid
    rw [hp] at success
    contradiction

theorem buildTotal_spec (source : Operation Code) (valid : ReferencesInBounds source) :
    Represents (buildTotal source valid).1 (buildTotal source valid).2 source := by
  obtain ⟨out, root, success, represented⟩ := build_spec source valid
  unfold buildTotal
  split
  · rename_i pair hp
    have he : pair = (out, root) := by grind
    cases he
    exact represented
  · rename_i err hp
    rw [hp] at success
    contradiction

end Veir.SkeletonPrototype.RecursiveMaterializer
