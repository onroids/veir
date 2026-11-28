import Experiment.Skeleton.Builder.Containment
import Experiment.Skeleton.Builder.MetadataReads

namespace Veir.SkeletonPrototype.Builder
variable {Code : Type} [IsOpCode Code] {s : Operation Code}

theorem operation_metadata (hp : s.at path = some op) :
    let ptr := (index s).placement.operation path
    (ptr.getOpType! (ofSkeleton s), ptr.getAttributes! (ofSkeleton s),
      ptr.getResultTypes! (ofSkeleton s), ptr.getRegions! (ofSkeleton s)) =
    (op.label.code, op.label.attributes, op.label.results,
      (List.range op.regions.length).toArray.map (fun i => (index s).placement.region ⟨path, i⟩)) := by
  dsimp only
  rw [metadata_raw, operation_read! s (by simp [hp])]
  simp [rawOperation, hp, Array.ext_iff]

theorem operation_properties (hp : s.at path = some op) :
    ((index s).placement.operation path).getProperties! (ofSkeleton s) op.label.code = op.label.properties := by
  rw [show op = (s.at path).getD s by simp [hp]]
  rw [properties_raw, operation_read! s (by simp [hp])]
  simp [rawOperation]

theorem operation_references (hp : s.at path = some op) :
    let ptr := (index s).placement.operation path
    ptr.getOperands! (ofSkeleton s) = op.label.operands.map (index s).placement.value ∧
    ptr.getSuccessors! (ofSkeleton s) = op.label.successors.map (index s).placement.block := by
  simp [operands_raw, successors_raw, operation_read! s (path := path) (by simp [hp]),
    rawOperation, hp, Array.ext_iff]

theorem block_arguments (hp : s.blockAt path = some b) :
    ((index s).placement.block path).getArgumentTypes! (ofSkeleton s) = b.arguments := by
  rw [arguments_raw, block_read! s (by simp [hp])]
  simp [rawBlock, hp, Array.ext_iff]

theorem result_metadata (s : Operation Code) {u : OpResultPtr} (h : u.InBounds (ofSkeleton s)) :
    u.getOwner! (ofSkeleton s) = u.op ∧ u.getIndex! (ofSkeleton s) = u.index := by
  rcases u with ⟨owner, i⟩
  obtain ⟨hop, hi⟩ := OpResultPtr.inBounds_def.mp h
  obtain ⟨path, op, hp, he⟩ := operation_cases s hop
  rw [← OperationPtr.getNumResults!_eq_getNumResults hop] at hi
  dsimp only at he hi; subst owner
  have hib : i < op.label.results.size := by
    simpa [numResults_raw, operation_read! s (path := path) (by simp [hp]), rawOperation, hp] using hi
  have hr := result_metadata_raw (ofSkeleton s) ⟨(index s).placement.operation path, i⟩
  rw [operation_read! s (by simp [hp])] at hr
  simpa [rawOperation, hp, hib, Prod.mk.injEq] using hr

theorem argument_metadata (s : Operation Code) {u : BlockArgumentPtr} (h : u.InBounds (ofSkeleton s)) :
    u.getOwner! (ofSkeleton s) = u.block ∧ u.getIndex! (ofSkeleton s) = u.index := by
  rcases u with ⟨owner, i⟩
  obtain ⟨hop, hi⟩ := BlockArgumentPtr.inBounds_def.mp h
  obtain ⟨path, b, hp, he⟩ := block_cases s hop
  rw [← BlockPtr.getNumArguments!_eq_getNumArguments hop] at hi
  dsimp only at he hi; subst owner
  have hib : i < b.arguments.size := by
    simpa [numArguments_raw, block_read! s (path := path) (by simp [hp]), rawBlock, hp] using hi
  have hr := argument_metadata_raw (ofSkeleton s) ⟨(index s).placement.block path, i⟩
  rw [block_read! s (by simp [hp])] at hr
  simpa [rawBlock, hp, hib, Prod.mk.injEq] using hr

end Veir.SkeletonPrototype.Builder
