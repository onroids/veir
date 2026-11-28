import Experiment.Skeleton.Builder.FieldBounds

namespace Veir.SkeletonPrototype.Builder
variable {Code : Type} [IsOpCode Code] {s : Operation Code}

theorem region_parent_iff (hp : s.at path = some op) {ptr : RegionPtr} (hb : ptr.InBounds (ofSkeleton s)) :
    ptr ∈ ((index s).placement.operation path).getRegions! (ofSkeleton s) ↔
      ptr.getParent! (ofSkeleton s) = some ((index s).placement.operation path) := by
  rw [regions_eq hp]
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := (by simpa using h : ∃ i, i < op.regions.length ∧ (index s).placement.region ⟨path,i⟩ = ptr)
    exact region_parent s (by simp [Operation.regionAt, hp, hi])
  · intro h
    obtain ⟨⟨owner, i⟩, r, hr, rfl⟩ := region_cases s hb
    obtain ⟨source, ho, hi⟩ := region_source_parent hr
    rw [region_parent s (by simp [hr])] at h
    have he := (placement_injective s).1 owner path (by simp [ho]) (by simp [hp]) (Option.some.inj h)
    subst owner
    rw [hp] at ho; cases ho
    simp only [Array.mem_map, List.mem_toArray, List.mem_range]
    exact ⟨i, (List.getElem?_eq_some_iff.mp hi).choose, rfl⟩

theorem region_at (hp : s.at path = some op) (hi : i < op.regions.length) :
    ((index s).placement.operation path).getRegion! (ofSkeleton s) i = (index s).placement.region ⟨path,i⟩ := by
  rw [← OperationPtr.getRegions!.getElem!_eq_getRegion!, regions_eq hp]
  simp [hi]

theorem numRegions_eq (hp : s.at path = some op) :
    ((index s).placement.operation path).getNumRegions! (ofSkeleton s) = op.regions.length := by
  rw [← OperationPtr.getRegions!.size_eq_getNumRegions!, regions_eq hp]; simp

theorem operation_wf (hs : ReferencesInBounds s) {ptr : OperationPtr} (hb : ptr.InBounds (ofSkeleton s)) :
    ptr.WellFormed (ofSkeleton s) hb := by
  obtain ⟨path, op, hp, rfl⟩ := operation_cases s hb
  refine {
    inBounds := operation_fields hs hp
    result_index := ?_
    result_owner := ?_
    operand_owner := ?_
    blockOperand_owner := ?_
    regions_unique := ?_
    region_parent := ?_
    opChain_of_parent_none := ?_ }
  · intro i hi; exact (result_metadata s (OperationPtr.getResult_inBounds _ hb i (by grind))).2
  · intro i hi; exact (result_metadata s (OperationPtr.getResult_inBounds _ hb i (by grind))).1
  · intro i hi; exact operand_owner (OperationPtr.getOpOperand_inBounds _ hb i (by grind))
  · intro i hi; exact successor_owner (OperationPtr.getBlockOperand_inBounds _ hb i (by grind))
  · intro i hi j hj hne he
    rw [← OperationPtr.getRegion!_eq_getRegion (hin := hb) (hin' := hb) (by grind), ← OperationPtr.getRegion!_eq_getRegion (hin := hb) (hin' := hb) (by grind)] at he
    have hi' : i < op.regions.length := by simpa [numRegions_eq hp] using hi
    have hj' : j < op.regions.length := by simpa [numRegions_eq hp] using hj
    rw [region_at hp hi', region_at hp hj'] at he
    have hpaths := (placement_injective s).2.1 ⟨path,i⟩ ⟨path,j⟩
      (by simp [Operation.regionAt, hp, hi']) (by simp [Operation.regionAt, hp, hj']) he
    exact hne (congrArg RegionPath.index hpaths)
  · intro r hr; rw [← OperationPtr.getRegions!.mem_iff_exists_index]; exact region_parent_iff hp hr
  · intro h
    rw [operation_parent s (by simp [hp])] at h
    rcases path_cases path with rfl | ⟨b, i, rfl⟩
    · have he := operation_links_raw (ofSkeleton s) ((index s).placement.operation [])
      rw [operation_read! s (by simp [Operation.at])] at he
      simpa [rawOperation, ownerBlock, before] using (Prod.mk.inj he).2
    · simp [owner_child] at h

theorem block_wf {ptr : BlockPtr} (hb : ptr.InBounds (ofSkeleton s)) : ptr.WellFormed (ofSkeleton s) hb := by
  obtain ⟨b, block, hp, rfl⟩ := block_cases s hb
  refine {
    inBounds := block_fields hp
    argument := ?_
    argument_owners := ?_
    prev_eq_of_parent_eq_none := ?_
    next_eq_of_parent_eq_none := ?_ }
  · intro i hi; exact (argument_metadata s (BlockPtr.getArgument_inBounds _ hb i (by grind))).2
  · intro i hi; exact (argument_metadata s (BlockPtr.getArgument_inBounds _ hb i (by grind))).1
  · intro h; rw [block_parent s (by simp [hp])] at h; contradiction
  · intro h; rw [block_parent s (by simp [hp])] at h; contradiction

theorem region_wf {ptr : RegionPtr} (hb : ptr.InBounds (ofSkeleton s)) : ptr.WellFormed (ofSkeleton s) := by
  obtain ⟨r, region, hp, rfl⟩ := region_cases s hb
  refine { inBounds := region_fields hp, parent_op := ?_ }
  intro op ho
  obtain ⟨source, hs, hi⟩ := region_source_parent hp
  rw [region_parent s (by simp [hp])] at ho
  cases Option.some.inj ho
  exact OperationPtr.getRegions!.mem_iff_exists_index.mp
    ((region_parent_iff hs hb).mpr (region_parent s (by simp [hp])))

end Veir.SkeletonPrototype.Builder
