import Experiment.Skeleton.Builder.SourcePaths

namespace Veir.SkeletonPrototype.Builder
variable {Code : Type} [IsOpCode Code] {s : Operation Code}

theorem operation_id_lt {ptr : OperationPtr} (h : ptr.InBounds (ofSkeleton s)) : ptr.id < (ofSkeleton s).nextID := by
  obtain ⟨path, op, hp, rfl⟩ := operation_cases s h
  have hi := List.idxOf_lt_length_of_mem ((index_operations s path).mpr (by simp [hp]))
  change (index s).operations.idxOf path < (index s).operations.length + (index s).regions.length + (index s).blocks.length
  omega

theorem region_id_lt {ptr : RegionPtr} (h : ptr.InBounds (ofSkeleton s)) : ptr.id < (ofSkeleton s).nextID := by
  obtain ⟨path, region, hp, rfl⟩ := region_cases s h
  have hi := List.idxOf_lt_length_of_mem ((index_regions s path).mpr (by simp [hp]))
  change (index s).operations.length + (index s).regions.idxOf path <
    (index s).operations.length + (index s).regions.length + (index s).blocks.length
  omega

theorem block_id_lt {ptr : BlockPtr} (h : ptr.InBounds (ofSkeleton s)) : ptr.id < (ofSkeleton s).nextID := by
  obtain ⟨path, block, hp, rfl⟩ := block_cases s h
  have hi := List.idxOf_lt_length_of_mem ((index_blocks s path).mpr (by simp [hp]))
  change (index s).operations.length + (index s).regions.length + (index s).blocks.idxOf path <
    (index s).operations.length + (index s).regions.length + (index s).blocks.length
  omega

end Veir.SkeletonPrototype.Builder
