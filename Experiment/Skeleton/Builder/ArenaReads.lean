import Experiment.Skeleton.Builder.Records
import Experiment.Skeleton.Builder.SourceFacts

namespace Veir.SkeletonPrototype.Builder
variable {Code : Type} [IsOpCode Code]

theorem arena_read {Key : Type} [BEq Key] [Hashable Key] [LawfulBEq Key] [LawfulHashable Key]
    (key : Nat → Key) (hk : Function.Injective key) (rows : List α)
    (hi : rows[i]? = some row) : (arena key rows)[key i]? = some row := by
  apply Std.HashMap.getElem?_ofList_of_mem (k := key i) (by simp)
  · apply List.pairwise_iff_getElem.mpr
    intro a b ha hb hab
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, beq_eq_false_iff_ne]
    exact fun h => (Nat.ne_of_lt hab) (hk h)
  · apply List.mem_map.mpr
    exact ⟨(row, i), List.mem_zipIdx_iff_getElem?.mpr hi, rfl⟩
theorem operation_read (s : Operation Code) (h : (s.at path).isSome) :
    (ofSkeleton s).operations[(index s).placement.operation path]? =
    some (rawOperation s (index s) (indexUses (operandRows s (index s))) (indexUses (successorRows s (index s))) path) := by
  apply arena_read OperationPtr.mk (fun _ _ h => OperationPtr.mk.inj h)
  simp only [List.getElem?_map, idx_read _ ((index_operations s path).mpr h), Option.map_some]

theorem region_read (s : Operation Code) (h : (s.regionAt path).isSome) :
    (ofSkeleton s).regions[(index s).placement.region path]? = some (rawRegion s (index s) path) := by
  apply arena_read (fun i => RegionPtr.mk ((index s).operations.length + i))
    (fun _ _ h => Nat.add_left_cancel (RegionPtr.mk.inj h))
  simp only [List.getElem?_map, idx_read _ ((index_regions s path).mpr h), Option.map_some]

theorem block_read (s : Operation Code) (h : (s.blockAt path).isSome) :
    (ofSkeleton s).blocks[(index s).placement.block path]? =
    some (rawBlock s (index s) (indexUses (operandRows s (index s))) (indexUses (successorRows s (index s))) path) := by
  apply arena_read (fun i => BlockPtr.mk ((index s).operations.length + (index s).regions.length + i))
    (fun _ _ h => Nat.add_left_cancel (BlockPtr.mk.inj h))
  simp only [List.getElem?_map, idx_read _ ((index_blocks s path).mpr h), Option.map_some]

end Veir.SkeletonPrototype.Builder
