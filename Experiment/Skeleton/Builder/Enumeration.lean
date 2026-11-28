import Experiment.Skeleton.Builder.Bounds

namespace Veir.SkeletonPrototype.Builder
variable {Code : Type} [IsOpCode Code]

theorem arena_member {Key : Type} [BEq Key] [Hashable Key] [LawfulBEq Key] [LawfulHashable Key]
    (xs : List α) [BEq α] [LawfulBEq α] (hn : xs.Nodup) (key : Nat → Key) (f : α → β)
    {ptr : Key} (h : ptr ∈ arena key (xs.map f)) : ∃ a ∈ xs, ptr = key (xs.idxOf a) := by
  simp only [arena, Std.HashMap.mem_ofList, List.map_map, List.contains_iff_mem, List.mem_map,
    Prod.exists, List.mem_zipIdx_iff_getElem?, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨row, i, ⟨a, ha, rfl⟩, rfl⟩ := h
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp ha
  subst a
  exact ⟨xs[i], List.getElem_mem hi, by rw [hn.idxOf_getElem]; rfl⟩

theorem operation_cases (s : Operation Code) (h : ptr.InBounds (ofSkeleton s)) :
    ∃ path op, s.at path = some op ∧ ptr = (index s).placement.operation path := by
  obtain ⟨path, hp, he⟩ := arena_member (index s).operations
    (by exact eraseDups_nodup _) OperationPtr.mk _ h
  obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp ((index_operations s path).mp hp)
  exact ⟨path, op, hop, he⟩

theorem block_cases (s : Operation Code) (h : ptr.InBounds (ofSkeleton s)) :
    ∃ path b, s.blockAt path = some b ∧ ptr = (index s).placement.block path := by
  obtain ⟨path, hp, he⟩ := arena_member (index s).blocks
    (by exact eraseDups_nodup _) (fun i => BlockPtr.mk ((index s).operations.length +
      (index s).regions.length + i)) _ h
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((index_blocks s path).mp hp)
  exact ⟨path, b, hb, he⟩

end Veir.SkeletonPrototype.Builder
