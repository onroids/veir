import Experiment.Skeleton.Builder.UseIndexFacts

namespace Veir.SkeletonPrototype.Builder
variable {Code : Type} [IsOpCode Code] {s : Operation Code}

theorem operand_index_links (hp : s.at path = some op) (hi : i < op.label.operands.size) :
    let rows := operandRows s (index s)
    let u : OpOperandPtr := ⟨(index s).placement.operation path, i⟩
    let v := (index s).placement.value op.label.operands[i]
    (indexUses rows).next[u]?.getD none = (uses rows v)[(uses rows v).idxOf u + 1]? ∧
    (indexUses rows).previous[u]?.getD none = before (uses rows v) ((uses rows v).idxOf u) := by
  apply index_links _ (operand_keys_nodup s)
  apply List.mem_flatMap.mpr
  refine ⟨path, (index_operations s path).mpr (by simp [hp]), List.mem_map.mpr ?_⟩
  exact ⟨(op.label.operands[i], i), by simp [hp, List.mem_zipIdx_iff_getElem?, hi], rfl⟩

theorem successor_index_links (hp : s.at path = some op) (hi : i < op.label.successors.size) :
    let rows := successorRows s (index s)
    let u : BlockOperandPtr := ⟨(index s).placement.operation path, i⟩
    let v := (index s).placement.block op.label.successors[i]
    (indexUses rows).next[u]?.getD none = (uses rows v)[(uses rows v).idxOf u + 1]? ∧
    (indexUses rows).previous[u]?.getD none = before (uses rows v) ((uses rows v).idxOf u) := by
  apply index_links _ (successor_keys_nodup s)
  apply List.mem_flatMap.mpr
  refine ⟨path, (index_operations s path).mpr (by simp [hp]), List.mem_map.mpr ?_⟩
  exact ⟨(op.label.successors[i], i), by simp [hp, List.mem_zipIdx_iff_getElem?, hi], rfl⟩

end Veir.SkeletonPrototype.Builder
