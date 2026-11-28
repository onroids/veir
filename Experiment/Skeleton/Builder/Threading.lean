import Experiment.Skeleton.Builder.SourceFacts

namespace Veir.SkeletonPrototype.Builder
/-- Position laws for a list threaded by explicit next/back formulas. This pure
lemma is shared by value uses and block uses; it asserts no IR invariant. -/
theorem thread_positions [BEq α] [LawfulBEq α] (xs : List α) (hn : xs.Nodup)
    (next : α → Option α) (back : α → β) (previous : α → β) (first : β)
    (read : ∀ u ∈ xs, next u = xs[xs.idxOf u + 1]? ∧
      back u = ((before xs (xs.idxOf u)).map previous).getD first) :
    (∀ u, xs[0]? = some u → back u = first) ∧
    (∀ i (hi : i < xs.length), next xs[i] = xs[i+1]?) ∧
    (∀ i (hi : i < xs.length), 0 < i → back xs[i] = previous xs[i-1]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hu
    rw [(read _ (List.getElem_mem hi)).2, hn.idxOf_getElem]
    rfl
  · intro i hi
    rw [(read _ (List.getElem_mem hi)).1, hn.idxOf_getElem]
  · intro i hi hp
    rw [(read _ (List.getElem_mem hi)).2, hn.idxOf_getElem]
    simp [before, Nat.ne_of_gt hp, List.getElem?_eq_getElem (show i-1 < xs.length by omega)]

end Veir.SkeletonPrototype.Builder
