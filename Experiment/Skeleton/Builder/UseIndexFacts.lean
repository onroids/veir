import Experiment.Skeleton.Builder.UseIndex
import Experiment.Skeleton.Builder.SourceFacts

namespace Veir.SkeletonPrototype.Builder
variable [BEq Use] [LawfulBEq Use] [Hashable Use] [BEq Target] [LawfulBEq Target] [Hashable Target]

omit [BEq Use] [LawfulBEq Use] [Hashable Use] [Hashable Target] in
theorem uses_cons (u : Use) (v t : Target) (rows : List (Use × Target)) :
    uses ((u,v)::rows) t = if v == t then u :: uses rows t else uses rows t := by
  by_cases h : v = t <;> simp [uses, h]

omit [LawfulBEq Use] [LawfulBEq Target] in
theorem scan_cons (u : Use) (v : Target) (rows : List (Use × Target)) :
    scan ((u,v)::rows) = ⟨(scan rows).first.insert v u, (scan rows).next.insert u (scan rows).first[v]?⟩ := rfl

omit [LawfulBEq Use] in
theorem scan_first (rows : List (Use × Target)) (v : Target) :
    (scan rows).first[v]? = (uses rows v)[0]? := by
  induction rows with
  | nil => simp [scan, uses]
  | cons row rows ih =>
    rcases row with ⟨u,t⟩
    by_cases h : t = v <;> simp [scan_cons, Std.HashMap.getElem?_insert, uses_cons, h, ih]

theorem scan_next (rows : List (Use × Target)) (hn : (rows.map Prod.fst).Nodup)
    (hm : (u,v) ∈ rows) :
    ((scan rows).next[u]?).getD none = (uses rows v)[(uses rows v).idxOf u + 1]? := by
  induction rows with
  | nil => simp at hm
  | cons row rows ih =>
    rcases row with ⟨a,t⟩
    have hn' := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      simp [scan_cons, uses_cons, scan_first]
    · have ha : a ≠ u := by
        intro he; exact hn'.1 (he ▸ List.mem_map.mpr ⟨(u,v), hm, rfl⟩)
      have tail := ih hn'.2 hm
      by_cases ht : t = v <;>
        simp [scan_cons, Std.HashMap.getElem?_insert, ha, uses_cons, ht, List.idxOf_cons,
          tail, Nat.add_assoc]

/- One reversal lemma supplies previous links for both operand kinds. -/
omit [Hashable Use] [BEq Target] [LawfulBEq Target] [Hashable Target] in
theorem reverse_neighbor (xs : List Use) (hn : xs.Nodup) (hm : u ∈ xs) :
    xs.reverse[xs.reverse.idxOf u + 1]? = before xs (xs.idxOf u) := by
  have hi := List.idxOf_lt_length_of_mem hm
  let j := xs.length - 1 - xs.idxOf u
  have hj : j < xs.reverse.length := by simp only [List.length_reverse]; dsimp [j]; omega
  have hr : xs.reverse[j] = u := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hj]
    exact (List.getElem?_reverse' (by dsimp [j]; omega)).trans (idx_read xs hm)
  have he : xs.reverse.idxOf u = j := by rw [← hr]; exact ((List.reverse_perm _).nodup_iff.mpr hn).idxOf_getElem j hj
  rw [he]
  unfold before
  split
  · apply List.getElem?_eq_none; simp only [List.length_reverse]; dsimp [j]; omega
  · exact List.getElem?_reverse' (by dsimp [j]; omega)

omit [LawfulBEq Use] in
theorem index_first (rows : List (Use × Target)) (v : Target) :
    (indexUses rows).first[v]? = (uses rows v)[0]? := scan_first rows v

theorem index_links (rows : List (Use × Target)) (hn : (rows.map Prod.fst).Nodup)
    (hm : (u,v) ∈ rows) :
    ((indexUses rows).next[u]?).getD none = (uses rows v)[(uses rows v).idxOf u + 1]? ∧
    ((indexUses rows).previous[u]?).getD none = before (uses rows v) ((uses rows v).idxOf u) := by
  refine ⟨scan_next rows hn hm, ?_⟩
  have hr := scan_next rows.reverse (by simpa using (List.reverse_perm _).nodup_iff.mpr hn) (by simpa using hm)
  have rev : uses rows.reverse v = (uses rows v).reverse := by simp [uses]
  simpa only [indexUses, rev, reverse_neighbor _ (uses_nodup rows hn) ((mem_uses rows).mpr hm)] using hr

end Veir.SkeletonPrototype.Builder
