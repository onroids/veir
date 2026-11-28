import Experiment.Skeleton.Builder.Source

/-! Membership, injective placement and occurrence uniqueness depend only on source enumeration, before constructing any arenas. -/

namespace Veir.SkeletonPrototype.Builder
variable {Code : Type} [IsOpCode Code]

theorem operationPaths_mk (label : Label Code) (rs) :
    operationPaths (.mk label rs) = [] :: rs.zipIdx.flatMap fun (r, ri) =>
      r.blocks.zipIdx.flatMap fun (b, bi) => b.operations.zipIdx.flatMap fun (op, oi) =>
        (operationPaths op).map (⟨ri, bi, oi⟩ :: ·) := by
  simp [operationPaths, Operation.fold, foldRegions_eq_map, List.zipIdx_map,
    List.flatMap_map]

theorem mem_operationPaths (s : Operation Code) (p : OpPath) :
    p ∈ operationPaths s ↔ (s.at p).isSome := by
  induction p generalizing s with
  | nil => cases s; simp [operationPaths_mk, Operation.at]
  | cons step rest ih =>
    cases s with
    | mk label rs =>
      simp only [operationPaths_mk, List.mem_cons, List.cons_ne_nil, false_or,
        List.mem_flatMap, Prod.exists, List.mem_map, List.cons.injEq]
      simp only [List.mem_zipIdx_iff_getElem?]
      cases step
      simp only [Step.mk.injEq]
      simp [ih, Operation.at, Operation.regions, Option.bind_eq_some_iff,
        Option.isSome_iff_exists]
      constructor
      · rintro ⟨r, ri, hr, b, bi, hb, op, oi, ho, ⟨child, hc⟩, rfl, rfl, rfl⟩
        exact ⟨child, r, hr, b, hb, op, ho, hc⟩
      · rintro ⟨child, r, hr, b, hb, op, ho, hc⟩
        exact ⟨r, _, hr, b, _, hb, op, _, ho, ⟨child, hc⟩, rfl, rfl, rfl⟩
@[simp] theorem index_operations (s : Operation Code) (p : OpPath) :
    p ∈ (index s).operations ↔ (s.at p).isSome := by simp [index, mem_operationPaths]

@[simp] theorem index_regions (s : Operation Code) (p : RegionPath) :
    p ∈ (index s).regions ↔ (s.regionAt p).isSome := by
  cases p with
  | mk owner i =>
    simp [index, List.mem_flatMap, List.mem_map, mem_operationPaths, Operation.regionAt,
      Option.isSome_iff_exists, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨_, _, op, hop, hi, rfl⟩
      exact ⟨op.regions[i], op, hop, List.getElem?_eq_getElem hi⟩
    · rintro ⟨r, op, hop, hr⟩
      exact ⟨owner, ⟨op, hop⟩, op, hop, (List.getElem?_eq_some_iff.mp hr).choose, rfl⟩

@[simp] theorem index_blocks (s : Operation Code) (p : BlockPath) :
    p ∈ (index s).blocks ↔ (s.blockAt p).isSome := by
  cases p with
  | mk r i =>
    change (⟨r, i⟩ : BlockPath) ∈ ((index s).regions.flatMap fun p =>
      (s.regionAt p).toList.flatMap fun region =>
        (List.range region.blocks.length).map (BlockPath.mk p)).eraseDups ↔ _
    simp [List.mem_flatMap, List.mem_map, Option.isSome_iff_exists,
      Option.bind_eq_some_iff, Operation.blockAt]
    constructor
    · rintro ⟨_, _, region, hr, hi, rfl⟩
      exact ⟨region.blocks[i], region, hr, List.getElem?_eq_getElem hi⟩
    · rintro ⟨b, region, hr, hb⟩
      exact ⟨r, ⟨region, hr⟩, region, hr, (List.getElem?_eq_some_iff.mp hb).choose, rfl⟩

theorem idx_read [BEq α] [LawfulBEq α] (xs : List α) (h : a ∈ xs) :
    xs[xs.idxOf a]? = some a := by
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr h), List.getElem_idxOf]
theorem idx_injective [BEq α] [LawfulBEq α] (xs : List α) (ha : a ∈ xs) (hb : b ∈ xs)
    (he : xs.idxOf a = xs.idxOf b) : a = b := by
  have h := congrArg (fun i => xs[i]?) he
  rw [idx_read xs ha, idx_read xs hb] at h
  exact Option.some.inj h

theorem placement_injective (s : Operation Code) : (index s).placement.InjectiveOn s := by
  refine ⟨fun a b ha hb he => ?_, fun a b ha hb he => ?_, fun a b ha hb he => ?_⟩
  · exact idx_injective _ ((index_operations s a).mpr ha) ((index_operations s b).mpr hb)
      (congrArg OperationPtr.id he)
  · exact idx_injective _ ((index_regions s a).mpr ha) ((index_regions s b).mpr hb)
      (Nat.add_left_cancel (congrArg RegionPtr.id he))
  · exact idx_injective _ ((index_blocks s a).mpr ha) ((index_blocks s b).mpr hb)
      (Nat.add_left_cancel (congrArg BlockPtr.id he))
theorem eraseDups_nodup [BEq α] [LawfulBEq α] (xs : List α) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons a xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, eraseDups_nodup _⟩
termination_by xs.length
decreasing_by have := List.length_filter_le (fun b => !(b == a)) xs; simp; omega
theorem mem_uses [BEq β] [LawfulBEq β] (rows : List (α × β)) :
    u ∈ uses rows v ↔ (u, v) ∈ rows := by
  simp only [uses, List.mem_map, List.mem_filter, beq_iff_eq, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨h, rfl⟩, rfl⟩; exact h
  · intro h; exact ⟨u, v, ⟨h, rfl⟩, rfl⟩

/-- Distinct source owners and local indices give distinct occurrence keys. -/
theorem occurrence_keys_nodup (xs : List α) (hn : xs.Nodup) (items : α → List γ)
    (key : α → Nat → β)
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, ∀ i j, key a i = key b j → a = b ∧ i = j) :
    (xs.flatMap fun a => (items a).zipIdx.map fun row => key a row.2).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a ha
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    exact fun he => Nat.ne_of_lt hij (hinj a ha a ha i j he).2
  · apply hn.imp_of_mem
    intro a b ha hb hab u hu v hv he
    obtain ⟨⟨_, i⟩, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨⟨_, j⟩, _, rfl⟩ := List.mem_map.mp hv
    exact hab (hinj a ha b hb i j he).1
theorem operand_keys_nodup (s : Operation Code) :
    ((operandRows s (index s)).map Prod.fst).Nodup := by
  simp only [operandRows, List.map_flatMap, List.map_map]
  apply occurrence_keys_nodup _ (eraseDups_nodup _) _
    (fun p i => OpOperandPtr.mk ((index s).placement.operation p) i)
  intro p hp q hq i j he
  exact ⟨(placement_injective s).1 p q ((index_operations s p).mp hp)
    ((index_operations s q).mp hq) (congrArg OpOperandPtr.op he), congrArg OpOperandPtr.index he⟩

theorem uses_nodup [BEq β] (rows : List (α × β)) (h : (rows.map Prod.fst).Nodup) :
    (uses rows v).Nodup := by
  apply List.pairwise_map.mpr
  exact (List.pairwise_map.mp h).filter _
theorem successor_keys_nodup (s : Operation Code) :
    ((successorRows s (index s)).map Prod.fst).Nodup := by
  simp only [successorRows, List.map_flatMap, List.map_map]
  apply occurrence_keys_nodup _ (eraseDups_nodup _) _
    (fun p i => BlockOperandPtr.mk ((index s).placement.operation p) i)
  intro p hp q hq i j he
  exact ⟨(placement_injective s).1 p q ((index_operations s p).mp hp)
    ((index_operations s q).mp hq) (congrArg BlockOperandPtr.op he), congrArg BlockOperandPtr.index he⟩

theorem before_map (xs : List α) (f : α → β) (i : Nat) :
    before (xs.map f) i = (before xs i).map f := by
  unfold before; split <;> simp_all

end Veir.SkeletonPrototype.Builder
