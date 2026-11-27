import Experiment.Skeleton.Schema
import Veir.IR.RootedIso

/-!
Experimental representation boundary, based on parser/simplify revision
8f92a5cb0497e19b726e618718ec19505c82d255, Lean v4.35.0-rc4.

The specification is independent of allocation and decoding. The proved result
is representation uniqueness; it does not prove builder correctness or replace
the existing LLVM frontend. Those are separate integration obligations.

To check both files from this checkout:
  lake build Veir.IR.RootedIso
  mkdir -p .lake/build/lib/lean/Experiment/Skeleton
  lake env lean -o .lake/build/lib/lean/Experiment/Skeleton/Schema.olean Experiment/Skeleton/Schema.lean
  lake env lean Experiment/Skeleton/Uniqueness.lean
-/

/-! Two injective realizations of one skeleton are isomorphic.
The renaming sends a pointer at a valid structural path to the other placement's
pointer at that same path. Containment and ownership come from `Realizes`.
-/

namespace Veir.SkeletonPrototype.Uniqueness

variable {ι α β : Type}

/-- The second placement composed with the inverse of the first, on valid paths. -/
noncomputable def matchPlacement (valid : ι → Prop) (left : ι → α) (right : ι → β) (a : α) : Option β :=
  open Classical in
  if h : ∃ i, valid i ∧ left i = a then some (right h.choose) else none

theorem matchPlacement_at {valid : ι → Prop} {left : ι → α} {right : ι → β}
    (hinj : ∀ i j, valid i → valid j → left i = left j → i = j) (hi : valid i) :
    matchPlacement valid left right (left i) = some (right i) := by
  unfold matchPlacement
  split
  · rename_i h
    rw [hinj _ _ h.choose_spec.1 hi h.choose_spec.2]
  · rename_i h; exact (h ⟨i, hi, rfl⟩).elim

theorem matchPlacement_spec {valid : ι → Prop} {left : ι → α} {right : ι → β}
    (h : matchPlacement valid left right a = some b) : ∃ i, valid i ∧ left i = a ∧ right i = b := by
  unfold matchPlacement at h
  split at h
  · rename_i hi
    exact ⟨hi.choose, hi.choose_spec.1, hi.choose_spec.2, Option.some.inj h⟩
  · cases h

theorem matchPlacement_injective {valid : ι → Prop} {left : ι → α} {right : ι → β}
    (hinj : ∀ i j, valid i → valid j → right i = right j → i = j) :
    PartialInjective (matchPlacement valid left right) := by
  intro a a' b h h'
  obtain ⟨i, hi, rfl, hb⟩ := matchPlacement_spec h
  obtain ⟨j, hj, rfl, hb'⟩ := matchPlacement_spec h'
  exact congrArg left (hinj i j hi hj (hb.trans hb'.symm))

theorem list_mapM_mapped (xs : List ι) (left : ι → α) (right : ι → β) (f : α → Option β)
    (h : ∀ i ∈ xs, f (left i) = some (right i)) : (xs.map left).mapM f = some (xs.map right) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp), ih (fun i hi => h i (by simp [hi]))]

theorem array_mapM_mapped (xs : Array ι) (left : ι → α) (right : ι → β) (f : α → Option β)
    (h : ∀ i ∈ xs, f (left i) = some (right i)) : (xs.map left).mapM f = some (xs.map right) := by
  rw [Array.mapM_eq_mapM_toList, Array.toList_map,
    list_mapM_mapped xs.toList left right f (by simpa using h)]
  simp [← Array.toList_map]

variable {Code : Type} [IsOpCode Code]

theorem at_append (s : Operation Code) (pre post : OpPath) :
    s.at (pre ++ post) = (s.at pre).bind (fun op => op.at post) := by
  induction pre generalizing s with
  | nil => rfl
  | cons step pre ih => simp [Operation.at, ih, Option.bind_assoc]

theorem child_at {s : Operation Code} (hb : s.blockAt path = some block)
    (hi : block.operations[i]? = some op) : s.at (path.child i) = some op := by
  obtain ⟨region, hr, hb⟩ := Option.bind_eq_some_iff.mp hb
  obtain ⟨owner, ho, hr⟩ := Option.bind_eq_some_iff.mp hr
  rw [BlockPath.child, at_append]
  simp [ho, Operation.at, hr, hb, hi]

/-- A non-root operation has a final step identifying its owning block. -/
theorem owning_block {s : Operation Code} (hpath : s.at path = some op) (hne : path ≠ []) :
    ∃ bp block i, s.blockAt bp = some block ∧ block.operations[i]? = some op ∧ bp.child i = path := by
  rw [← List.dropLast_concat_getLast hne, at_append] at hpath
  obtain ⟨owner, ho, hc⟩ := Option.bind_eq_some_iff.mp hpath
  obtain ⟨region, hr, hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨block, hb, hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨child, hi, hc⟩ := Option.bind_eq_some_iff.mp hc
  have he : child = op := Option.some.inj hc
  subst child
  refine ⟨⟨⟨path.dropLast, (path.getLast hne).region⟩, (path.getLast hne).block⟩,
    block, (path.getLast hne).operation, ?_, hi, ?_⟩
  · simp [Operation.blockAt, Operation.regionAt, ho, hr, hb]
  · exact List.dropLast_concat_getLast hne

variable {ctx₁ ctx₂ : WfIRContext OpCode} {s : Operation OpCode} {p₁ p₂ : Placement}

noncomputable def operationMap (s : Operation OpCode) (p₁ p₂ : Placement) :=
  matchPlacement (fun path => (s.at path).isSome) p₁.operation p₂.operation
noncomputable def regionMap (s : Operation OpCode) (p₁ p₂ : Placement) :=
  matchPlacement (fun path => (s.regionAt path).isSome) p₁.region p₂.region
noncomputable def blockMap (s : Operation OpCode) (p₁ p₂ : Placement) :=
  matchPlacement (fun path => (s.blockAt path).isSome) p₁.block p₂.block

local notation "φ" => operationMap s p₁ p₂
local notation "ρ" => regionMap s p₁ p₂
local notation "β" => blockMap s p₁ p₂

variable (h₁ : p₁.Realizes ctx₁ s) (h₂ : p₂.Realizes ctx₂ s)

include h₁ in
theorem operation_at (hi : (s.at path).isSome) : φ (p₁.operation path) = some (p₂.operation path) :=
  matchPlacement_at h₁.injective.1 hi
include h₁ in
theorem region_at (hi : (s.regionAt path).isSome) : ρ (p₁.region path) = some (p₂.region path) :=
  matchPlacement_at h₁.injective.2.1 hi
include h₁ in
theorem block_at (hi : (s.blockAt path).isSome) : β (p₁.block path) = some (p₂.block path) :=
  matchPlacement_at h₁.injective.2.2 hi

include h₁ in
theorem value_agrees (hv : (s.valueType v).isSome) :
    renameValue? φ β (p₁.value v) = some (p₂.value v) := by
  cases v with
  | argument path i =>
    obtain ⟨ty, ht⟩ := Option.isSome_iff_exists.mp hv
    obtain ⟨block, hb, _⟩ := Option.bind_eq_some_iff.mp ht
    simp [Placement.value, renameValue?, block_at (p₂ := p₂) h₁ (path := path) (by simp [hb])]
  | result path i =>
    obtain ⟨ty, ht⟩ := Option.isSome_iff_exists.mp hv
    obtain ⟨op, ho, _⟩ := Option.bind_eq_some_iff.mp ht
    simp [Placement.value, renameValue?, operation_at (p₂ := p₂) h₁ (path := path) (by simp [ho])]

include h₁ h₂ in
theorem region_agrees (hr : s.regionAt path = some region) :
    RegionAgrees ctx₁ ctx₂ φ β (p₁.region path) (p₂.region path) := by
  have a := h₁.regions _ _ hr
  have b := h₂.regions _ _ hr
  obtain ⟨owner, ho, _⟩ := Option.bind_eq_some_iff.mp hr
  refine ⟨a.inBounds, b.inBounds, ?_, fun bs hbs => ?_⟩
  · simp [a.parent, b.parent, operation_at (p₂ := p₂) h₁ (path := path.owner) (by simp [ho])]
  · obtain rfl := RegionPtr.BlockChain_unique hbs a.blocks
    refine ⟨_, ?_, b.blocks⟩
    apply array_mapM_mapped
    intro i hi
    exact block_at h₁ (by simp [Operation.blockAt, hr, List.mem_range.mp (by simpa using hi)])

include h₁ h₂ in
theorem block_agrees (hb : s.blockAt path = some block) :
    BlockAgrees ctx₁ ctx₂ φ ρ (p₁.block path) (p₂.block path) := by
  have a := h₁.blocks _ _ hb
  have b := h₂.blocks _ _ hb
  obtain ⟨region, hr, _⟩ := Option.bind_eq_some_iff.mp hb
  refine ⟨a.inBounds, b.inBounds, a.arguments.trans b.arguments.symm, ?_, fun os hos => ?_⟩
  · simp [a.parent, b.parent, region_at (p₂ := p₂) h₁ (path := path.region) (by simp [hr])]
  · obtain rfl := BlockPtr.OpChain_unique hos a.operations
    refine ⟨_, ?_, b.operations⟩
    apply array_mapM_mapped
    intro i hi
    have he := child_at hb (List.getElem?_eq_getElem (List.mem_range.mp (by simpa using hi)))
    exact operation_at h₁ (by simp [he])

include h₁ h₂ in
theorem operation_agrees (href : ReferencesInBounds s) (ho : s.at path = some op) :
    OperationAgrees ctx₁ ctx₂ (p₁.operation []) φ ρ β (p₁.operation path) (p₂.operation path) := by
  have a := h₁.operations _ _ ho
  have b := h₂.operations _ _ ho
  refine ⟨a.inBounds, b.inBounds, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro code
    by_cases he : code = op.label.code
    · subst code; exact a.properties.trans b.properties.symm
    · have ha := a.code
      have hb := b.code
      simp only [OperationPtr.getOpType!] at ha hb
      have hn : op.label.code ≠ code := fun h => he h.symm
      simp [OperationPtr.getProperties!, ha, hb, hn]
  · simp [a.code, b.code, a.results, b.results, a.attributes, b.attributes]
  · rw [a.operands, b.operands]
    exact array_mapM_mapped _ _ _ _ fun v hv => value_agrees h₁ ((href _ _ ho).1 v hv)
  · rw [a.successors, b.successors]
    exact array_mapM_mapped _ _ _ _ fun bp hp => block_at h₁ ((href _ _ ho).2 bp hp)
  · rw [a.regions, b.regions]
    apply array_mapM_mapped
    intro i hi
    exact region_at h₁ (by simp [Operation.regionAt, ho, List.mem_range.mp (by simpa using hi)])
  · intro hne
    obtain ⟨bp, block, i, hb, hi, rfl⟩ := owning_block ho (fun he => hne (he ▸ rfl))
    have hm : p₁.operation (bp.child i) ∈
        (List.range block.operations.length).toArray.map (fun j => p₁.operation (bp.child j)) := by
      exact Array.mem_map.mpr ⟨i, by simpa using (List.getElem?_eq_some_iff.mp hi).1, rfl⟩
    have hm' : p₂.operation (bp.child i) ∈
        (List.range block.operations.length).toArray.map (fun j => p₂.operation (bp.child j)) := by
      exact Array.mem_map.mpr ⟨i, by simpa using (List.getElem?_eq_some_iff.mp hi).1, rfl⟩
    simp [(h₁.blocks _ _ hb).operations.opParent hm, (h₂.blocks _ _ hb).operations.opParent hm',
      block_at (p₂ := p₂) h₁ (path := bp) (by simp [hb])]

/-- The same skeleton has isomorphic realizations, even when its root is embedded. -/
theorem represents_unique (h₁ : Represents ctx₁ root₁ s) (h₂ : Represents ctx₂ root₂ s) :
    RootedIso ctx₁ root₁ ctx₂ root₂ := by
  obtain ⟨href, p₁, rfl, h₁⟩ := h₁
  obtain ⟨_, p₂, rfl, h₂⟩ := h₂
  refine ⟨operationMap s p₁ p₂, regionMap s p₁ p₂, blockMap s p₁ p₂,
    matchPlacement_injective h₂.injective.1, matchPlacement_injective h₂.injective.2.1,
    matchPlacement_injective h₂.injective.2.2, operation_at h₁ (by simp [Operation.at]), ?_, ?_, ?_⟩
  · intro o o' hm
    obtain ⟨path, hp, rfl, rfl⟩ := matchPlacement_spec hm
    obtain ⟨op, ho⟩ := Option.isSome_iff_exists.mp hp
    exact operation_agrees h₁ h₂ href ho
  · intro r r' hm
    obtain ⟨path, hp, rfl, rfl⟩ := matchPlacement_spec hm
    obtain ⟨region, hr⟩ := Option.isSome_iff_exists.mp hp
    exact region_agrees h₁ h₂ hr
  · intro b b' hm
    obtain ⟨path, hp, rfl, rfl⟩ := matchPlacement_spec hm
    obtain ⟨block, hb⟩ := Option.isSome_iff_exists.mp hp
    exact block_agrees h₁ h₂ hb

#print axioms represents_unique

end Veir.SkeletonPrototype.Uniqueness
