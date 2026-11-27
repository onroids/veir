import Experiment.Skeleton.Uniqueness

/-!
This supplies the converse-direction ingredient for a future frontend
correctness equivalence: representation is preserved under rooted isomorphism.
Together with representation uniqueness, this is independent of the allocator.
It does not yet establish materializer or LLVM expansion correctness.

Reproduce after compiling Schema and Paths as described in Uniqueness.lean:
  lake env lean -o .lake/build/lib/lean/Experiment/Skeleton/Uniqueness.olean Experiment/Skeleton/Uniqueness.lean
  lake env lean Experiment/Skeleton/Transport.lean
-/

/-! Transport a skeleton realization through a rooted isomorphism.
Complete ordered containment makes every valid path available in the partial
maps. Defaults are used only outside that domain and satisfy no obligations.
-/

namespace Veir.SkeletonPrototype.Transport

open Uniqueness

variable {α β : Type} {f : α → Option β}

theorem list_mapM_defined {xs : List α} {ys : List β} (h : xs.mapM f = some ys) (hx : x ∈ xs) : ∃ y, f x = some y := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons a xs ih =>
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases ht : xs.mapM f with
      | none => simp [ha, ht] at h
      | some bs =>
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨b, ha⟩
        · exact ih ht hx

theorem array_mapM_defined {xs : Array α} {ys : Array β} (h : xs.mapM f = some ys) (hx : x ∈ xs) : ∃ y, f x = some y :=
  list_mapM_defined (xs := xs.toList) (ys := ys.toList)
    (by simp [← Array.toList_mapM, h]) (by simpa using hx)

def moved (p : Placement) (φ : OperationPtr → Option OperationPtr)
    (ρ : RegionPtr → Option RegionPtr) (β : BlockPtr → Option BlockPtr) : Placement where
  operation path := (φ (p.operation path)).getD default
  region path := (ρ (p.region path)).getD default
  block path := (β (p.block path)).getD default

variable {ctx₁ ctx₂ : WfIRContext OpCode} {root₁ root₂ : OperationPtr}
  {s : Operation OpCode} {p q : Placement}
  {φ : OperationPtr → Option OperationPtr} {ρ : RegionPtr → Option RegionPtr} {β : BlockPtr → Option BlockPtr}

section Coverage

variable (hS : p.Realizes ctx₁ s)
  (hOps : ∀ o o', φ o = some o' → OperationAgrees ctx₁ ctx₂ root₁ φ ρ β o o')
  (hRegions : ∀ r r', ρ r = some r' → RegionAgrees ctx₁ ctx₂ φ β r r')
  (hBlocks : ∀ b b', β b = some b' → BlockAgrees ctx₁ ctx₂ φ ρ b b')

include hS hOps in
theorem region_defined (hr : s.regionAt path = some region)
    (hm : φ (p.operation path.owner) = some owner') : ∃ r', ρ (p.region path) = some r' := by
  obtain ⟨owner, ho, hi⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨_, _, _, _, _, _, hregions, _⟩ := hOps _ _ hm
  apply array_mapM_defined hregions
  rw [(hS.operations _ _ ho).regions]
  exact Array.mem_map.mpr ⟨path.index, by simpa using (List.getElem?_eq_some_iff.mp hi).1, rfl⟩

include hS hRegions in
theorem block_defined (hb : s.blockAt path = some block)
    (hm : ρ (p.region path.region) = some region') : ∃ b', β (p.block path) = some b' := by
  obtain ⟨region, hr, hi⟩ := Option.bind_eq_some_iff.mp hb
  obtain ⟨_, _, _, hblockChains⟩ := hRegions _ _ hm
  obtain ⟨_, hmap, _⟩ := hblockChains _ (hS.regions _ _ hr).blocks
  apply array_mapM_defined hmap
  exact Array.mem_map.mpr ⟨path.index, by simpa using (List.getElem?_eq_some_iff.mp hi).1, rfl⟩

include hS hOps hRegions hBlocks in
theorem operation_defined (hroot : φ (p.operation []) = some root₂) (ho : s.at path = some op) :
    ∃ o', φ (p.operation path) = some o' := by
  by_cases hn : path = []
  · subst path; exact ⟨root₂, hroot⟩
  obtain ⟨bp, block, i, hb, hi, rfl⟩ := owning_block ho hn
  obtain ⟨region, hr, _⟩ := Option.bind_eq_some_iff.mp hb
  obtain ⟨owner, howner, _⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨owner', hm⟩ := operation_defined hroot howner
  obtain ⟨region', hm⟩ := region_defined hS hOps hr hm
  obtain ⟨block', hm⟩ := block_defined hS hRegions hb hm
  obtain ⟨_, _, _, _, hoperationChains⟩ := hBlocks _ _ hm
  obtain ⟨_, hmap, _⟩ := hoperationChains _ (hS.blocks _ _ hb).operations
  apply array_mapM_defined hmap
  exact Array.mem_map.mpr ⟨i, by simpa using (List.getElem?_eq_some_iff.mp hi).1, rfl⟩
termination_by path.length
decreasing_by
  have hlen := congrArg List.length (show bp.child i = path from by assumption)
  simp only [BlockPath.child, List.length_append, List.length_singleton] at hlen
  omega

include hS hOps hRegions hBlocks in
theorem moved_maps (hroot : φ (p.operation []) = some root₂) :
    (∀ path, (s.at path).isSome → φ (p.operation path) = some ((moved p φ ρ β).operation path)) ∧
    (∀ path, (s.regionAt path).isSome → ρ (p.region path) = some ((moved p φ ρ β).region path)) ∧
    (∀ path, (s.blockAt path).isSome → β (p.block path) = some ((moved p φ ρ β).block path)) := by
  have hop path op ho := operation_defined hS hOps hRegions hBlocks hroot (path := path) (op := op) ho
  have hreg path region (hr : s.regionAt path = some region) : ∃ r', ρ (p.region path) = some r' := by
    obtain ⟨owner, ho, _⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨owner', hm⟩ := hop _ _ ho
    exact region_defined hS hOps hr hm
  refine ⟨?_, ?_, ?_⟩
  · intro path hi
    obtain ⟨op, ho⟩ := Option.isSome_iff_exists.mp hi
    obtain ⟨o', hm⟩ := hop _ _ ho
    simp [moved, hm]
  · intro path hi
    obtain ⟨region, hr⟩ := Option.isSome_iff_exists.mp hi
    obtain ⟨r', hm⟩ := hreg _ _ hr
    simp [moved, hm]
  · intro path hi
    obtain ⟨block, hb⟩ := Option.isSome_iff_exists.mp hi
    obtain ⟨region, hr, _⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨r', hm⟩ := hreg _ _ hr
    obtain ⟨b', hm⟩ := block_defined hS hRegions hb hm
    simp [moved, hm]

end Coverage

section Realization

variable (hS : p.Realizes ctx₁ s)
  (hO : ∀ path, (s.at path).isSome → φ (p.operation path) = some (q.operation path))
  (hR : ∀ path, (s.regionAt path).isSome → ρ (p.region path) = some (q.region path))
  (hB : ∀ path, (s.blockAt path).isSome → β (p.block path) = some (q.block path))

include hO hB in
theorem value_maps (hv : (s.valueType v).isSome) :
    renameValue? φ β (p.value v) = some (q.value v) := by
  cases v with
  | argument path i =>
    obtain ⟨ty, ht⟩ := Option.isSome_iff_exists.mp hv
    obtain ⟨block, hb, _⟩ := Option.bind_eq_some_iff.mp ht
    simp [Placement.value, renameValue?, hB path (by simp [hb])]
  | result path i =>
    obtain ⟨ty, ht⟩ := Option.isSome_iff_exists.mp hv
    obtain ⟨op, ho, _⟩ := Option.bind_eq_some_iff.mp ht
    simp [Placement.value, renameValue?, hO path (by simp [ho])]

include hS hO hR hB in
theorem operation_realizes (href : ReferencesInBounds s) (ho : s.at path = some op)
    (ha : OperationAgrees ctx₁ ctx₂ root₁ φ ρ β (p.operation path) (q.operation path)) :
    OperationRealizes ctx₂ q path op := by
  have a := hS.operations _ _ ho
  obtain ⟨_, hinBounds, hproperties, hlabels, hoperands, hsuccessors, hregions, _⟩ := ha
  refine ⟨hinBounds, (congrArg Prod.fst hlabels).symm.trans a.code,
    (hproperties op.label.code).symm.trans a.properties,
    (congrArg (Prod.snd ∘ Prod.snd) hlabels).symm.trans a.attributes,
    (congrArg (Prod.fst ∘ Prod.snd) hlabels).symm.trans a.results, ?_, ?_, ?_⟩
  · rw [a.operands] at hoperands
    exact Option.some.inj (hoperands.symm.trans (array_mapM_mapped _ _ _ _
      fun v hv => value_maps hO hB ((href _ _ ho).1 v hv)))
  · rw [a.successors] at hsuccessors
    exact Option.some.inj (hsuccessors.symm.trans (array_mapM_mapped _ _ _ _
      fun bp hp => hB bp ((href _ _ ho).2 bp hp)))
  · rw [a.regions] at hregions
    exact Option.some.inj (hregions.symm.trans (array_mapM_mapped _ _ _ _ fun i hi =>
      hR ⟨path, i⟩ (by simp [Operation.regionAt, ho, List.mem_range.mp (by simpa using hi)])))

include hS hO hB in
theorem region_realizes (hr : s.regionAt path = some region)
    (ha : RegionAgrees ctx₁ ctx₂ φ β (p.region path) (q.region path)) :
    RegionRealizes ctx₂ q path region := by
  have a := hS.regions _ _ hr
  obtain ⟨owner, ho, _⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨_, hinBounds, hparent, hblockChains⟩ := ha
  refine ⟨hinBounds, ?_, ?_⟩
  · simpa [a.parent, hO path.owner (by simp [ho])] using hparent.symm
  · obtain ⟨bs, hm, hc⟩ := hblockChains _ a.blocks
    have he := array_mapM_mapped (List.range region.blocks.length).toArray _ _ _ fun i hi =>
      hB ⟨path, i⟩ (by simp [Operation.blockAt, hr, List.mem_range.mp (by simpa using hi)])
    rw [Option.some.inj (hm.symm.trans he)] at hc
    exact hc

include hS hR hO in
theorem block_realizes (hb : s.blockAt path = some block)
    (ha : BlockAgrees ctx₁ ctx₂ φ ρ (p.block path) (q.block path)) :
    BlockRealizes ctx₂ q path block := by
  have a := hS.blocks _ _ hb
  obtain ⟨region, hr, _⟩ := Option.bind_eq_some_iff.mp hb
  obtain ⟨_, hinBounds, harguments, hparent, hoperationChains⟩ := ha
  refine ⟨hinBounds, ?_, harguments.symm.trans a.arguments, ?_⟩
  · simpa [a.parent, hR path.region (by simp [hr])] using hparent.symm
  · obtain ⟨os, hm, hc⟩ := hoperationChains _ a.operations
    have he := array_mapM_mapped (List.range block.operations.length).toArray _ _ _ fun i hi =>
      hO (path.child i) (by
        have hx := child_at hb (List.getElem?_eq_getElem (List.mem_range.mp (by simpa using hi)))
        simp [hx])
    rw [Option.some.inj (hm.symm.trans he)] at hc
    exact hc

end Realization

/-- Rooted isomorphism preserves the independent representation relation. -/
theorem represents_transport (hiso : RootedIso ctx₁ root₁ ctx₂ root₂)
    (hrep : Represents ctx₁ root₁ s) : Represents ctx₂ root₂ s := by
  obtain ⟨href, p, rfl, hS⟩ := hrep
  obtain ⟨φ, ρ, β, hφ, hρ, hβ, hroot, hOps, hRegions, hBlocks⟩ := hiso
  let q := moved p φ ρ β
  obtain ⟨hO, hR, hB⟩ := moved_maps hS hOps hRegions hBlocks hroot
  refine ⟨href, q, by simp [q, moved, hroot], ?_⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a b ha hb he
    exact hS.injective.1 a b ha hb (hφ ((hO a ha).trans (congrArg some he)) (hO b hb))
  · intro a b ha hb he
    exact hS.injective.2.1 a b ha hb (hρ ((hR a ha).trans (congrArg some he)) (hR b hb))
  · intro a b ha hb he
    exact hS.injective.2.2 a b ha hb (hβ ((hB a ha).trans (congrArg some he)) (hB b hb))
  · intro path op ho
    exact operation_realizes hS hO hR hB href ho (hOps _ _ (hO path (by simp [ho])))
  · intro path region hr
    exact region_realizes hS hO hB hr (hRegions _ _ (hR path (by simp [hr])))
  · intro path block hb
    exact block_realizes hS hO hR hb (hBlocks _ _ (hB path (by simp [hb])))

/-- Once a builder supplies one representation, all representations are exactly
the rooted-isomorphism class of that result. -/
theorem represents_iff_iso (canonical : Represents ctx₂ root₂ s) :
    Represents ctx₁ root₁ s ↔ RootedIso ctx₁ root₁ ctx₂ root₂ :=
  ⟨fun h => represents_unique h canonical,
   fun h => represents_transport h.symm canonical⟩

#print axioms represents_transport
#print axioms represents_iff_iso

end Veir.SkeletonPrototype.Transport
