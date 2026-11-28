import Experiment.Skeleton.Builder.Assembly

namespace Veir.SkeletonPrototype

variable {Code : Type} [IsOpCode Code]
variable {ctx : WfIRContext Code} {p : Placement} {s : Operation Code}

theorem Operation.at_snoc {pre : OpPath} {step : Step}
    (h : s.at (pre ++ [step]) = some child) :
    ∃ owner region block, s.at pre = some owner ∧
      owner.regions[step.region]? = some region ∧
      region.blocks[step.block]? = some block ∧ block.operations[step.operation]? = some child := by
  rw [Operation.at_append] at h
  obtain ⟨owner, ho, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨region, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨block, hb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨op, hi, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨owner, region, block, ho, hr, hb, hi⟩

theorem indexedChain_mem {α : Type} {f : Nat → α} {n i : Nat} (hi : i < n) :
    f i ∈ (List.range n).toArray.map f := by
  exact Array.mem_map.mpr ⟨i, by simpa using hi, rfl⟩

theorem OperationRealizes.region_index (h : OperationRealizes ctx p path op)
    (hi : i < op.regions.length) (hj : j < op.regions.length)
    (he : p.region ⟨path, i⟩ = p.region ⟨path, j⟩) : i = j := by
  have hw := ctx.wellFormed.operations (p.operation path) h.inBounds
  have hn : (p.operation path).getNumRegions! ctx.raw = op.regions.length := by
    have hh := congrArg Array.size h.regions
    simpa using hh
  have hri : (p.operation path).getRegion! ctx.raw i = p.region ⟨path, i⟩ := by
    have hh := congrArg (fun a => a[i]?) h.regions
    simp [hi] at hh
    grind
  have hrj : (p.operation path).getRegion! ctx.raw j = p.region ⟨path, j⟩ := by
    have hh := congrArg (fun a => a[j]?) h.regions
    simp [hj] at hh
    grind
  grind [OperationPtr.WellFormed]

theorem RegionRealizes.block_index (h : RegionRealizes ctx p path region)
    (hi : i < region.blocks.length) (hj : j < region.blocks.length)
    (he : p.block ⟨path, i⟩ = p.block ⟨path, j⟩) : i = j := by
  have hinj := RegionPtr.BlockChain_array_injective h.blocks i j (by simpa) (by simpa)
  simp only [Array.getElem_map, List.getElem_toArray, List.getElem_range] at hinj
  grind

theorem BlockRealizes.operation_index (h : BlockRealizes ctx p path block)
    (hi : i < block.operations.length) (hj : j < block.operations.length)
    (he : p.operation (path.child i) = p.operation (path.child j)) : i = j := by
  have hinj := BlockPtr.OpChain_array_injective h.operations i j (by simpa) (by simpa)
  simp only [Array.getElem_map, List.getElem_toArray, List.getElem_range] at hinj
  grind

variable
  (operations : ∀ path op, s.at path = some op → OperationRealizes ctx p path op)
  (regions : ∀ path region, s.regionAt path = some region → RegionRealizes ctx p path region)
  (blocks : ∀ path block, s.blockAt path = some block → BlockRealizes ctx p path block)

include blocks in
theorem observed_parent_snoc {pre : OpPath} {step : Step}
    (h : s.at (pre ++ [step]) = some child) :
    (p.operation (pre ++ [step])).getParent! ctx.raw =
      some (p.block ⟨⟨pre, step.region⟩, step.block⟩) := by
  obtain ⟨owner, region, block, ho, hr, hb, hi⟩ := Operation.at_snoc h
  have hblock : s.blockAt ⟨⟨pre, step.region⟩, step.block⟩ = some block := by
    simp [Operation.blockAt, Operation.regionAt, ho, hr, hb]
  exact (blocks _ _ hblock).operations.opParent (indexedChain_mem (by grind))

/- Equal child pointers identify their containing block, region and operation.
Once the owner paths agree, local ordered containment identifies the final step. -/
include operations regions blocks in
private theorem observed_snoc_eq {a b : OpPath} {i j : Step}
    (ha : (s.at (a ++ [i])).isSome) (hb : (s.at (b ++ [j])).isSome)
    (he : p.operation (a ++ [i]) = p.operation (b ++ [j])) :
    (s.at a).isSome ∧ (s.at b).isSome ∧
      p.operation a = p.operation b ∧ (a = b → i = j) := by
  obtain ⟨opa, hsa⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨opb, hsb⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨oa, ra, ba, hoa, hra, hba, hia⟩ := Operation.at_snoc hsa
  obtain ⟨ob, rb, bb, hob, hrb, hbb, hib⟩ := Operation.at_snoc hsb
  have hrega : s.regionAt ⟨a, i.region⟩ = some ra := by
    simp [Operation.regionAt, hoa, hra]
  have hregb : s.regionAt ⟨b, j.region⟩ = some rb := by
    simp [Operation.regionAt, hob, hrb]
  have hblocka : s.blockAt ⟨⟨a, i.region⟩, i.block⟩ = some ba := by
    simp [Operation.blockAt, hrega, hba]
  have hblockb : s.blockAt ⟨⟨b, j.region⟩, j.block⟩ = some bb := by
    simp [Operation.blockAt, hregb, hbb]
  have blockA := blocks _ _ hblocka
  have blockB := blocks _ _ hblockb
  have regionA := regions _ _ hrega
  have regionB := regions _ _ hregb
  have blockEq : p.block ⟨⟨a, i.region⟩, i.block⟩ = p.block ⟨⟨b, j.region⟩, j.block⟩ := by
    have parentA := observed_parent_snoc blocks hsa
    have parentB := observed_parent_snoc blocks hsb
    grind
  have regionEq : p.region ⟨a, i.region⟩ = p.region ⟨b, j.region⟩ := by
    have parentA := blockA.parent
    have parentB := blockB.parent
    grind
  have ownerEq : p.operation a = p.operation b := by
    have parentA := regionA.parent
    have parentB := regionB.parent
    grind
  refine ⟨by simp [hoa], by simp [hob], ownerEq, ?_⟩
  intro pathEq
  subst b
  have : ob = oa := by grind
  subst ob
  have regionIndex : i.region = j.region :=
    (operations _ _ hoa).region_index (by grind) (by grind) regionEq
  have : rb = ra := by grind
  subst rb
  have blockIndex : i.block = j.block :=
    regionA.block_index (by grind) (by grind) (by simpa [regionIndex] using blockEq)
  have : bb = ba := by grind
  subst bb
  have operationIndex : i.operation = j.operation :=
    blockA.operation_index (by grind) (by grind)
      (by
        change p.operation (a ++ [⟨i.region, i.block, i.operation⟩]) =
          p.operation (a ++ [⟨j.region, j.block, j.operation⟩]) at he
        simpa [BlockPath.child, regionIndex, blockIndex] using he)
  cases i; cases j; simp_all

private theorem snoc_induction {α : Type} {motive : List α → Prop}
    (nil : motive []) (snoc : ∀ xs x, motive xs → motive (xs ++ [x]))
    (xs : List α) : motive xs := by
  have reverse (ys : List α) : motive ys.reverse := by
    induction ys with
    | nil => exact nil
    | cons y ys ih => simpa using snoc ys.reverse y ih
  simpa using reverse xs.reverse

include operations regions blocks in
/-- Builder-only path uniqueness: peeling owners eventually reaches the
detached root. The public representation relation still allows embedded roots. -/
theorem observed_operations_injective
    (detached : (p.operation []).getParent! ctx.raw = none)
    (a b : OpPath) (ha : (s.at a).isSome) (hb : (s.at b).isSome)
    (he : p.operation a = p.operation b) : a = b := by
  induction a using snoc_induction generalizing b with
  | nil =>
    induction b using snoc_induction with
    | nil => rfl
    | snoc b j _ =>
      obtain ⟨op, ho⟩ := Option.isSome_iff_exists.mp hb
      have parent := observed_parent_snoc blocks ho
      rw [← he, detached] at parent
      contradiction
  | snoc a i ih =>
    induction b using snoc_induction with
    | nil =>
      obtain ⟨op, ho⟩ := Option.isSome_iff_exists.mp ha
      have parent := observed_parent_snoc blocks ho
      rw [he, detached] at parent
      contradiction
    | snoc b j _ =>
      obtain ⟨ownerA, ownerB, ownerEq, stepEq⟩ :=
        observed_snoc_eq operations regions blocks ha hb he
      have pathEq := ih b ownerA ownerB ownerEq
      rw [pathEq, stepEq pathEq]

include operations regions blocks in
theorem observed_injective
    (detached : (p.operation []).getParent! ctx.raw = none) : p.InjectiveOn s := by
  have opInjective := observed_operations_injective operations regions blocks detached
  have regionInjective : ∀ a b, (s.regionAt a).isSome → (s.regionAt b).isSome →
      p.region a = p.region b → a = b := by
    intro a b ha hb he
    obtain ⟨ra, hra⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨rb, hrb⟩ := Option.isSome_iff_exists.mp hb
    have obsA := regions a ra hra
    have obsB := regions b rb hrb
    obtain ⟨oa, hoa, hia⟩ := Option.bind_eq_some_iff.mp hra
    obtain ⟨ob, hob, hib⟩ := Option.bind_eq_some_iff.mp hrb
    have ownerEq : p.operation a.owner = p.operation b.owner := by
      have := obsA.parent; have := obsB.parent; grind
    have pathEq := opInjective a.owner b.owner (by simp [hoa]) (by simp [hob]) ownerEq
    have ho : ob = oa := by grind
    subst ob
    change p.region ⟨a.owner, a.index⟩ = p.region ⟨b.owner, b.index⟩ at he
    have indexEq := (operations _ _ hoa).region_index
      (by grind : a.index < oa.regions.length) (by grind : b.index < oa.regions.length)
      (show p.region ⟨a.owner, a.index⟩ = p.region ⟨a.owner, b.index⟩ by simpa [pathEq] using he)
    cases a; cases b; simp_all
  refine ⟨opInjective, regionInjective, ?_⟩
  intro a b ha hb he
  obtain ⟨ba, hba⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨bb, hbb⟩ := Option.isSome_iff_exists.mp hb
  have obsA := blocks a ba hba
  have obsB := blocks b bb hbb
  obtain ⟨ra, hra, hia⟩ := Option.bind_eq_some_iff.mp hba
  obtain ⟨rb, hrb, hib⟩ := Option.bind_eq_some_iff.mp hbb
  have ownerEq : p.region a.region = p.region b.region := by
    have := obsA.parent; have := obsB.parent; grind
  have pathEq := regionInjective a.region b.region (by simp [hra]) (by simp [hrb]) ownerEq
  have hr : rb = ra := by grind
  subst rb
  change p.block ⟨a.region, a.index⟩ = p.block ⟨b.region, b.index⟩ at he
  have indexEq := (regions _ _ hra).block_index
    (by grind : a.index < ra.blocks.length) (by grind : b.index < ra.blocks.length)
    (show p.block ⟨a.region, a.index⟩ = p.block ⟨a.region, b.index⟩ by simpa [pathEq] using he)
  cases a; cases b; simp_all

/-- The allocation pass's pure assembly rule derives global injectivity from
its detached root; callers provide only direct observations and child proofs. -/
theorem Placement.Realizes.assembleDetachedShape {s : Operation Code}
    (detached : (p.operation []).getParent! ctx.raw = none)
    (noReferences : ∀ path op, s.at path = some op →
      op.label.operands = #[] ∧ op.label.successors = #[])
    (root : OperationRealizes ctx p [] s)
    (directRegions : ∀ i region, s.regionAt ⟨[], i⟩ = some region →
      RegionRealizes ctx p ⟨[], i⟩ region)
    (directBlocks : ∀ r i block, s.blockAt ⟨⟨[], r⟩, i⟩ = some block →
      BlockRealizes ctx p ⟨⟨[], r⟩, i⟩ block)
    (children : ∀ step child, s.at [step] = some child →
      (p.below [step]).Realizes ctx child) : p.Realizes ctx s := by
  have hops := OperationRealizes.assembleShape noReferences root children
  have hrs := RegionRealizes.assembleShape directRegions children
  have hbs := BlockRealizes.assembleShape directBlocks children
  exact ⟨observed_injective hops hrs hbs detached, hops, hrs, hbs⟩

end Veir.SkeletonPrototype
