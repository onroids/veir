import Experiment.Skeleton.Builder.Assembly
import Experiment.Skeleton.Builder.AllocationSpec

namespace Veir.SkeletonPrototype

open RecursiveMaterializer

theorem OperationLayout.at_append (layout : OperationLayout) (pre post : OpPath) :
    layout.at (pre ++ post) = (layout.at pre).bind (fun child => child.at post) := by
  induction pre generalizing layout with
  | nil => rfl
  | cons step pre ih => simp [OperationLayout.at, ih, Option.bind_assoc]

theorem OperationLayout.regionAt_prefixed (layout : OperationLayout)
    (pre : OpPath) (path : RegionPath) :
    layout.regionAt ⟨pre ++ path.owner, path.index⟩ =
      (layout.at pre).bind (fun child => child.regionAt path) := by
  simp [OperationLayout.regionAt, OperationLayout.at_append, Option.bind_assoc]

theorem OperationLayout.blockAt_prefixed (layout : OperationLayout)
    (pre : OpPath) (path : BlockPath) :
    layout.blockAt ⟨⟨pre ++ path.region.owner, path.region.index⟩, path.index⟩ =
      (layout.at pre).bind (fun child => child.blockAt path) := by
  simp [OperationLayout.blockAt, OperationLayout.regionAt_prefixed, Option.bind_assoc]

/-- The proof-only total placement restricts exactly to each present child;
invalid-path defaults stay local and are never executable reference lookups. -/
theorem proofPlacement_below (h : layout.at pre = some child) :
    (proofPlacement layout).below pre = proofPlacement child := by
  unfold proofPlacement Placement.below
  congr 1 <;> funext path
  · simp [OperationLayout.at_append, h]
  · simp [OperationLayout.regionAt_prefixed, h]
  · simp [OperationLayout.blockAt_prefixed, h]

variable {Code : Type} [HasOpInfo Code] {before : IRContext Code} {after : WfIRContext Code}
variable {s : Operation Code} {layout : OperationLayout}

private theorem bind_isSome_congr {α β γ δ : Type} {a : Option α} {b : Option β}
    {f : α → Option γ} {g : β → Option δ} (present : a.isSome = b.isSome)
    (same : ∀ x y, a = some x → b = some y → (f x).isSome = (g y).isSome) :
    (a.bind f).isSome = (b.bind g).isSome := by
  cases a <;> cases b <;> simp_all

/-- Exact domains assemble by immediate positions and child domains. -/
theorem RecursiveMaterializer.LayoutDomain.assemble
    (directRegions : ∀ i, (s.regionAt ⟨[], i⟩).isSome = (layout.regionAt ⟨[], i⟩).isSome)
    (directBlocks : ∀ r i, (s.blockAt ⟨⟨[], r⟩, i⟩).isSome =
      (layout.blockAt ⟨⟨[], r⟩, i⟩).isSome)
    (present : ∀ step, (s.at [step]).isSome = (layout.at [step]).isSome)
    (children : ∀ step source childLayout, s.at [step] = some source →
      layout.at [step] = some childLayout → LayoutDomain source childLayout) : LayoutDomain s layout := by
  constructor
  · intro path
    cases path with
    | nil => rfl
    | cons step rest =>
      rw [show step :: rest = [step] ++ rest from rfl, Operation.at_append, OperationLayout.at_append]
      exact bind_isSome_congr (present step) (fun a b ha hb => (children step a b ha hb).operations rest)
  · rintro ⟨owner, i⟩
    cases owner with
    | nil => exact directRegions i
    | cons step rest =>
      have hs := Operation.regionAt_prefixed s [step] ⟨rest, i⟩
      have hl := OperationLayout.regionAt_prefixed layout [step] ⟨rest, i⟩
      simp only [List.singleton_append] at hs hl
      rw [hs, hl]
      exact bind_isSome_congr (present step) (fun a b ha hb => (children step a b ha hb).regions ⟨rest, i⟩)
  · rintro ⟨⟨owner, r⟩, i⟩
    cases owner with
    | nil => exact directBlocks r i
    | cons step rest =>
      have hs := Operation.blockAt_prefixed s [step] ⟨⟨rest, r⟩, i⟩
      have hl := OperationLayout.blockAt_prefixed layout [step] ⟨⟨rest, r⟩, i⟩
      simp only [List.singleton_append] at hs hl
      rw [hs, hl]
      exact bind_isSome_congr (present step) (fun a b ha hb => (children step a b ha hb).blocks ⟨⟨rest, r⟩, i⟩)

theorem RecursiveMaterializer.FreshLayout.assemble (root : ¬layout.pointer.InBounds before)
    (directRegions : ∀ i region, layout.regionAt ⟨[], i⟩ = some region → ¬region.pointer.InBounds before)
    (directBlocks : ∀ r i block, layout.blockAt ⟨⟨[], r⟩, i⟩ = some block → ¬block.pointer.InBounds before)
    (children : ∀ step childLayout, layout.at [step] = some childLayout → FreshLayout before childLayout) :
    FreshLayout before layout := by
  constructor
  · intro path op hp
    cases path with
    | nil => cases hp; exact root
    | cons step rest =>
      rw [show step :: rest = [step] ++ rest from rfl, OperationLayout.at_append] at hp
      obtain ⟨child, hc, hp⟩ := Option.bind_eq_some_iff.mp hp
      exact (children step child hc).operations rest op hp
  · rintro ⟨owner, i⟩ region hp
    cases owner with
    | nil => exact directRegions i region hp
    | cons step rest =>
      have he := OperationLayout.regionAt_prefixed layout [step] ⟨rest, i⟩
      simp only [List.singleton_append] at he
      rw [he] at hp
      obtain ⟨child, hc, hp⟩ := Option.bind_eq_some_iff.mp hp
      exact (children step child hc).regions ⟨rest, i⟩ region hp
  · rintro ⟨⟨owner, r⟩, i⟩ block hp
    cases owner with
    | nil => exact directBlocks r i block hp
    | cons step rest =>
      have he := OperationLayout.blockAt_prefixed layout [step] ⟨⟨rest, r⟩, i⟩
      simp only [List.singleton_append] at he
      rw [he] at hp
      obtain ⟨child, hc, hp⟩ := Option.bind_eq_some_iff.mp hp
      exact (children step child hc).blocks ⟨⟨rest, r⟩, i⟩ block hp

theorem RecursiveMaterializer.ShapeAllocated.root_inBounds (h : ShapeAllocated before after s layout) :
    layout.pointer.InBounds after.raw := by
  have ho := (h.shape.operations [] (eraseReferences s) rfl).inBounds
  simpa [proofPlacement, OperationLayout.at] using ho

theorem RecursiveMaterializer.ShapeAllocated.represents (h : ShapeAllocated before after s layout) :
    Represents after layout.pointer (eraseReferences s) := by
  refine ⟨eraseReferences_closed s, proofPlacement layout, ?_, h.shape⟩
  simp [proofPlacement, OperationLayout.at]

end Veir.SkeletonPrototype
