import Experiment.Skeleton.Builder.RegionLists
import Experiment.Skeleton.Builder.DetachedInjectivity

namespace Veir.SkeletonPrototype.RecursiveMaterializer

variable {Code : Type} [HasOpInfo Code]
variable {entry : IRContext Code} {ctx : WfIRContext Code}

private theorem related_bind {R : α → β → Prop} {S : γ → δ → Prop}
    {a : Option α} {b : Option β} {f : α → Option γ} {g : β → Option δ}
    (pair : Option.Rel R a b) (step : ∀ x y, R x y → Option.Rel S (f x) (g y)) :
    Option.Rel S (a.bind f) (b.bind g) := by
  cases pair with
  | none => exact .none
  | some h => exact step _ _ h

private theorem related_present {R : α → β → Prop} {a : Option α} {b : Option β}
    (pair : Option.Rel R a b) : a.isSome = b.isSome := by cases pair <;> rfl

private theorem related_right {R : α → β → Prop} {a : Option α} {b : β}
    (pair : Option.Rel R a (some b)) : ∃ x, a = some x ∧ R x b := by
  cases pair with | some h => exact ⟨_, rfl, h⟩

private theorem related_left {R : α → β → Prop} {a : α} {b : Option β}
    (pair : Option.Rel R (some a) b) : ∃ y, b = some y ∧ R a y := by
  cases pair with | some h => exact ⟨_, rfl, h⟩

private theorem indexed_array {items : List α} {n : Nat} {index : Nat → β} {field : α → β}
    (lengths : n = items.length) (atIndex : ∀ i (hi : i < items.length), index i = field items[i]) :
    (List.range n).toArray.map index = (items.map field).toArray := by
  subst n
  apply Array.ext
  · simp
  · intro i hi hj
    simpa using atIndex i (by simpa using hj)

theorem BlocksPlaced.length {sources layouts} (h : BlocksPlaced entry ctx sources layouts) :
    sources.length = layouts.length := by induction h <;> simp_all

theorem RegionsPlaced.length {sources layouts} (h : RegionsPlaced entry ctx sources layouts) :
    sources.length = layouts.length := by induction h <;> simp_all

theorem ChildrenPlaced.index {sources layouts} (h : ChildrenPlaced entry ctx sources layouts) (i : Nat) :
    Option.Rel (fun source layout => FreshLayout entry layout ∧ LayoutDomain source layout ∧
      (proofPlacement layout).Realizes ctx (eraseReferences source)) sources[i]? layouts[i]? := by
  induction h generalizing i with
  | nil => exact .none
  | cons fresh domain shape _ ih =>
    cases i with
    | zero => exact .some ⟨fresh, domain, shape⟩
    | succ i => exact ih i

theorem BlocksPlaced.index {sources layouts} (h : BlocksPlaced entry ctx sources layouts) (i : Nat) :
    Option.Rel (fun source layout => BlockPlaced entry ctx layout.pointer source.arguments source.operations layout.operations)
      sources[i]? layouts[i]? := by
  induction h generalizing i with
  | nil => exact .none
  | cons body _ ih =>
    cases i with
    | zero => exact .some body
    | succ i => exact ih i

theorem RegionsPlaced.index {sources layouts} (h : RegionsPlaced entry ctx sources layouts) (i : Nat) :
    Option.Rel (RegionPlaced entry ctx) sources[i]? layouts[i]? := by
  induction h generalizing i with
  | nil => exact .none
  | cons body _ ih =>
    cases i with
    | zero => exact .some body
    | succ i => exact ih i

variable {label : Label Code} {sources : List (Region (Operation Code))}
variable {root : OperationPtr} {layouts : List (RegionLayout OperationLayout)}

/-- Direct container and child correspondence is independent of mutation. -/
theorem RegionsPlaced.block_index (h : RegionsPlaced entry ctx sources layouts) (r i : Nat) :
    Option.Rel (fun source layout => BlockPlaced entry ctx layout.pointer source.arguments source.operations layout.operations)
      ((Operation.mk label sources).blockAt ⟨⟨[], r⟩, i⟩)
      ((OperationLayout.mk root layouts).blockAt ⟨⟨[], r⟩, i⟩) :=
  related_bind (h.index r) (fun _ _ body => body.placed.index i)

theorem RegionsPlaced.child_index (h : RegionsPlaced entry ctx sources layouts) (step : Step) :
    Option.Rel (fun source layout => FreshLayout entry layout ∧ LayoutDomain source layout ∧
      (proofPlacement layout).Realizes ctx (eraseReferences source))
      ((Operation.mk label sources).at [step]) ((OperationLayout.mk root layouts).at [step]) := by
  have hblock := h.block_index (label := label) (root := root) step.region step.block
  have pair := related_bind hblock (fun _ _ body => body.placed.index step.operation)
  simpa [Operation.at, Operation.blockAt, Operation.regionAt, Operation.regions,
    OperationLayout.at, OperationLayout.blockAt, OperationLayout.regionAt, OperationLayout.regions,
    Option.bind_assoc] using pair

theorem RegionsPlaced.domain (h : RegionsPlaced entry ctx sources layouts) :
    LayoutDomain (.mk label sources) (.mk root layouts) := by
  apply LayoutDomain.assemble
  · intro i
    exact related_present (h.index i)
  · intro r i
    exact related_present (h.block_index r i)
  · intro step
    exact related_present (h.child_index step)
  · intro step source layout hs hl
    have pair := h.child_index (label := label) (root := root) step
    rw [hs, hl] at pair
    exact (Option.rel_some_some.mp pair).2.1

theorem RegionsPlaced.fresh (h : RegionsPlaced entry ctx sources layouts) (label : Label Code)
    (rootFresh : ¬root.InBounds entry) : FreshLayout entry (.mk root layouts) := by
  apply FreshLayout.assemble (layout := .mk root layouts) rootFresh
  · intro i region hp
    change layouts[i]? = some region at hp
    have pair := h.index i
    rw [hp] at pair
    obtain ⟨_, _, body⟩ := related_right pair
    exact body.freshRegion
  · intro r i block hp
    have pair := h.block_index (label := label) (root := root) r i
    rw [hp] at pair
    obtain ⟨_, _, body⟩ := related_right pair
    exact body.freshBlock
  · intro step layout hp
    have pair := h.child_index (label := label) (root := root) step
    rw [hp] at pair
    obtain ⟨_, _, body⟩ := related_right pair
    exact body.1

theorem RegionsPlaced.regionPointers (h : RegionsPlaced entry ctx sources layouts) :
    (List.range sources.length).toArray.map (fun i => (proofPlacement (.mk root layouts)).region ⟨[], i⟩) =
      (layouts.map RegionLayout.pointer).toArray := by
  apply indexed_array h.length
  intro i hi
  simp [proofPlacement, OperationLayout.regionAt, OperationLayout.at, OperationLayout.regions, hi]

/-- Rebuilds the independent relation solely from root observations, completed
contents and direct-region ownership. Allocation success is not a premise. -/
theorem RegionsPlaced.realizes (h : RegionsPlaced entry ctx sources layouts)
    (rootObservation : OperationRealizes ctx (proofPlacement (.mk root layouts)) []
      (eraseReferences (.mk label sources)))
    (parents : ∀ layout ∈ layouts, layout.pointer.getParent! ctx.raw = some root)
    (detached : root.getParent! ctx.raw = none) :
    (proofPlacement (.mk root layouts)).Realizes ctx (eraseReferences (.mk label sources)) := by
  apply Placement.Realizes.assembleDetachedShape
  · simpa [proofPlacement, OperationLayout.at, OperationLayout.pointer] using detached
  · exact fun _ _ hp => eraseReferences_no_refs hp
  · exact rootObservation
  · intro i region hp
    rw [eraseReferences_regionAt] at hp
    obtain ⟨source, hs, rfl⟩ := Option.map_eq_some_iff.mp hp
    change sources[i]? = some source at hs
    have pair := h.index i
    rw [hs] at pair
    obtain ⟨layout, hl, body⟩ := related_left pair
    have lookup : (OperationLayout.mk root layouts).regionAt ⟨[], i⟩ = some layout := hl
    have ptr := proofPlacement_region lookup
    refine ⟨ptr ▸ body.blocks.inBounds, ?_, ?_⟩
    · rw [ptr]
      simpa [proofPlacement, OperationLayout.at, OperationLayout.pointer] using
        parents layout (List.mem_of_getElem? hl)
    · rw [ptr]
      have pointers : (List.range (source.blocks.map (fun b =>
          (⟨b.arguments, b.operations.map eraseReferences⟩ : Block (Operation Code)))).length).toArray.map
          (fun b => (proofPlacement (.mk root layouts)).block ⟨⟨[], i⟩, b⟩) =
          (layout.blocks.map BlockLayout.pointer).toArray := by
        apply indexed_array (by simpa using body.placed.length)
        intro j hj
        simp [proofPlacement, OperationLayout.blockAt, lookup, hj]
      rw [pointers]
      exact body.blocks
  · intro r i block hp
    rw [eraseReferences_blockAt] at hp
    obtain ⟨source, hs, rfl⟩ := Option.map_eq_some_iff.mp hp
    have pair := h.block_index (label := label) (root := root) r i
    rw [hs] at pair
    obtain ⟨layout, hl, body⟩ := related_left pair
    have ptr := proofPlacement_block hl
    obtain ⟨sourceRegion, hsRegion, hsBlock⟩ := Option.bind_eq_some_iff.mp hs
    change sources[r]? = some sourceRegion at hsRegion
    have regionPair := h.index r
    rw [hsRegion] at regionPair
    obtain ⟨regionLayout, hrLayout, regionBody⟩ := related_left regionPair
    have hblock : regionLayout.blocks[i]? = some layout := by
      simpa [OperationLayout.blockAt, OperationLayout.regionAt, OperationLayout.at,
        OperationLayout.regions, hrLayout] using hl
    have regionPtr := proofPlacement_region (show (OperationLayout.mk root layouts).regionAt ⟨[], r⟩ =
      some regionLayout from hrLayout)
    refine ⟨ptr ▸ body.operations.blockInBounds, ?_, ptr ▸ body.arguments, ?_⟩
    · rw [ptr, regionPtr]
      exact regionBody.blocks.opParent (by
        simp only [List.mem_toArray, List.mem_map]
        exact ⟨layout, List.mem_of_getElem? hblock, rfl⟩)
    · rw [ptr]
      have pointers : (List.range (source.operations.map eraseReferences).length).toArray.map
          (fun j => (proofPlacement (.mk root layouts)).operation (BlockPath.child ⟨⟨[], r⟩, i⟩ j)) =
          (layout.operations.map OperationLayout.pointer).toArray := by
        apply indexed_array (by simpa using body.placed.length)
        intro j hj
        simp [proofPlacement, OperationLayout.at, OperationLayout.regions, BlockPath.child,
          hrLayout, hblock, hj]
      rw [pointers]
      exact body.operations
  · intro step child hp
    rw [eraseReferences_at] at hp
    obtain ⟨source, hs, rfl⟩ := Option.map_eq_some_iff.mp hp
    have pair := h.child_index (label := label) (root := root) step
    rw [hs] at pair
    obtain ⟨layout, hl, body⟩ := related_left pair
    rw [proofPlacement_below hl]
    exact body.2.2

end Veir.SkeletonPrototype.RecursiveMaterializer
