import Experiment.Skeleton.Builder.Skeleton

namespace Veir.SkeletonPrototype

variable {Code : Type} [IsOpCode Code]

theorem foldOperations_eq_map (algebra : Label Code → List (Region α) → α)
    (operations : List (Operation Code)) :
    foldOperations algebra operations = operations.map (fun op => op.fold algebra) := by
  induction operations with
  | nil => simp [foldOperations]
  | cons op ops ih => simp [foldOperations, ih]

theorem foldBlocks_eq_map (algebra : Label Code → List (Region α) → α)
    (blocks : List (Block (Operation Code))) :
    foldBlocks algebra blocks = blocks.map (fun b =>
      ⟨b.arguments, b.operations.map (fun op => op.fold algebra)⟩) := by
  induction blocks with
  | nil => simp [foldBlocks]
  | cons block blocks ih => cases block; simp [foldBlocks, foldOperations_eq_map, ih]

theorem foldRegions_eq_map (algebra : Label Code → List (Region α) → α)
    (regions : List (Region (Operation Code))) :
    foldRegions algebra regions = regions.map (fun r =>
      ⟨r.blocks.map (fun b => ⟨b.arguments, b.operations.map (fun op => op.fold algebra)⟩)⟩) := by
  induction regions with
  | nil => simp [foldRegions]
  | cons region regions ih => cases region; simp [foldRegions, foldBlocks_eq_map, ih]

theorem eraseReferences_mk (label : Label Code) (regions : List (Region (Operation Code))) :
    eraseReferences (.mk label regions) =
      .mk { label with operands := #[], successors := #[] }
        (regions.map fun r => ⟨r.blocks.map fun b =>
          ⟨b.arguments, b.operations.map eraseReferences⟩⟩) := by
  simp [eraseReferences, Operation.fold, foldRegions_eq_map]

theorem eraseReferences_at (skeleton : Operation Code) (path : OpPath) :
    (eraseReferences skeleton).at path = (skeleton.at path).map eraseReferences := by
  induction path generalizing skeleton with
  | nil => rfl
  | cons step rest ih =>
    cases skeleton with
    | mk label regions =>
      cases hr : regions[step.region]? with
      | none => simp [eraseReferences_mk, Operation.at, Operation.regions, hr]
      | some region =>
        cases hb : region.blocks[step.block]? with
        | none => simp [eraseReferences_mk, Operation.at, Operation.regions, hr, hb]
        | some block =>
          cases ho : block.operations[step.operation]? with
          | none => simp [eraseReferences_mk, Operation.at, Operation.regions, hr, hb, ho]
          | some op => simp [eraseReferences_mk, Operation.at, Operation.regions, hr, hb, ho, ih]

theorem eraseReferences_closed (skeleton : Operation Code) :
    ReferencesInBounds (eraseReferences skeleton) := by
  intro path op hp
  rw [eraseReferences_at] at hp
  obtain ⟨source, _, rfl⟩ := Option.map_eq_some_iff.mp hp
  cases source with
  | mk label regions => simp [eraseReferences_mk, Operation.label]

theorem eraseReferences_regionAt (s : Operation Code) (path : RegionPath) :
    (eraseReferences s).regionAt path = (s.regionAt path).map (fun r =>
      ⟨r.blocks.map (fun b => ⟨b.arguments, b.operations.map eraseReferences⟩)⟩) := by
  unfold Operation.regionAt
  rw [eraseReferences_at]
  cases ho : s.at path.owner with
  | none => simp
  | some op =>
    cases op with
    | mk label regions => simp [eraseReferences_mk, Operation.regions]

theorem eraseReferences_blockAt (s : Operation Code) (path : BlockPath) :
    (eraseReferences s).blockAt path = (s.blockAt path).map (fun b =>
      ⟨b.arguments, b.operations.map eraseReferences⟩) := by
  unfold Operation.blockAt
  rw [eraseReferences_regionAt]
  cases hr : s.regionAt path.region <;> simp

theorem eraseReferences_regionAt_isSome (s : Operation Code) (path : RegionPath) :
    ((eraseReferences s).regionAt path).isSome = (s.regionAt path).isSome := by
  rw [eraseReferences_regionAt]
  simp

theorem eraseReferences_blockAt_isSome (s : Operation Code) (path : BlockPath) :
    ((eraseReferences s).blockAt path).isSome = (s.blockAt path).isSome := by
  rw [eraseReferences_blockAt]
  simp

end Veir.SkeletonPrototype
