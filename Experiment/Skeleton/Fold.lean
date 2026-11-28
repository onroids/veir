import Experiment.Skeleton.Schema

namespace Veir.SkeletonPrototype

variable {Code : Type} [IsOpCode Code]

/- Fold the ordered tree while retaining block signatures.
Clients supply the operation algebra. Traversal follows containment, not references. -/
mutual
  def Operation.fold {α : Type} (algebra : Label Code → List (Region α) → α) :
      Operation Code → α
    | .mk label regions => algebra label (foldRegions algebra regions)
  termination_by op => sizeOf op

  def foldRegions {α : Type} (algebra : Label Code → List (Region α) → α) :
      List (Region (Operation Code)) → List (Region α)
    | [] => []
    | ⟨blocks⟩ :: regions => ⟨foldBlocks algebra blocks⟩ :: foldRegions algebra regions
  termination_by regions => sizeOf regions

  def foldBlocks {α : Type} (algebra : Label Code → List (Region α) → α) :
      List (Block (Operation Code)) → List (Block α)
    | [] => []
    | ⟨arguments, operations⟩ :: blocks =>
        ⟨arguments, foldOperations algebra operations⟩ :: foldBlocks algebra blocks
  termination_by blocks => sizeOf blocks

  def foldOperations {α : Type} (algebra : Label Code → List (Region α) → α) :
      List (Operation Code) → List α
    | [] => []
    | op :: ops => op.fold algebra :: foldOperations algebra ops
  termination_by ops => sizeOf ops
end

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

end Veir.SkeletonPrototype
