import Veir.Parser.LLVM.Expansion

namespace Veir.LLVMFrontend

open Skeleton

variable {Code : Type} [IsOpCode Code]

theorem rebase_mk (pre : OpPath) (label : Skeleton.Label Code)
    (regions : List (Skeleton.Region (Skeleton.Operation Code))) :
    rebase pre (.mk label regions) = .mk { label with
      operands := label.operands.map (ValueRef.prefixed pre)
      successors := label.successors.map (BlockPath.prefixed pre) }
      (regions.map fun r => ⟨r.blocks.map fun b =>
        ⟨b.arguments, b.operations.map (rebase pre)⟩⟩) := by
  simp [rebase, Skeleton.Operation.fold, foldRegions_eq_map]

theorem rebase_at (pre path : OpPath) (tree : Skeleton.Operation Code) :
    (rebase pre tree).at path = (tree.at path).map (rebase pre) := by
  induction path generalizing tree with
  | nil => rfl
  | cons step rest ih =>
    cases tree with
    | mk label regions =>
      cases hr : regions[step.region]? with
      | none => simp [rebase_mk, Skeleton.Operation.at, Skeleton.Operation.regions, hr]
      | some region =>
        cases hb : region.blocks[step.block]? with
        | none => simp [rebase_mk, Skeleton.Operation.at, Skeleton.Operation.regions, hr, hb]
        | some block =>
          cases ho : block.operations[step.operation]? with
          | none => simp [rebase_mk, Skeleton.Operation.at, Skeleton.Operation.regions, hr, hb, ho]
          | some op => simp [rebase_mk, Skeleton.Operation.at, Skeleton.Operation.regions, hr, hb, ho, ih]

theorem rebase_blockAt (pre : OpPath) (tree : Skeleton.Operation Code) (path : BlockPath) :
    (rebase pre tree).blockAt path = (tree.blockAt path).map
      (fun b => ⟨b.arguments, b.operations.map (rebase pre)⟩) := by
  unfold Skeleton.Operation.blockAt Skeleton.Operation.regionAt
  rw [rebase_at]
  cases ho : tree.at path.region.owner with
  | none => simp
  | some op =>
    cases op with
    | mk label regions =>
      cases hr : regions[path.region.index]? with
      | none => simp [rebase_mk, Skeleton.Operation.regions, hr]
      | some region => simp [rebase_mk, Skeleton.Operation.regions, hr]

/-- Rebasing changes references, not the definitions observed at a local address. -/
theorem rebase_valueType (pre : OpPath) (tree : Skeleton.Operation Code) (ref : ValueRef) :
    (rebase pre tree).valueType ref = tree.valueType ref := by
  cases ref with
  | argument block i =>
    simp only [Skeleton.Operation.valueType, rebase_blockAt]
    cases tree.blockAt block <;> rfl
  | result path i =>
    simp only [Skeleton.Operation.valueType, rebase_at]
    cases tree.at path with
    | none => rfl
    | some op => cases op; simp [rebase_mk, Skeleton.Operation.label]

/-- This is relative closure: a rebased subtree need not be closed as a standalone root. -/
theorem rebase_relative (pre : OpPath) {tree : Skeleton.Operation Code} (h : ReferencesInBounds tree) :
    RelativeReferencesInBounds (rebase pre tree) pre := by
  intro path op hp
  rw [rebase_at] at hp
  obtain ⟨source, hs, rfl⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨hv, hb⟩ := h path source hs
  cases source with
  | mk label regions =>
    constructor
    · intro ref hm
      simp only [rebase_mk, Skeleton.Operation.label] at hm
      obtain ⟨v, hmem, rfl⟩ := Array.mem_map.mp hm
      exact ⟨v, rfl, by simpa only [rebase_valueType] using hv v hmem⟩
    · intro block hm
      simp only [rebase_mk, Skeleton.Operation.label] at hm
      obtain ⟨b, hmem, rfl⟩ := Array.mem_map.mp hm
      exact ⟨b, rfl, by simpa only [rebase_blockAt, Option.isSome_map] using hb b hmem⟩

#print axioms rebase_at
#print axioms rebase_valueType
#print axioms rebase_relative

end Veir.LLVMFrontend
