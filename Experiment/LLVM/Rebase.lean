import Experiment.LLVM.Expansion

namespace Veir.LLVMFrontend

open SkeletonPrototype

variable {Code : Type} [IsOpCode Code]

theorem rebase_mk (pre : OpPath) (label : SkeletonPrototype.Label Code)
    (regions : List (SkeletonPrototype.Region (SkeletonPrototype.Operation Code))) :
    rebase pre (.mk label regions) = .mk { label with
      operands := label.operands.map (ValueRef.prefixed pre)
      successors := label.successors.map (BlockPath.prefixed pre) }
      (regions.map fun r => ⟨r.blocks.map fun b =>
        ⟨b.arguments, b.operations.map (rebase pre)⟩⟩) := by
  simp [rebase, SkeletonPrototype.Operation.fold, foldRegions_eq_map]

theorem rebase_at (pre path : OpPath) (tree : SkeletonPrototype.Operation Code) :
    (rebase pre tree).at path = (tree.at path).map (rebase pre) := by
  induction path generalizing tree with
  | nil => rfl
  | cons step rest ih =>
    cases tree with
    | mk label regions =>
      cases hr : regions[step.region]? with
      | none => simp [rebase_mk, SkeletonPrototype.Operation.at, SkeletonPrototype.Operation.regions, hr]
      | some region =>
        cases hb : region.blocks[step.block]? with
        | none => simp [rebase_mk, SkeletonPrototype.Operation.at, SkeletonPrototype.Operation.regions, hr, hb]
        | some block =>
          cases ho : block.operations[step.operation]? with
          | none => simp [rebase_mk, SkeletonPrototype.Operation.at, SkeletonPrototype.Operation.regions, hr, hb, ho]
          | some op => simp [rebase_mk, SkeletonPrototype.Operation.at, SkeletonPrototype.Operation.regions, hr, hb, ho, ih]

theorem rebase_blockAt (pre : OpPath) (tree : SkeletonPrototype.Operation Code) (path : BlockPath) :
    (rebase pre tree).blockAt path = (tree.blockAt path).map
      (fun b => ⟨b.arguments, b.operations.map (rebase pre)⟩) := by
  unfold SkeletonPrototype.Operation.blockAt SkeletonPrototype.Operation.regionAt
  rw [rebase_at]
  cases ho : tree.at path.region.owner with
  | none => simp
  | some op =>
    cases op with
    | mk label regions =>
      cases hr : regions[path.region.index]? with
      | none => simp [rebase_mk, SkeletonPrototype.Operation.regions, hr]
      | some region => simp [rebase_mk, SkeletonPrototype.Operation.regions, hr]

/-- Rebasing changes references, not the definitions observed at a local address. -/
theorem rebase_valueType (pre : OpPath) (tree : SkeletonPrototype.Operation Code) (ref : ValueRef) :
    (rebase pre tree).valueType ref = tree.valueType ref := by
  cases ref with
  | argument block i =>
    simp only [SkeletonPrototype.Operation.valueType, rebase_blockAt]
    cases tree.blockAt block <;> rfl
  | result path i =>
    simp only [SkeletonPrototype.Operation.valueType, rebase_at]
    cases tree.at path with
    | none => rfl
    | some op => cases op; simp [rebase_mk, SkeletonPrototype.Operation.label]

/-- This is relative closure: a rebased subtree need not be closed as a standalone root. -/
theorem rebase_relative (pre : OpPath) {tree : SkeletonPrototype.Operation Code} (h : ReferencesInBounds tree) :
    RelativeReferencesInBounds (rebase pre tree) pre := by
  intro path op hp
  rw [rebase_at] at hp
  obtain ⟨source, hs, rfl⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨hv, hb⟩ := h path source hs
  cases source with
  | mk label regions =>
    constructor
    · intro ref hm
      simp only [rebase_mk, SkeletonPrototype.Operation.label] at hm
      obtain ⟨v, hmem, rfl⟩ := Array.mem_map.mp hm
      exact ⟨v, rfl, by simpa only [rebase_valueType] using hv v hmem⟩
    · intro block hm
      simp only [rebase_mk, SkeletonPrototype.Operation.label] at hm
      obtain ⟨b, hmem, rfl⟩ := Array.mem_map.mp hm
      exact ⟨b, rfl, by simpa only [rebase_blockAt, Option.isSome_map] using hb b hmem⟩

#print axioms rebase_at
#print axioms rebase_valueType
#print axioms rebase_relative

end Veir.LLVMFrontend
