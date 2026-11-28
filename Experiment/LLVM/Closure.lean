import Experiment.LLVM.Bounds
import Experiment.LLVM.Rebase

namespace Veir.LLVMFrontend

open LLVMParserProp NameResolutionSketch LLVMSource SkeletonPrototype

theorem functionOp_closed
    (h : ∀ (i : Nat) (b : SkeletonPrototype.Block Op), blocks[i]? = some b → ∀ op ∈ b.operations,
      SafeLeaf (functionOp header blocks) op) : ReferencesInBounds (functionOp header blocks) := by
  intro address op ho
  cases address with
  | nil => cases ho; constructor <;> simp [functionOp, SkeletonPrototype.Operation.label]
  | cons step rest =>
    obtain ⟨region, bi, oi⟩ := step
    cases region with
    | succ region => simp [functionOp, SkeletonPrototype.Operation.at, SkeletonPrototype.Operation.regions] at ho
    | zero =>
      change (blocks[bi]?).bind (fun b =>
        b.operations[oi]?.bind (fun child => child.at rest)) = some op at ho
      obtain ⟨b, hb, ho⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨child, hc, hr⟩ := Option.bind_eq_some_iff.mp ho
      have hs := h bi b hb child (List.mem_of_getElem? hc)
      cases rest with
      | nil => cases hr; exact hs.2
      | cons step rest => simp [SkeletonPrototype.Operation.at, hs.1] at hr

theorem function_closed (hd : FunctionDomain f) : ReferencesInBounds (function f) := by
  apply functionOp_closed
  intro i target ht
  have hi : i < f.blocks.size := by
    have hi := (List.getElem?_eq_some_iff.mp ht).1
    simpa only [List.length_map, List.length_zipIdx, Array.length_toList] using hi
  have hs : f.blocks[i]? = some f.blocks[i] := Array.getElem?_eq_getElem hi
  have he : target = block f (definitionLocations f) f.blocks[i] i := by
    simpa [List.getElem?_map, List.getElem?_zipIdx, hs] using ht.symm
  subst target
  exact block_safe hd hs

/-- The proof uses direct tile observations and generic rebasing only. -/
theorem expand_closed (m : ValidatedModule) : ReferencesInBounds (expand m) := by
  apply SkeletonPrototype.Operation.referencesInBounds_of_children
  · constructor <;> simp [expand, moduleOp, SkeletonPrototype.Operation.label]
  · intro step child hc
    obtain ⟨region, bi, index⟩ := step
    cases region with
    | succ region => simp [expand, moduleOp, SkeletonPrototype.Operation.at, SkeletonPrototype.Operation.regions] at hc
    | zero =>
      cases bi with
      | succ bi => simp [expand, moduleOp, SkeletonPrototype.Operation.at, SkeletonPrototype.Operation.regions] at hc
      | zero =>
        simp [expand, moduleOp, SkeletonPrototype.Operation.at, SkeletonPrototype.Operation.regions] at hc
        obtain ⟨f, hs, rfl⟩ := hc
        exact rebase_relative _ (function_closed (m.property _ (List.mem_of_getElem? hs)))

theorem expand_sourceReference_type (m : ValidatedModule) (hf : m.val.funcs[i]? = some f)
    {id : ValueId} (ht : f.valueType id = some ty) :
    (expand m).valueType ((sourceReference (definitionLocations f) id).prefixed [⟨0, 0, i⟩]) =
      some (LLVMSource.lowerType ty) := by
  have hc : (expand m).at [⟨0, 0, i⟩] = some (rebase [⟨0, 0, i⟩] (function f)) := by
    simp [expand, moduleOp, SkeletonPrototype.Operation.at, SkeletonPrototype.Operation.regions, hf]
  rw [SkeletonPrototype.Operation.valueType_prefixed, hc, Option.bind_some, rebase_valueType]
  exact sourceReference_type (m.property f (List.mem_of_getElem? hf)) ht

#print axioms function_closed
#print axioms expand_closed
#print axioms expand_sourceReference_type

end Veir.LLVMFrontend
