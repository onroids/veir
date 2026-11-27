import Experiment.LLVM.Bounds

namespace Veir.SkeletonPrototype.LLVMExpansion

open LLVMParserProp NameResolutionSketch

theorem functionOp_relative_bounds
    (h : ∀ (i : Nat) (block : Block Op), blocks[i]? = some block → ∀ op ∈ block.operations,
      SafeLeaf (functionOp header blocks) path op) :
    RelativeReferencesInBounds (functionOp header blocks) path := by
  intro address op ho
  cases address with
  | nil =>
    cases ho
    constructor <;> simp [functionOp, Operation.label]
  | cons step rest =>
    obtain ⟨region, blockIndex, opIndex⟩ := step
    cases region with
    | succ region => simp [functionOp, Operation.at, Operation.regions] at ho
    | zero =>
      change (blocks[blockIndex]?).bind (fun block =>
        block.operations[opIndex]?.bind (fun child => child.at rest)) = some op at ho
      obtain ⟨block, hb, ho⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨child, hc, hr⟩ := Option.bind_eq_some_iff.mp ho
      have hs := h blockIndex block hb child (List.mem_of_getElem? hc)
      cases rest with
      | nil => cases hr; exact hs.2
      | cons step rest => simp [Operation.at, hs.1] at hr

/-- Operands and successors in the nested function are absolute, while their
validity is observed at relative locations within that function's tree. -/
theorem expandFunction_relative_bounds (hd : FunctionDomain f)
    (he : expandFunction path f = .ok tree) : RelativeReferencesInBounds tree path := by
  obtain ⟨blocks, rfl, hblocks⟩ := expandFunction_blocks he
  apply functionOp_relative_bounds
  intro i target ht op hop
  have hi : i < f.blocks.size := by
    have hi := (List.getElem?_eq_some_iff.mp ht).1
    simpa only [← hblocks.length_eq, List.length_zipIdx, Array.length_toList] using hi
  have hs : f.blocks[i]? = some f.blocks[i] := Array.getElem?_eq_getElem hi
  obtain ⟨target', ht', hx⟩ := expanded_block_at hblocks hs
  have hsame : target' = target := Option.some.inj (ht'.symm.trans ht)
  subst target'
  exact expanded_block_safe hd he ht hx op hop

theorem expandFunction_closed (hd : FunctionDomain f)
    (he : expandFunction [] f = .ok tree) : ReferencesInBounds tree :=
  (relativeReferencesInBounds_nil tree).mp (expandFunction_relative_bounds hd he)

theorem expandFunction_total_relative (hd : FunctionDomain f) (path : OpPath) :
    ∃ tree, expandFunction path f = .ok tree ∧ RelativeReferencesInBounds tree path := by
  obtain ⟨tree, he⟩ := expandFunction_total path hd
  exact ⟨tree, he, expandFunction_relative_bounds hd he⟩

theorem expandModule_closed (hd : ModuleDomain m)
    (he : expandModule m = .ok tree) : ReferencesInBounds tree := by
  unfold expandModule at he
  obtain ⟨functions, hf, he⟩ := Except.bind_eq_ok.mp he
  cases he
  have hfunctions := mapM_result_relation hf
  apply Operation.referencesInBounds_of_children
  · constructor <;> simp [moduleOp, Operation.label]
  · intro step child hc
    obtain ⟨region, block, index⟩ := step
    cases region with
    | succ region => simp [moduleOp, Operation.at, Operation.regions] at hc
    | zero =>
      cases block with
      | succ block => simp [moduleOp, Operation.at, Operation.regions] at hc
      | zero =>
        simp [moduleOp, Operation.at, Operation.regions] at hc
        have hi : index < m.funcs.length := by
          have hi := (List.getElem?_eq_some_iff.mp hc).1
          simpa only [← hfunctions.length_eq, List.length_zipIdx] using hi
        have hs : m.funcs[index]? = some m.funcs[index] := List.getElem?_eq_getElem hi
        have hz : m.funcs.zipIdx[index]? = some (m.funcs[index], index) := by simp [hs]
        have hexpand := hfunctions.getElem? hz hc
        exact expandFunction_relative_bounds (hd _ (List.mem_of_getElem? hs)) hexpand

/-- Complete pure module expansion succeeds on the explicit source domain and
returns a closed skeleton. This does not assert old graph-lowering equivalence. -/
theorem expandModule_total_closed (hd : ModuleDomain m) :
    ∃ tree, expandModule m = .ok tree ∧ ReferencesInBounds tree := by
  obtain ⟨tree, he⟩ := expandModule_total hd
  exact ⟨tree, he, expandModule_closed hd he⟩

#print axioms expandFunction_relative_bounds
#print axioms expandFunction_closed
#print axioms expandFunction_total_relative
#print axioms expandModule_closed
#print axioms expandModule_total_closed

end Veir.SkeletonPrototype.LLVMExpansion
