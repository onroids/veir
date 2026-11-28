import Experiment.LLVM.Definitions

namespace Veir.LLVMFrontend

open LLVMParserProp NameResolutionSketch LLVMSource SkeletonPrototype

/-- A segment of the final block, addressed by its local starting index. -/
def OpsAt (tree : Op) (b : BlockPath) (start : Nat) (ops : List Op) : Prop :=
  ∀ i op, ops[i]? = some op → tree.at (b.child (start + i)) = some op

theorem OpsAt.left (h : OpsAt tree b start (xs ++ ys)) : OpsAt tree b start xs := by
  intro i op hi
  exact h i op ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1).trans hi)

theorem OpsAt.right (h : OpsAt tree b start (xs ++ ys)) :
    OpsAt tree b (start + xs.length) ys := by
  intro i op hi
  have hh := h (xs.length + i) op (by rw [List.getElem?_append_right (by omega)]; simpa using hi)
  simpa only [Nat.add_assoc] using hh

theorem function_opsAt (hb : f.blocks[i]? = some source) :
    OpsAt (function f) (bodyBlock [] i) 0
      (block f (definitionLocations f) source i).operations := by
  intro k op ho
  simp [function, functionOp, bodyBlock, BlockPath.child, SkeletonPrototype.Operation.at,
    SkeletonPrototype.Operation.regions, List.getElem?_map, List.getElem?_zipIdx, hb, ho]

theorem operands_finish (defs : Array ValueRef) (b : BlockPath)
    (inputs : List (LLType × ResolvedValue)) (next : Nat) :
    (operands defs b inputs next).1 = next + (operands defs b inputs next).2.2.length := by
  induction inputs generalizing next with
  | nil => simp [operands]
  | cons input rest ih =>
    obtain ⟨ty, value⟩ := input
    simp only [operands, List.length_append, Array.length_toList, literalOps_size]
    simpa only [Nat.add_assoc] using ih (next + literalOpCount value)

end Veir.LLVMFrontend
