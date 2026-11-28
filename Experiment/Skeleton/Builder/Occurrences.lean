import Experiment.Skeleton.Builder.Enumeration
import Experiment.Skeleton.Builder.UseReads
import Experiment.Skeleton.Builder.UseLinks

namespace Veir.SkeletonPrototype.Builder
variable {Code : Type} [IsOpCode Code]

theorem operand_cases (s : Operation Code) {u : OpOperandPtr} (h : u.InBounds (ofSkeleton s)) :
    ∃ path op, s.at path = some op ∧ u.op = (index s).placement.operation path ∧
      u.index < op.label.operands.size := by
  obtain ⟨hop, hi⟩ := OpOperandPtr.inBounds_def.mp h
  obtain ⟨path, op, hp, he⟩ := operation_cases s hop
  refine ⟨path, op, hp, he, ?_⟩
  rw [← OperationPtr.getNumOperands!_eq_getNumOperands hop] at hi
  simpa [he, numOperands_raw, operation_read! s (path := path) (by simp [hp]), rawOperation, hp] using hi

theorem operand_inBounds (s : Operation Code) (hp : s.at path = some op)
    (hi : i < op.label.operands.size) :
    (OpOperandPtr.mk ((index s).placement.operation path) i).InBounds (ofSkeleton s) := by
  apply OpOperandPtr.InBounds_iff
  · exact operation_inBounds s (by simp [hp])
  · simpa [numOperands_raw, operation_read! s (path := path) (by simp [hp]), rawOperation, hp] using hi

theorem operand_reads (s : Operation Code) (hp : s.at path = some op)
    (hi : i < op.label.operands.size) :
    let u := OpOperandPtr.mk ((index s).placement.operation path) i
    let v := (index s).placement.value op.label.operands[i]
    let us := uses (operandRows s (index s)) v
    (u.getValue! (ofSkeleton s), u.getNextUse! (ofSkeleton s), u.getBack! (ofSkeleton s)) =
      (v, us[us.idxOf u + 1]?, (before us (us.idxOf u)).map .operandNextUse |>.getD (.valueFirstUse v)) := by
  dsimp only
  rw [operand_fields_raw, operation_read! s (by simp [hp])]
  simp [rawOperation, hp, hi, (operand_index_links hp hi).1, (operand_index_links hp hi).2]

/-- Exhaustive characterization of actual arena operands, not an assumed table. -/
theorem row_mem_iff (s : Operation Code) :
    (u, v) ∈ operandRows s (index s) ↔ u.InBounds (ofSkeleton s) ∧ u.getValue! (ofSkeleton s) = v := by
  constructor
  · intro hm
    obtain ⟨path, hp, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨⟨ref, i⟩, hi, he⟩ := List.mem_map.mp hm
    obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp ((index_operations s path).mp hp)
    have hir : op.label.operands[i]? = some ref := by
      simpa [hop, List.mem_zipIdx_iff_getElem?] using hi
    obtain ⟨hib, hval⟩ := Array.getElem?_eq_some_iff.mp hir
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨operand_inBounds s hop hib, by simpa [hval] using congrArg Prod.fst (operand_reads s hop hib)⟩
  · rintro ⟨hu, hv⟩
    obtain ⟨path, op, hp, he, hi⟩ := operand_cases s hu
    cases u with
    | mk owner i =>
      dsimp only at he hi hv
      subst owner
      rw [← hv, (Prod.mk.inj (operand_reads s hp hi)).1]
      apply List.mem_flatMap.mpr
      refine ⟨path, (index_operations s path).mpr (by simp [hp]), ?_⟩
      apply List.mem_map.mpr
      exact ⟨(op.label.operands[i], i), by simp [hp, List.mem_zipIdx_iff_getElem?, hi], rfl⟩

end Veir.SkeletonPrototype.Builder
