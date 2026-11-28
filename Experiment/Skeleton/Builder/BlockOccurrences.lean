import Experiment.Skeleton.Builder.Occurrences

namespace Veir.SkeletonPrototype.Builder
variable {Code : Type} [IsOpCode Code]

theorem blockOperand_cases (s : Operation Code) {u : BlockOperandPtr} (h : u.InBounds (ofSkeleton s)) :
    ∃ path op, s.at path = some op ∧ u.op = (index s).placement.operation path ∧
      u.index < op.label.successors.size := by
  obtain ⟨hop, hi⟩ := BlockOperandPtr.inBounds_def.mp h
  obtain ⟨path, op, hp, he⟩ := operation_cases s hop
  refine ⟨path, op, hp, he, ?_⟩
  rw [← OperationPtr.getNumSuccessors!_eq_getNumSuccessors hop] at hi
  simpa [he, numSuccessors_raw, operation_read! s (path := path) (by simp [hp]), rawOperation, hp] using hi

theorem blockOperand_inBounds (s : Operation Code) (hp : s.at path = some op)
    (hi : i < op.label.successors.size) :
    (BlockOperandPtr.mk ((index s).placement.operation path) i).InBounds (ofSkeleton s) := by
  apply BlockOperandPtr.inBounds_of_OperationPtr_inBounds
  · exact operation_inBounds s (by simp [hp])
  · simpa [numSuccessors_raw, operation_read! s (path := path) (by simp [hp]), rawOperation, hp] using hi

theorem blockOperand_reads (s : Operation Code) (hp : s.at path = some op)
    (hi : i < op.label.successors.size) :
    let u := BlockOperandPtr.mk ((index s).placement.operation path) i
    let b := (index s).placement.block op.label.successors[i]
    let us := uses (successorRows s (index s)) b
    (u.getValue! (ofSkeleton s), u.getNextUse! (ofSkeleton s), u.getBack! (ofSkeleton s)) =
      (b, us[us.idxOf u + 1]?, (before us (us.idxOf u)).map .blockOperandNextUse |>.getD (.blockFirstUse b)) := by
  dsimp only
  rw [blockOperand_fields_raw, operation_read! s (by simp [hp])]
  simp [rawOperation, hp, hi, (successor_index_links hp hi).1, (successor_index_links hp hi).2]

theorem successor_row_mem_iff (s : Operation Code) :
    (u, b) ∈ successorRows s (index s) ↔ u.InBounds (ofSkeleton s) ∧ u.getValue! (ofSkeleton s) = b := by
  constructor
  · intro hm
    obtain ⟨path, hp, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨⟨ref, i⟩, hi, he⟩ := List.mem_map.mp hm
    obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp ((index_operations s path).mp hp)
    have hir : op.label.successors[i]? = some ref := by
      simpa [hop, List.mem_zipIdx_iff_getElem?] using hi
    obtain ⟨hib, hval⟩ := Array.getElem?_eq_some_iff.mp hir
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨blockOperand_inBounds s hop hib, by simpa [hval] using congrArg Prod.fst (blockOperand_reads s hop hib)⟩
  · rintro ⟨hu, hb⟩
    obtain ⟨path, op, hp, he, hi⟩ := blockOperand_cases s hu
    cases u with
    | mk owner i =>
      dsimp only at he hi hb
      subst owner
      rw [← hb, (Prod.mk.inj (blockOperand_reads s hp hi)).1]
      apply List.mem_flatMap.mpr
      refine ⟨path, (index_operations s path).mpr (by simp [hp]), ?_⟩
      apply List.mem_map.mpr
      exact ⟨(op.label.successors[i], i), by simp [hp, List.mem_zipIdx_iff_getElem?, hi], rfl⟩

end Veir.SkeletonPrototype.Builder
