import Experiment.Skeleton.Builder.Observations

namespace Veir.SkeletonPrototype.Builder
variable {Code : Type} [IsOpCode Code] {s : Operation Code}

theorem operand_owner {u : OpOperandPtr} (h : u.InBounds (ofSkeleton s)) : u.getOwner! (ofSkeleton s) = u.op := by
  obtain ⟨path, op, hp, he, hi⟩ := operand_cases s h
  rw [operand_owner_raw, he, operation_read! s (by simp [hp])]
  simp [rawOperation, hp, hi]

theorem successor_owner {u : BlockOperandPtr} (h : u.InBounds (ofSkeleton s)) : u.getOwner! (ofSkeleton s) = u.op := by
  obtain ⟨path, op, hp, he, hi⟩ := blockOperand_cases s h
  rw [successor_owner_raw, he, operation_read! s (by simp [hp])]
  simp [rawOperation, hp, hi]

theorem value_first_bound {v : ValuePtr} (h : v.InBounds (ofSkeleton s)) :
    (v.getFirstUse! (ofSkeleton s)).maybe OpOperandPtr.InBounds (ofSkeleton s) := by
  rw [Option.maybe_def]; intro u hu
  exact (value_defUse s h).arrayInBounds (Array.mem_of_getElem? ((value_defUse s h).firstElem.trans hu))

theorem block_first_bound {b : BlockPtr} (h : b.InBounds (ofSkeleton s)) :
    (b.getFirstUse! (ofSkeleton s)).maybe BlockOperandPtr.InBounds (ofSkeleton s) := by
  rw [Option.maybe_def]; intro u hu
  exact (block_defUse s h).arrayInBounds (Array.mem_of_getElem? ((block_defUse s h).firstElem.trans hu))

theorem operand_fields (hs : ReferencesInBounds s) {u : OpOperandPtr} (hu : u.InBounds (ofSkeleton s)) :
    u.FieldsInBounds (ofSkeleton s) := by
  obtain ⟨path, op, hp, he, hi⟩ := operand_cases s hu
  have hv : (u.getValue! (ofSkeleton s)).InBounds (ofSkeleton s) := by
    cases u with
    | mk owner i =>
      dsimp only at he hi; subst owner
      rw [(Prod.mk.inj (operand_reads s hp hi)).1]
      exact value_inBounds s ((hs path op hp).1 _ (Array.getElem_mem hi))
  have d := value_defUse s hv
  obtain ⟨i, hi, hui⟩ := Array.getElem_of_mem ((d.allUsesInChain u hu rfl).mpr (by simp))
  refine ⟨?_, ?_, ?_, hv⟩
  · rw [← hui, d.nextElems hi, Option.maybe_def]
    exact fun _ h => d.arrayInBounds (Array.mem_of_getElem? h)
  · rw [← hui, d.back_array_eq]
    split
    · exact (OpOperandPtrPtr.inBounds_valueFirstUse _ _).mpr hv
    · exact (OpOperandPtrPtr.inBounds_operandNextUse _ _).mpr (d.arrayInBounds (Array.getElem_mem _))
  · rw [operand_owner hu]; exact (OpOperandPtr.inBounds_def.mp hu).1

theorem successor_fields (hs : ReferencesInBounds s) {u : BlockOperandPtr} (hu : u.InBounds (ofSkeleton s)) :
    u.FieldsInBounds (ofSkeleton s) := by
  obtain ⟨path, op, hp, he, hi⟩ := blockOperand_cases s hu
  have hv : (u.getValue! (ofSkeleton s)).InBounds (ofSkeleton s) := by
    cases u with
    | mk owner i =>
      dsimp only at he hi; subst owner
      rw [(Prod.mk.inj (blockOperand_reads s hp hi)).1]
      exact block_inBounds s ((hs path op hp).2 _ (Array.getElem_mem hi))
  have d := block_defUse s hv
  obtain ⟨i, hi, hui⟩ := Array.getElem_of_mem ((d.allUsesInChain u hu rfl).mpr (by simp))
  refine ⟨?_, ?_, ?_, hv⟩
  · rw [← hui, d.nextElems hi, Option.maybe_def]
    exact fun _ h => d.arrayInBounds (Array.mem_of_getElem? h)
  · rw [← hui, d.back_array_eq]
    split
    · exact (BlockOperandPtrPtr.inBounds_valueFirstUse _ _).mpr hv
    · exact (BlockOperandPtrPtr.inBounds_operandNextUse _ _).mpr (d.arrayInBounds (Array.getElem_mem _))
  · rw [successor_owner hu]; exact (BlockOperandPtr.inBounds_def.mp hu).1

end Veir.SkeletonPrototype.Builder
