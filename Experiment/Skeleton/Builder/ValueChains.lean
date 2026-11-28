import Experiment.Skeleton.Builder.Occurrences
import Experiment.Skeleton.Builder.Threading

namespace Veir.SkeletonPrototype.Builder
variable {Code : Type} [IsOpCode Code]

theorem firstUse_eq (s : Operation Code) {v : ValuePtr} (hv : v.InBounds (ofSkeleton s)) :
    v.getFirstUse! (ofSkeleton s) = (uses (operandRows s (index s)) v)[0]? := by
  cases v with
  | opResult u =>
    rcases u with ⟨owner, i⟩
    obtain ⟨hop, hi⟩ := OpResultPtr.inBounds_def.mp ((ValuePtr.inBounds_opResult _ _).mp hv)
    obtain ⟨path, op, hp, he⟩ := operation_cases s hop
    rw [← OperationPtr.getNumResults!_eq_getNumResults hop] at hi
    dsimp only at he hi
    subst owner
    have hb : i < op.label.results.size := by
      simpa [numResults_raw, operation_read! s (path := path) (by simp [hp]), rawOperation, hp] using hi
    simp [ValuePtr.getFirstUse!, result_firstUse_raw,
      operation_read! s (path := path) (by simp [hp]), rawOperation, hp, hb, index_first]
  | blockArgument u =>
    rcases u with ⟨owner, i⟩
    obtain ⟨hop, hi⟩ := BlockArgumentPtr.inBounds_def.mp ((ValuePtr.inBounds_blockArg _ _).mp hv)
    obtain ⟨path, b, hp, he⟩ := block_cases s hop
    rw [← BlockPtr.getNumArguments!_eq_getNumArguments hop] at hi
    dsimp only at he hi
    subst owner
    have hb : i < b.arguments.size := by
      simpa [numArguments_raw, block_read! s (path := path) (by simp [hp]), rawBlock, hp] using hi
    simp [ValuePtr.getFirstUse!, argument_firstUse_raw,
      block_read! s (path := path) (by simp [hp]), rawBlock, hp, hb, index_first]

theorem use_links (s : Operation Code) (hu : u ∈ uses (operandRows s (index s)) v) :
    let us := uses (operandRows s (index s)) v
    u.getNextUse! (ofSkeleton s) = us[us.idxOf u + 1]? ∧
    u.getBack! (ofSkeleton s) = ((before us (us.idxOf u)).map .operandNextUse).getD (.valueFirstUse v) := by
  obtain ⟨hub, hv⟩ := (row_mem_iff s).mp ((mem_uses _).mp hu)
  obtain ⟨path, op, hp, he, hi⟩ := operand_cases s hub
  cases u with
  | mk owner i =>
    dsimp only at he hi hv
    subst owner
    have hr := operand_reads s hp hi
    have hvalue := (Prod.mk.inj hr).1.symm.trans hv
    simpa only [hvalue, Prod.mk.injEq] using (Prod.mk.inj hr).2

/-- Full actual DefUse, including exhaustive arena quantification and empty
missing-use clauses. Reference-target validity is not needed for this invariant. -/
theorem value_defUse (s : Operation Code) {v : ValuePtr} (hv : v.InBounds (ofSkeleton s)) :
    v.DefUse (ofSkeleton s) (uses (operandRows s (index s)) v).toArray := by
  let us := uses (operandRows s (index s)) v
  have hmem : ∀ u, u ∈ us ↔ u.InBounds (ofSkeleton s) ∧ u.getValue! (ofSkeleton s) = v :=
    fun u => (mem_uses _).trans (row_mem_iff s)
  have hthread := thread_positions us (uses_nodup _ (operand_keys_nodup s))
    (fun u => u.getNextUse! (ofSkeleton s)) (fun u => u.getBack! (ofSkeleton s))
    OpOperandPtrPtr.operandNextUse (.valueFirstUse v) (fun _ hu => use_links s hu)
  refine ⟨hv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu; exact ((hmem u).mp (by simpa using hu)).1
  · simpa using (firstUse_eq s hv).symm
  · intro u hu; exact hthread.1 u (by simpa [firstUse_eq s hv] using hu)
  · intro u hu he; simpa using (hmem u).mpr ⟨hu, he⟩
  · intro u hu; exact ((hmem u).mp (by simpa using hu)).2
  · intro i hi; simpa using hthread.2.1 i hi
  · intro i hp hi; simpa using hthread.2.2 i hi hp
  · simp
  · simp

end Veir.SkeletonPrototype.Builder
