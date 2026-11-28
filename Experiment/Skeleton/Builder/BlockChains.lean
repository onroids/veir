import Experiment.Skeleton.Builder.BlockOccurrences
import Experiment.Skeleton.Builder.Threading

namespace Veir.SkeletonPrototype.Builder
variable {Code : Type} [IsOpCode Code]

theorem block_firstUse_eq (s : Operation Code) {b : BlockPtr} (hb : b.InBounds (ofSkeleton s)) :
    b.getFirstUse! (ofSkeleton s) = (uses (successorRows s (index s)) b)[0]? := by
  obtain ⟨path, block, hp, rfl⟩ := block_cases s hb
  simp [block_firstUse_raw, block_read! s (path := path) (by simp [hp]), rawBlock, index_first]

theorem block_use_links (s : Operation Code) (hu : u ∈ uses (successorRows s (index s)) b) :
    let us := uses (successorRows s (index s)) b
    u.getNextUse! (ofSkeleton s) = us[us.idxOf u + 1]? ∧
    u.getBack! (ofSkeleton s) = ((before us (us.idxOf u)).map .blockOperandNextUse).getD (.blockFirstUse b) := by
  obtain ⟨hub, hb⟩ := (successor_row_mem_iff s).mp ((mem_uses _).mp hu)
  obtain ⟨path, op, hp, he, hi⟩ := blockOperand_cases s hub
  cases u with
  | mk owner i =>
    dsimp only at he hi hb
    subst owner
    have hr := blockOperand_reads s hp hi
    have hvalue := (Prod.mk.inj hr).1.symm.trans hb
    simpa only [hvalue, Prod.mk.injEq] using (Prod.mk.inj hr).2

theorem block_defUse (s : Operation Code) {b : BlockPtr} (hb : b.InBounds (ofSkeleton s)) :
    b.DefUse (ofSkeleton s) (uses (successorRows s (index s)) b).toArray := by
  let us := uses (successorRows s (index s)) b
  have hmem : ∀ u, u ∈ us ↔ u.InBounds (ofSkeleton s) ∧ u.getValue! (ofSkeleton s) = b :=
    fun u => (mem_uses _).trans (successor_row_mem_iff s)
  have hthread := thread_positions us (uses_nodup _ (successor_keys_nodup s))
    (fun u => u.getNextUse! (ofSkeleton s)) (fun u => u.getBack! (ofSkeleton s))
    BlockOperandPtrPtr.blockOperandNextUse (.blockFirstUse b) (fun _ hu => block_use_links s hu)
  refine ⟨hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu; exact ((hmem u).mp (by simpa using hu)).1
  · simpa using (block_firstUse_eq s hb).symm
  · intro i hi; simpa using hthread.2.1 i hi
  · intro u hu; exact ((hmem u).mp (by simpa using hu)).2
  · intro u hu; exact hthread.1 u (by simpa [block_firstUse_eq s hb] using hu)
  · intro i hp hi; simpa using hthread.2.2 i hi hp
  · intro u hu he; simpa using (hmem u).mpr ⟨hu, he⟩
  · simp
  · simp

end Veir.SkeletonPrototype.Builder
