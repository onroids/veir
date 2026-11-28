module

public import Experiment.Skeleton.Builder.ArenaProof
import all Veir.IR.Mutators
import all Veir.Rewriter.LinkedList.Basic
import all Veir.Rewriter.InsertPoint
import all Veir.Rewriter.Basic
import all Veir.Rewriter.WfRewriter.Basic

public section

namespace Veir.SkeletonPrototype.RecursiveMaterializer

variable {Code : Type} [HasOpInfo Code]
variable {before ctx ctx' : IRContext Code} {op : OperationPtr} {block : BlockPtr}

theorem wfInsert_raw {ctx out : WfIRContext Code}
    {ho : op.InBounds ctx.raw} {hi : ip.InBounds ctx.raw}
    (h : WfRewriter.insertOp ctx op ip ho hi = some out) :
    Rewriter.insertOp ctx.raw op ip ho hi ctx.wellFormed.inBounds = some out.raw := by
  unfold WfRewriter.insertOp at h
  split at h <;> grind

theorem wfAppend_total {ctx : WfIRContext Code}
    (ho : op.InBounds ctx.raw) (hb : block.InBounds ctx.raw)
    (hd : op.getParent! ctx.raw = none) :
    ∃ out, WfRewriter.insertOp ctx op (.atEnd block) ho (by grind) = some out := by
  obtain ⟨out, hc⟩ := Veir.insertOp_total ctx.wellFormed.inBounds ho hb hd
  let result : WfIRContext Code := ⟨out, Rewriter.insertOp_WellFormed ctx.wellFormed hc⟩
  refine ⟨result, ?_⟩
  unfold WfRewriter.insertOp
  split <;> simp_all [result] <;> grind

theorem ArenaExtends.linkEnd (h : ArenaExtends before ctx)
    (fresh : ¬op.InBounds before) (prevFresh : ∀ p, prev = some p → ¬p.InBounds before)
    (ho : op.InBounds ctx) (hp : ∀ p, prev = some p → p.InBounds ctx) :
    ArenaExtends before (op.linkBetween ctx prev none ho hp (by simp)) := by
  cases prev with
  | none =>
    simp only [OperationPtr.linkBetween]
    unfold OperationPtr.setPrevOp OperationPtr.setNextOp
    exact (h.setOperation fresh _).setOperation fresh _
  | some previous =>
    simp only [OperationPtr.linkBetween]
    unfold OperationPtr.setPrevOp OperationPtr.setNextOp
    exact ((h.setOperation fresh _).setOperation fresh _).setOperation (prevFresh previous rfl) _

theorem ArenaExtends.setParentChecked (h : ArenaExtends before ctx)
    (fresh : ¬op.InBounds before) {ho : op.InBounds ctx}
    (hc : op.setParentWithCheck ctx block ho = some ctx') : ArenaExtends before ctx' := by
  unfold OperationPtr.setParentWithCheck at hc
  split at hc
  · contradiction
  · cases hc
    unfold OperationPtr.setParent
    exact h.setOperation fresh _

/-- An append preserves the outer entry arena when the target block, inserted
root, and previous sibling are all new relative to that outer entry. -/
theorem ArenaExtends.append (h : ArenaExtends before ctx)
    (freshOp : ¬op.InBounds before) (freshBlock : ¬block.InBounds before)
    (freshLast : ∀ last, block.getLastOp! ctx = some last → ¬last.InBounds before)
    {ho : op.InBounds ctx} {hi : (InsertPoint.atEnd block).InBounds ctx}
    {hx : ctx.FieldsInBounds}
    (hc : Rewriter.insertOp ctx op (.atEnd block) ho hi hx = some ctx') :
    ArenaExtends before ctx' := by
  have hp : ∀ p, (InsertPoint.atEnd block).prev ctx hi = some p → ¬p.InBounds before := by
    simpa [InsertPoint.prev, ← BlockPtr.getLastOp!_eq_getLastOp] using freshLast
  have hl := h.linkEnd freshOp hp ho (show ∀ p,
    (InsertPoint.atEnd block).prev ctx hi = some p → p.InBounds ctx by grind)
  unfold Rewriter.insertOp at hc
  dsimp only [InsertPoint.block, InsertPoint.next] at hc
  unfold OperationPtr.linkBetweenWithParent at hc
  dsimp only at hc
  split at hc
  · contradiction
  · rename_i linked he
    have hs := hl.setParentChecked freshOp he
    split at hc
    · cases hc
      unfold BlockPtr.setLastOp BlockPtr.setFirstOp
      exact (hs.setBlock freshBlock _).setBlock freshBlock _
    · cases hc
      unfold BlockPtr.setLastOp
      exact hs.setBlock freshBlock _

theorem wfAppend_chain {ctx out : WfIRContext Code}
    {ho : op.InBounds ctx.raw} {hi : (InsertPoint.atEnd block).InBounds ctx.raw}
    (chain : block.OpChain ctx.raw ops)
    (run : WfRewriter.insertOp ctx op (.atEnd block) ho hi = some out) :
    block.OpChain out.raw (ops.push op) := by
  have raw := wfInsert_raw run
  have hb : block.InBounds out.raw := by grind
  have he := BlockPtr.operationList_rewriter_insertOp (ctx'Wf := out.wellFormed) (blockIn := hb)
    raw ctx.wellFormed
  have old := (BlockPtr.operationList_iff_BlockPtr_OpChain
    (hctx := ctx.wellFormed) (hblock := chain.blockInBounds)).mp chain
  apply (BlockPtr.operationList_iff_BlockPtr_OpChain (hctx := out.wellFormed) (hblock := hb)).mpr
  simpa [InsertPoint.block!_atEnd_eq, InsertPoint.idxIn_atEnd_eq, old] using he

end Veir.SkeletonPrototype.RecursiveMaterializer
