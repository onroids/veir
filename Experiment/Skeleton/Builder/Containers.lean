module

public import Experiment.Skeleton.Builder.Insertion
import all Veir.IR.Mutators
import all Veir.Rewriter.LinkedList.Basic
import all Veir.Rewriter.InsertPoint
import all Veir.Rewriter.Basic
import all Veir.Rewriter.WfRewriter.Basic

public section

namespace Veir.SkeletonPrototype.RecursiveMaterializer

variable {Code : Type} [HasOpInfo Code]
variable {before ctx ctx' : IRContext Code} {block : BlockPtr} {region : RegionPtr}

theorem wfCreateRegion_total {ctx : WfIRContext Code} (safe : Veir.AllocationSafe ctx.raw) :
    ∃ out region, WfRewriter.createRegion ctx = some (out, region) ∧
      Veir.AllocationSafe out.raw := by
  obtain ⟨raw, region, hc, hs⟩ := safe.allocateRegion
  let out : WfIRContext Code := ⟨raw, IRContext.wellFormed_Rewriter_createRegion ctx.wellFormed hc⟩
  refine ⟨out, region, ?_, hs⟩
  unfold WfRewriter.createRegion
  split <;> simp_all [out] <;> grind

theorem wfCreateRegion_raw {ctx out : WfIRContext Code}
    (hc : WfRewriter.createRegion ctx = some (out, region)) :
    Rewriter.createRegion ctx.raw = some (out.raw, region) := by
  unfold WfRewriter.createRegion at hc
  split at hc <;> grind

theorem wfCreateBlock_raw {ctx out : WfIRContext Code}
    {ip : Option BlockInsertPoint} {hi : ip.maybe BlockInsertPoint.InBounds ctx.raw}
    (hc : WfRewriter.createBlock ctx types ip hi = some (out, block)) :
    Rewriter.createBlock ctx.raw types ip ctx.wellFormed.inBounds hi =
      some (out.raw, block) := by
  unfold WfRewriter.createBlock at hc
  split at hc <;> grind

/-- Detached block creation is total under the same internal allocator invariant. -/
theorem wfCreateDetachedBlock_total {ctx : WfIRContext Code}
    (safe : Veir.AllocationSafe ctx.raw) (types : Array TypeAttr) :
    ∃ out block, WfRewriter.createBlock ctx types none (by simp) = some (out, block) ∧
      Veir.AllocationSafe out.raw := by
  obtain ⟨allocated, block, ha, hs⟩ := safe.allocateBlock
  let raw := Rewriter.initBlockArguments allocated block types 0 (by grind) (by grind)
  have hr : Rewriter.createBlock ctx.raw types none ctx.wellFormed.inBounds (by simp) =
      some (raw, block) := by
    unfold Rewriter.createBlock
    dsimp only
    split
    · grind
    · rename_i c b hc
      obtain ⟨rfl, rfl⟩ := Option.some.inj (hc.symm.trans ha)
      rfl
  let out : WfIRContext Code := ⟨raw, Rewriter.createBlock_WellFormed hr ctx.wellFormed⟩
  refine ⟨out, block, ?_, hs.initBlockArguments⟩
  unfold WfRewriter.createBlock
  split <;> simp_all [out] <;> grind

theorem ArenaExtends.pushArgument (h : ArenaExtends before ctx)
    (fresh : ¬block.InBounds before) (hb : block.InBounds ctx) (ty : TypeAttr) :
    ArenaExtends before (Rewriter.pushBlockArgument ctx block ty hb) := by
  unfold Rewriter.pushBlockArgument BlockPtr.pushArgument BlockPtr.setArguments
  exact h.setBlock fresh _

theorem ArenaExtends.initBlockArguments (h : ArenaExtends before ctx)
    (fresh : ¬block.InBounds before) (hb : block.InBounds ctx)
    (hi : index = block.getNumArguments ctx hb) :
    ArenaExtends before (Rewriter.initBlockArguments ctx block types index hb hi) := by
  fun_induction Rewriter.initBlockArguments
  · exact h
  · grind [ArenaExtends.pushArgument]

theorem ArenaExtends.createDetachedBlock (h : ArenaExtends before ctx)
    {hx : ctx.FieldsInBounds}
    (hc : Rewriter.createBlock ctx types none hx (by simp) = some (ctx', block)) :
    ArenaExtends before ctx' := by
  unfold Rewriter.createBlock at hc
  dsimp only at hc
  split at hc
  · contradiction
  · rename_i allocated ptr ha
    have hf : ¬ptr.InBounds before := by
      intro hp
      have hn : ¬ptr.InBounds ctx := by unfold BlockPtr.allocEmpty at ha; grind [BlockPtr.InBounds]
      exact hn (h.blocks ptr hp).1
    obtain ⟨rfl, rfl⟩ := Option.some.inj hc
    exact (h.allocateBlock ha).initBlockArguments hf (by grind) (by grind)

theorem wfCreateDetachedBlock_spec {ctx out : WfIRContext Code}
    (hc : WfRewriter.createBlock ctx types none (by simp) = some (out, block)) :
    ¬block.InBounds ctx.raw ∧ block.OpChain out.raw #[] ∧
      block.getArgumentTypes! out.raw = types ∧ block.getParent! out.raw = none := by
  have hraw := wfCreateBlock_raw hc
  have chain := BlockPtr.opChain_rewriter_createBlock_new hraw
  unfold Rewriter.createBlock at hraw
  dsimp only at hraw
  split at hraw
  · contradiction
  · have he := congrArg Prod.fst (Option.some.inj hraw)
    have hb := congrArg Prod.snd (Option.some.inj hraw)
    refine ⟨by grind, chain, ?_, ?_⟩
    · apply Array.ext <;> grind
    · grind

theorem wfInsertBlock_raw {ctx out : WfIRContext Code}
    {hb : block.InBounds ctx.raw} {hi : ip.InBounds ctx.raw}
    (run : WfRewriter.insertBlock ctx block ip hb hi = some out) :
    Rewriter.insertBlock ctx.raw block ip hb hi ctx.wellFormed.inBounds = some out.raw := by
  unfold WfRewriter.insertBlock at run
  split at run <;> grind

theorem wfAppendBlock_total {ctx : WfIRContext Code}
    (hb : block.InBounds ctx.raw) (hr : region.InBounds ctx.raw)
    (hd : block.getParent! ctx.raw = none) :
    ∃ out, WfRewriter.insertBlock ctx block (.atEnd region) hb (by grind) = some out := by
  obtain ⟨out, run⟩ := Veir.insertBlock_total ctx.wellFormed.inBounds hb hr hd
  let result : WfIRContext Code := ⟨out, Rewriter.insertBlock_WellFormed ctx.wellFormed run⟩
  refine ⟨result, ?_⟩
  unfold WfRewriter.insertBlock
  split <;> simp_all [result] <;> grind

theorem wfAppendBlock_chain {ctx out : WfIRContext Code}
    {hb : block.InBounds ctx.raw} {hi : (BlockInsertPoint.atEnd region).InBounds ctx.raw}
    (chain : region.BlockChain ctx.raw blocks)
    (run : WfRewriter.insertBlock ctx block (.atEnd region) hb hi = some out) :
    region.BlockChain out.raw (blocks.push block) := by
  have raw := wfInsertBlock_raw run
  unfold Rewriter.insertBlock at raw
  change block.linkBetweenWithParent ctx.raw ((BlockInsertPoint.atEnd region).prev ctx.raw _) none region _ _ _ _ = _ at raw
  have appended := RegionPtr.blockChain_BlockPtr_linkBetweenWithParent_self ctx.wellFormed raw
    (.atEnd region) hi (by simp) (by simp) (by grind) chain
  have old := (RegionPtr.blockList_iff_RegionPtr_BlockChain
    (hctx := ctx.wellFormed) (hregion := chain.inBounds)).mp chain
  simpa only [BlockInsertPoint.idxIn_atEnd_eq, old, Array.insertIdx_size_self] using appended

theorem wfAppendBlock_otherChain {ctx out : WfIRContext Code} {other : RegionPtr}
    {hb : block.InBounds ctx.raw} {hi : (BlockInsertPoint.atEnd region).InBounds ctx.raw}
    (chain : other.BlockChain ctx.raw blocks) (different : region ≠ other)
    (run : WfRewriter.insertBlock ctx block (.atEnd region) hb hi = some out) :
    other.BlockChain out.raw blocks := by
  have raw := wfInsertBlock_raw run
  unfold Rewriter.insertBlock at raw
  change block.linkBetweenWithParent ctx.raw ((BlockInsertPoint.atEnd region).prev ctx.raw _) none region _ _ _ _ = _ at raw
  apply RegionPtr.blockChain_BlockPtr_linkBetweenWithParent_other raw ?_ (by simp) different chain
  simp only [Option.maybe₁_def]
  intro prev hp
  exact RegionPtr.lastBlock!_parent! (reg := region) (ctx := ctx.raw) (by grind)
    ctx.wellFormed (by rw [← BlockInsertPoint.prev!_atEnd, BlockInsertPoint.prev!_eq_prev]; exact hp)

theorem ArenaExtends.blockLinkEnd (h : ArenaExtends before ctx)
    (fresh : ¬block.InBounds before) (prevFresh : ∀ p, prev = some p → ¬p.InBounds before)
    (hb : block.InBounds ctx) (hp : ∀ p, prev = some p → p.InBounds ctx) :
    ArenaExtends before (block.linkBetween ctx prev none hb hp (by simp)) := by
  cases prev with
  | none =>
    simp only [BlockPtr.linkBetween]
    unfold BlockPtr.setPrevBlock BlockPtr.setNextBlock
    exact (h.setBlock fresh _).setBlock fresh _
  | some previous =>
    simp only [BlockPtr.linkBetween]
    unfold BlockPtr.setPrevBlock BlockPtr.setNextBlock
    exact ((h.setBlock fresh _).setBlock fresh _).setBlock (prevFresh previous rfl) _

theorem ArenaExtends.blockSetParentChecked (h : ArenaExtends before ctx)
    (fresh : ¬block.InBounds before) {hb : block.InBounds ctx}
    (hc : block.setParentWithCheck ctx region hb = some ctx') : ArenaExtends before ctx' := by
  unfold BlockPtr.setParentWithCheck at hc
  split at hc
  · contradiction
  · cases hc
    unfold BlockPtr.setParent
    exact h.setBlock fresh _

theorem ArenaExtends.appendBlock (h : ArenaExtends before ctx)
    (freshBlock : ¬block.InBounds before) (freshRegion : ¬region.InBounds before)
    (freshLast : ∀ last, region.getLastBlock! ctx = some last → ¬last.InBounds before)
    {hb : block.InBounds ctx} {hi : (BlockInsertPoint.atEnd region).InBounds ctx}
    {hx : ctx.FieldsInBounds}
    (hc : Rewriter.insertBlock ctx block (.atEnd region) hb hi hx = some ctx') :
    ArenaExtends before ctx' := by
  have hp : ∀ p, (BlockInsertPoint.atEnd region).prev ctx hi = some p → ¬p.InBounds before := by
    simpa [BlockInsertPoint.prev, ← RegionPtr.getLastBlock!_eq_getLastBlock] using freshLast
  have hl := h.blockLinkEnd freshBlock hp hb (show ∀ p,
    (BlockInsertPoint.atEnd region).prev ctx hi = some p → p.InBounds ctx by grind)
  unfold Rewriter.insertBlock at hc
  dsimp only [BlockInsertPoint.region, BlockInsertPoint.next] at hc
  unfold BlockPtr.linkBetweenWithParent at hc
  dsimp only at hc
  split at hc
  · contradiction
  · rename_i linked he
    have hs := hl.blockSetParentChecked freshBlock he
    split at hc
    · cases hc
      unfold RegionPtr.setLastBlock RegionPtr.setFirstBlock
      exact (hs.setRegion freshRegion _).setRegion freshRegion _
    · cases hc
      unfold RegionPtr.setLastBlock
      exact hs.setRegion freshRegion _

end Veir.SkeletonPrototype.RecursiveMaterializer
