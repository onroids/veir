import Veir.Parser.LLVMLowering

/-! Allocation contracts shared by the soundness and completeness proofs.

Creating a block has two effects: it appends a fresh empty block with the requested
signature, and preserves the existing IR through a `LoweringFrame`. The batch
contract composes these effects once, including the correspondence between source
blocks and their allocated signatures.
-/

namespace Veir.LLVMLowering.Creation

open LLVMParserProp NameResolutionSketch

variable {ctx ctx' : WfIRContext OpCode}

/-- Appending one fresh, empty block to a region. -/
structure BlockCreated (ctx ctx' : WfIRContext OpCode) (r : RegionPtr)
    (ts : Array TypeAttr) (b : BlockPtr) : Prop where
  frame : LoweringFrame ctx ctx' [] [] [r]
  fresh : ¬b.InBounds ctx.raw
  empty : b.OpChain ctx'.raw #[]
  arguments : b.getArgumentTypes! ctx'.raw = ts
  append : ∀ {bs}, r.BlockChain ctx.raw bs → r.BlockChain ctx'.raw (bs.push b)

/-- A detached function body starts with a single fresh entry block. -/
structure BodyCreated (ctx ctx' : WfIRContext OpCode) (ts : Array TypeAttr)
    (r : RegionPtr) (entry : BlockPtr) : Prop where
  frame : LoweringFrame ctx ctx' [] [] []
  chain : r.BlockChain ctx'.raw #[entry]
  empty : entry.OpChain ctx'.raw #[]
  arguments : entry.getArgumentTypes! ctx'.raw = ts
  detached : r.getParent! ctx'.raw = none
  freshRegion : ¬r.InBounds ctx.raw
  freshEntry : ¬entry.InBounds ctx.raw

theorem createRegion_raw (h : WfRewriter.createRegion ctx = some (ctx', region)) :
    Rewriter.createRegion ctx.raw = some (ctx'.raw, region) := by
  unfold WfRewriter.createRegion at h; split at h <;> grind (gen := 20) [OperationPtr.getProperties!]

theorem createRegion_frame (h : WfRewriter.createRegion ctx = some (ctx', region)) :
    LoweringFrame ctx ctx' [] [] [] := by
  have hr := createRegion_raw h
  have hn := WfRewriter.createRegion_new_not_inBounds h
  refine ⟨fun p hp => (WfRewriter.createRegion_genericPtr_mono (ptr := p) h).mpr (.inl hp),
    fun v hv => ?_, fun b hb => ?_, fun _ hm => ?_, fun o ho _ => ?_,
    fun _ hc => BlockPtr.opChain_rewriter_createRegion hc hr, fun _ hc => ?_,
    fun r hold _ => by
      rw [RegionPtr.getParent!_createRegion hr]
      have hne : r ≠ region := fun he => hn (he ▸ hold)
      simp [hne]⟩
  · cases v <;> grind (gen := 20) [OperationPtr.getProperties!]
  · apply Array.ext <;> grind (gen := 20) [OperationPtr.getProperties!]
  · constructor <;> grind (gen := 20) [MatchesOp, OperationPtr.getProperties!]
  · grind
  · apply RegionPtr.blockChain_unchanged hc <;> grind (gen := 20) [OperationPtr.getProperties!]

theorem wfCreateBlock_spec
    (h : WfRewriter.createBlock ctx ts (some (.atEnd r)) hi = some (ctx', b)) :
    BlockCreated ctx ctx' r ts b := by
  have hr := createBlock_raw h
  refine {
    frame := {
      bounds := Rewriter.createBlock_inBounds_mono (heq := hr)
      valueTypes := fun v hv => ?_
      arguments := fun b hb => ?_
      fields := fun _ hm => hm.createBlock h
      parents := fun o ho _ => ?_
      opChains := fun _ hc => BlockPtr.opChain_rewriter_createBlock hc hr
      blockChains := fun {other bs} hn hc => ?_
      regionParents := fun other hold _ => ?_ }
    fresh := ?_
    empty := BlockPtr.opChain_rewriter_createBlock_new hr
    arguments := ?_
    append := fun {bs} hc => ?_ }
  all_goals unfold Rewriter.createBlock at hr
  all_goals simp only [Option.bind_eq_bind, Option.bind] at hr
  all_goals split at hr <;> try contradiction
  all_goals split at hr <;> try contradiction
  all_goals obtain ⟨rfl, rfl⟩ := (by simpa only [Option.some.injEq, Prod.mk.injEq] using hr : _ ∧ _)
  · cases v <;> grind (gen := 20) [OperationPtr.getProperties!]
  · apply Array.ext <;> grind (gen := 20)
  · grind
  · rename_i middle fresh halloc _ _ hinsert
    let before := Rewriter.initBlockArguments middle fresh ts
    have hbefore : other.BlockChain before bs := by
      dsimp [before]; apply RegionPtr.blockChain_unchanged hc <;> grind
    unfold Rewriter.insertBlock at hinsert
    change fresh.linkBetweenWithParent _ ((BlockInsertPoint.atEnd r).prev _ _) none r _ _ _ _ = _ at hinsert
    apply RegionPtr.blockChain_BlockPtr_linkBetweenWithParent_other hinsert _
      (by simp) (by simpa [Ne, eq_comm] using hn) hbefore
    simp only [Option.maybe₁_def]
    intro prev hprev
    have hwf : before.WellFormed :=
      IRContext.wellFormed_Rewriter_initBlockArguments (BlockPtr.allocEmpty_wellFormed ctx.wellFormed halloc)
    exact RegionPtr.lastBlock!_parent! (reg := r) (ctx := before) (by dsimp [before]; grind) hwf
      (by rw [← BlockInsertPoint.prev!_atEnd, BlockInsertPoint.prev!_eq_prev]; exact hprev)
  · simp_getset; grind
  · grind
  · apply Array.ext <;> grind (gen := 20)
  · rename_i middle fresh halloc _ _ hinsert
    let before := Rewriter.initBlockArguments middle fresh ts
    have hbefore : r.BlockChain before bs := by
      dsimp [before]; apply RegionPtr.blockChain_unchanged hc <;> grind
    have hwf : before.WellFormed :=
      IRContext.wellFormed_Rewriter_initBlockArguments (BlockPtr.allocEmpty_wellFormed ctx.wellFormed halloc)
    unfold Rewriter.insertBlock at hinsert
    change fresh.linkBetweenWithParent before ((BlockInsertPoint.atEnd r).prev before _) none r _ _ _ _ = _ at hinsert
    have hchain := RegionPtr.blockChain_BlockPtr_linkBetweenWithParent_self hwf hinsert
      (.atEnd r) (by grind [RegionPtr.BlockChain.inBounds]) (by simp) (by simp) (by grind) hbefore
    have hlist := (RegionPtr.blockList_iff_RegionPtr_BlockChain (hctx := hwf) (hregion := hbefore.inBounds)).mp hbefore
    simpa only [BlockInsertPoint.idxIn_atEnd_eq, hlist, Array.insertIdx_size_self] using hchain

section

attribute [local simp] StateT.run StateT.bind StateT.get StateT.set StateT.pure StateT.lift
  bind pure get getThe MonadState.get MonadStateOf.get set MonadStateOf.set
  Except.pure Except.bind throw throwThe MonadExceptOf.throw

theorem createBlock_spec (h : (createBlock r ts).run ctx = .ok (b, ctx')) :
    BlockCreated ctx ctx' r ts b := by
  simp [createBlock] at h
  split at h <;> try simp at h
  rename_i hi
  rcases hb : WfRewriter.createBlock ctx ts (some (.atEnd r)) (by simpa using hi) with _ | ⟨c, block⟩ <;> simp [hb] at h
  obtain ⟨rfl, rfl⟩ := h
  exact wfCreateBlock_spec hb

theorem createBody_spec (h : (createBody ts).run ctx = .ok ((r, entry), ctx')) :
    BodyCreated ctx ctx' ts r entry := by
  simp [createBody] at h
  rcases hr : WfRewriter.createRegion ctx with _ | ⟨c, region⟩ <;> simp [hr] at h
  split at h <;> try simp at h
  rename_i hi
  rcases hb : WfRewriter.createBlock c ts (some (.atEnd region)) (by simpa using hi) with _ | ⟨d, b⟩ <;> simp [hb] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  have hraw := createRegion_raw hr
  have hblock := wfCreateBlock_spec hb
  have ⟨_, hchain, _, _, _⟩ := LLVMLowering.createBlock_spec hb (by grind) (by grind)
  have hn := WfRewriter.createRegion_new_not_inBounds hr
  have hf := createRegion_frame hr
  exact ⟨(hf.trans hblock.frame).mono (by simp) (by simp) (by simpa using hn),
    hchain, hblock.empty, hblock.arguments,
    (hblock.frame.regionParents region (by grind) (by simp)).trans (by grind),
    hn, fun hi => hblock.fresh (hf.bounds (.block _) hi)⟩

end

/-- A batch preserves source order and records each fresh block's signature. -/
structure BlocksCreated (ctx ctx' : WfIRContext OpCode) (r : RegionPtr)
    (types : α → Array TypeAttr) (xs : List α) (blocks : List BlockPtr) : Prop where
  frame : LoweringFrame ctx ctx' [] [] [r]
  entries : ResolvesList (fun x b => b.OpChain ctx'.raw #[] ∧
    ¬b.InBounds ctx.raw ∧ b.getArgumentTypes! ctx'.raw = types x) xs blocks
  append : ∀ {bs}, r.BlockChain ctx.raw bs → r.BlockChain ctx'.raw (bs ++ blocks.toArray)

/-- The signature correspondence used to prepare the subsequent lowering passes. -/
theorem BlocksCreated.signatures (h : BlocksCreated ctx ctx' r types xs blocks) :
    ResolvesList (fun x b => b.InBounds ctx'.raw ∧ b.getArgumentTypes! ctx'.raw = types x) xs blocks :=
  h.entries.imp fun _ _ _ hb => ⟨hb.1.blockInBounds, hb.2.2⟩

theorem createBlocks_spec {xs : List α}
    (h : (xs.mapM (createBlock r ∘ types)).run ctx = .ok (blocks, ctx')) :
    BlocksCreated ctx ctx' r types xs blocks := by
  induction xs generalizing blocks ctx with
  | nil =>
    cases h
    exact ⟨LoweringFrame.refl.mono (by simp) (by simp) (by simp), .nil, fun hc => by simpa using hc⟩
  | cons x xs ih =>
    simp only [List.mapM_cons, lowerM_bind_ok, lowerM_pure_ok, Prod.mk.injEq] at h
    obtain ⟨b, c, hb, tail, d, ht, rfl, rfl⟩ := h
    have head := createBlock_spec hb
    have rest := ih ht
    refine ⟨(head.frame.trans rest.frame).mono (by simp) (by simp) (by simp),
      .cons ⟨rest.frame.opChains (by simp) head.empty, head.fresh,
        (rest.frame.arguments b head.empty.blockInBounds).trans head.arguments⟩
        (rest.entries.imp fun _ p _ hp => ⟨hp.1, fun hi => hp.2.1 (head.frame.bounds (.block p) hi), hp.2.2⟩),
      fun {bs} hc => ?_⟩
    have hchain := rest.append (head.append hc)
    have he : bs.push b ++ tail.toArray = bs ++ (b :: tail).toArray := by
      apply Array.toList_inj.mp
      simp only [Array.toList_append, Array.toList_push, List.append_assoc, List.singleton_append]
    exact he ▸ hchain

end Veir.LLVMLowering.Creation
