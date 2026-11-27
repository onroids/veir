import Veir.Parser.LoweringComplete

/-! Successful lowering satisfies the lowering specification. -/

namespace Veir.LLVMLowering

open LLVMParserProp NameResolutionSketch

namespace Sound
variable {ctx ctx' : WfIRContext OpCode} {f : ResolvedFunction}


theorem createRegion_raw (h : WfRewriter.createRegion ctx = some (ctx', region)) :
    Rewriter.createRegion ctx.raw = some (ctx'.raw, region) := by
  unfold WfRewriter.createRegion at h; split at h <;> grind (gen := 20) [OperationPtr.getProperties!]

theorem createRegion_frame (h : WfRewriter.createRegion ctx = some (ctx', region)) :
    LoweringFrame ctx ctx' [] [] [] := by
  have hr := createRegion_raw h
  have hn := WfRewriter.createRegion_new_not_inBounds h
  refine ⟨fun p hp => (WfRewriter.createRegion_genericPtr_mono (ptr := p) h).mpr (.inl hp),
    fun v hv => ?_, fun b hb => ?_, fun _ hm => ?_, fun o ho _ => ?_,
    fun _ hc => BlockPtr.opChain_rewriter_createRegion hc hr, fun _ hc => ?_⟩
  · cases v <;> grind (gen := 20) [OperationPtr.getProperties!]
  · apply Array.ext <;> grind (gen := 20) [OperationPtr.getProperties!]
  · simp only [MatchesOp, Prod.mk.injEq] at hm ⊢; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind (gen := 20) [OperationPtr.getProperties!]
  · grind
  · apply RegionPtr.blockChain_unchanged hc <;> grind (gen := 20) [OperationPtr.getProperties!]

theorem createBlock_frame
    (h : WfRewriter.createBlock ctx ts (some (.atEnd r)) hi = some (ctx', b)) :
    LoweringFrame ctx ctx' [] [] [r] := by
  have hr := createBlock_raw h
  have hg := Complete.wfCreateBlock_spec h
  refine ⟨hg.1.bounds, fun v hv => ?_, hg.1.arguments, fun _ hm => hm.createBlock h,
    fun o ho _ => ?_, fun _ hc => BlockPtr.opChain_rewriter_createBlock hc hr, fun {other bs} hn hc => ?_⟩
  all_goals unfold Rewriter.createBlock at hr
  all_goals simp only [Option.bind_eq_bind, Option.bind] at hr
  all_goals split at hr <;> try contradiction
  all_goals split at hr <;> try contradiction
  all_goals obtain ⟨rfl, rfl⟩ := (by simpa only [Option.some.injEq, Prod.mk.injEq] using hr : _ ∧ _)
  · cases v <;> grind (gen := 20) [OperationPtr.getProperties!]
  · grind
  · rename_i middle fresh halloc _ _ hinsert
    let before := Rewriter.initBlockArguments middle fresh ts
    have hbefore : other.BlockChain before bs := by
      dsimp [before]; apply RegionPtr.blockChain_unchanged hc <;> grind
    unfold Rewriter.insertBlock at hinsert
    change fresh.linkBetweenWithParent _ ((BlockInsertPoint.atEnd r).prev _ _) none r _ _ _ _ = _ at hinsert
    apply RegionPtr.blockChain_BlockPtr_linkBetweenWithParent_other hinsert _ (by simp) (by simpa [Ne, eq_comm] using hn) hbefore
    simp only [Option.maybe₁_def]
    intro prev hprev
    have hwf : before.WellFormed :=
      IRContext.wellFormed_Rewriter_initBlockArguments (BlockPtr.allocEmpty_wellFormed ctx.wellFormed halloc)
    exact RegionPtr.lastBlock!_parent! (reg := r) (ctx := before) (by dsimp [before]; grind) hwf
      (by rw [← BlockInsertPoint.prev!_atEnd, BlockInsertPoint.prev!_eq_prev]; exact hprev)

theorem blockChain_createBlock_atEnd
    (hc : r.BlockChain ctx.raw bs)
    (h : WfRewriter.createBlock ctx ts (some (.atEnd r)) hi = some (ctx', b)) :
    r.BlockChain ctx'.raw (bs.push b) := by
  have hr := createBlock_raw h
  unfold Rewriter.createBlock at hr
  simp only [Option.bind_eq_bind, Option.bind] at hr
  split at hr <;> try contradiction
  rename_i middle fresh halloc
  split at hr <;> try contradiction
  rename_i _ _ _ hinsert
  obtain ⟨rfl, rfl⟩ := (by simpa only [Option.some.injEq, Prod.mk.injEq] using hr : _ ∧ _)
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

section Creation

attribute [local simp] StateT.run StateT.bind StateT.get StateT.set StateT.pure StateT.lift
  bind pure get getThe MonadState.get MonadStateOf.get set MonadStateOf.set
  Except.pure Except.bind throw throwThe MonadExceptOf.throw

theorem wfCreateBlock_fresh
    (h : WfRewriter.createBlock ctx ts (some (.atEnd r)) hi = some (ctx', b)) :
    ¬b.InBounds ctx.raw := by
  have hr := createBlock_raw h
  unfold Rewriter.createBlock at hr
  simp only [Option.bind_eq_bind, Option.bind] at hr
  split at hr <;> try contradiction
  split at hr <;> try contradiction
  grind

theorem createBody_spec (h : (createBody ts).run ctx = .ok ((r, entry), ctx')) :
    LoweringFrame ctx ctx' [] [] [] ∧ r.BlockChain ctx'.raw #[entry] ∧ entry.OpChain ctx'.raw #[] ∧
      ¬r.InBounds ctx.raw ∧ ¬entry.InBounds ctx.raw := by
  simp [createBody] at h
  rcases hr : WfRewriter.createRegion ctx with _ | ⟨c, region⟩ <;> simp [hr] at h
  split at h <;> try simp at h
  rename_i hi
  rcases hb : WfRewriter.createBlock c ts (some (.atEnd region)) (by simpa using hi) with _ | ⟨d, b⟩ <;> simp [hb] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  have hraw := createRegion_raw hr
  have ⟨_, hchain, hentry, _, _⟩ := createBlock_spec hb (by grind) (by grind)
  have hn := WfRewriter.createRegion_new_not_inBounds hr
  have hf := createRegion_frame hr
  exact ⟨(hf.trans (createBlock_frame hb)).mono (by simp) (by simp) (by simpa using hn),
    hchain, hentry, hn, fun hi => wfCreateBlock_fresh hb (hf.bounds (.block _) hi)⟩

theorem createBlock_step (h : (createBlock r ts).run ctx = .ok (b, ctx'))
    (hc : r.BlockChain ctx.raw bs) :
    LoweringFrame ctx ctx' [] [] [r] ∧ r.BlockChain ctx'.raw (bs.push b) ∧ b.OpChain ctx'.raw #[] ∧ ¬b.InBounds ctx.raw := by
  simp [createBlock] at h
  split at h <;> try simp at h
  rename_i hi
  rcases hb : WfRewriter.createBlock ctx ts (some (.atEnd r)) (by simpa using hi) with _ | ⟨c, block⟩ <;> simp [hb] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨createBlock_frame hb, blockChain_createBlock_atEnd hc hb, BlockPtr.opChain_rewriter_createBlock_new (createBlock_raw hb), wfCreateBlock_fresh hb⟩

end Creation

theorem createBlocks_spec {xs : List α} (h : (xs.mapM (createBlock r ∘ types)).run ctx = .ok (blocks, ctx'))
    (hc : r.BlockChain ctx.raw bs) :
    LoweringFrame ctx ctx' [] [] [r] ∧ r.BlockChain ctx'.raw (bs ++ blocks.toArray) ∧
      ∀ block ∈ blocks, block.OpChain ctx'.raw #[] ∧ ¬block.InBounds ctx.raw := by
  induction xs generalizing blocks ctx bs with
  | nil => cases h; exact ⟨LoweringFrame.refl.mono (by simp) (by simp) (by simp), by simpa using hc, by simp⟩
  | cons x xs ih =>
    simp only [List.mapM_cons, lowerM_bind_ok, lowerM_pure_ok, Prod.mk.injEq] at h
    obtain ⟨b, c, hb, tail, d, ht, rfl, rfl⟩ := h
    obtain ⟨hf, hc, ho, hnew⟩ := createBlock_step hb hc
    obtain ⟨hg, hchain, hops⟩ := ih ht hc
    refine ⟨(hf.trans hg).mono (by simp) (by simp) (by simp), ?_,
      List.forall_mem_cons.mpr ⟨⟨hg.opChains (by simp) ho, hnew⟩,
        fun p hm => ⟨(hops p hm).1, fun hi => (hops p hm).2 (hf.bounds (.block p) hi)⟩⟩⟩
    have he : bs.push b ++ tail.toArray = bs ++ (b :: tail).toArray := by
      apply Array.toList_inj.mp
      simp only [Array.toList_append, Array.toList_push, List.append_assoc, List.singleton_append]
    exact he ▸ hchain

theorem framePhiPassesArg {phi : ResolvedInst} {arg : ArgTile}
    (h : PhiPassesArg ctx values src phi arg)
    (hf : LoweringFrame ctx ctx' ws ins ex) (hw : ∀ op ∈ arg.2, op ∉ ws) :
    PhiPassesArg ctx' values src phi arg := by
  cases phi with
  | bin => exact h
  | phi =>
    obtain ⟨input, hi, ho⟩ := h
    exact ⟨input, hi, ho.frame_avoiding hf hw⟩

theorem frameEdge {blocks : BlockMap}
    (h : LowersEdge ctx f blocks values src dst b args)
    (hf : LoweringFrame ctx ctx' ws ins ex)
    (hw : ∀ op ∈ argOps args, op ∉ ws)
    (hv : ∀ v ∈ argPtrs args, v.InBounds ctx.raw) :
    LowersEdge ctx' f blocks values src dst b args := by
  obtain ⟨hn, hb, block, he, ha⟩ := h
  refine ⟨hn, hb, block, he, ResolvesList.imp_right ha fun phi arg hm h => ?_⟩
  have hb := hv arg.1 (by simpa [argPtrs] using List.mem_map_of_mem (f := Prod.fst) hm)
  refine ⟨framePhiPassesArg h.1 hf (fun o ho => hw _ (List.mem_flatMap.mpr ⟨arg, hm, ho⟩)), ?_⟩
  simpa [typeOf, hf.valueTypes arg.1 hb] using h.2

theorem MatchesTermOp.operands_inBounds {code : Llvm} {props : propertiesOf code}
    (h : MatchesTermOp ctx op code args bs props) : ∀ v ∈ args, v.InBounds ctx.raw := by
  have he : op.getOperands! ctx.raw = args := by grind [MatchesOp]
  exact he ▸ fun v hv => OperationPtr.getOperands!_inBounds ctx.wellFormed.inBounds h.1 hv

theorem frameTerminator {blocks : BlockMap} {term : ResolvedTerminator}
    (h : LowersTerminatorTile ctx f blocks values src term tile)
    (hf : LoweringFrame ctx ctx' ws ins ex) (hw : ∀ op ∈ tile, op ∉ ws) :
    LowersTerminatorTile ctx' f blocks values src term tile := by
  cases term with
  | ret =>
    obtain ⟨v, cs, op, hv, ho, rfl⟩ := h
    exact ⟨v, cs, op, hv.frame_avoiding hf (fun _ hm => hw _ (by simp [hm])),
      hf.terminators (hw _ (by simp)) ho, rfl⟩
  | br =>
    obtain ⟨b, args, op, he, ho, rfl⟩ := h
    exact ⟨b, args, op, frameEdge he hf (fun _ hm => hw _ (by simp [hm])) (MatchesTermOp.operands_inBounds ho),
      hf.terminators (hw _ (by simp)) ho, rfl⟩
  | condBr =>
    obtain ⟨v, cs, y, n, ys, ns, op, hv, ht, hy, hn, ho, rfl⟩ := h
    have hin := MatchesTermOp.operands_inBounds ho
    exact ⟨v, cs, y, n, ys, ns, op, hv.frame_avoiding hf (fun _ hm => hw _ (by simp [hm])),
      (hf.valueTypes v (hin v (by simp))).trans ht,
      frameEdge hy hf (fun _ hm => hw _ (by simp [hm])) (fun v hm => hin v (by simp [hm])),
      frameEdge hn hf (fun _ hm => hw _ (by simp [hm])) (fun v hm => hin v (by simp [hm])),
      hf.terminators (hw _ (by simp)) ho, rfl⟩

theorem frameInstTiles {insts : List (ResolvedInst × Nat)}
    (h : ResolvesList (LowersResolvedInstTile ctx values) insts tiles)
    (hf : LoweringFrame ctx ctx' ws ins ex) (hw : ∀ op ∈ tiles.flatten, op ∉ ws) :
    ResolvesList (LowersResolvedInstTile ctx' values) insts tiles := by
  refine ResolvesList.imp_right h fun ⟨inst, _⟩ tile hm h => ?_
  cases inst with
  | phi => exact h
  | bin => exact LowersInstTile.frame_avoiding h hf fun o ho => hw o (List.mem_flatten.mpr ⟨tile, hm, ho⟩)

/-- The operations of a block, including the constants materialised for its terminator. -/
def LowersBlockCode (ctx : WfIRContext OpCode) (f : ResolvedFunction) (blocks : BlockMap)
    (values : ValueMap) (src offset : Nat) (b : ResolvedBlock) (block : BlockPtr) : Prop :=
  ∃ tiles term,
    ResolvesList (LowersResolvedInstTile ctx values) (b.insts.zipIdx offset) tiles ∧
    LowersTerminatorTile ctx f blocks values src b.terminator term ∧
    block.OpChain ctx.raw (tiles.flatten ++ term).toArray

theorem LowersBlockCode.frame {blocks : BlockMap}
    (h : LowersBlockCode ctx f blocks values src offset b block)
    (hf : LoweringFrame ctx ctx' ws ins ex) (hb : block ∉ ins)
    (hd : ∀ op ∈ ws, op.getParent! ctx.raw = none) :
    LowersBlockCode ctx' f blocks values src offset b block := by
  obtain ⟨tiles, term, ht, hl, hc⟩ := h
  have ho o (hm : o ∈ tiles.flatten ++ term) : o ∉ ws :=
    fun h => not_mem_ops_of_detached hc (hd o h) (List.mem_toArray.mpr hm)
  exact ⟨tiles, term, frameInstTiles ht hf (fun o hm => ho o (List.mem_append_left _ hm)),
    frameTerminator hl hf (fun o hm => ho o (List.mem_append_right _ hm)), hf.opChains hb hc⟩

theorem wireBlock_spec {blocks : Array BlockPtr} {b : ResolvedBlock}
    (h : (do
      (b.insts.zip defs).forM (wireDefinition (lookupValue values) block)
      lowerTerminator f blocks (lookupValue values) block src b.terminator : LowerM Unit).run ctx = .ok ((), ctx'))
    (ha : DefinitionsAllocated ctx block 0 b.insts defs)
    (hkeys : ∀ j v, defs[j]? = some v → values (.inst (offset + j)) = some v)
    (hn : (definitionOps defs).Nodup) (hc : block.OpChain ctx.raw #[])
    (hv : ∀ id v, values id = some v → v.InBounds ctx.raw)
    (hd : ∀ dst ∈ b.terminator.successors, dst ≠ 0) :
    LoweringFrame ctx ctx' (definitionOps defs) [block] [] ∧
      LowersBlockCode ctx' f (fun i => blocks[i]?) values src offset b block := by
  obtain ⟨⟨⟩, c, hw, ht⟩ := lowerM_bind_ok.mp h
  obtain ⟨hf, tiles, htiles, hc⟩ := wireDefinitions_spec hw ha hkeys hn hc hv
  obtain ⟨hg, term, hterm, hchain⟩ := lowerTerminator_spec ht hd hc (fun id v h => hf.bounds (.value v) (hv id v h))
  refine ⟨(hf.trans hg).mono (fun _ h => .inl (by simpa using h)) (by simp) (by simp),
    tiles, term, frameInstTiles htiles hg (by simp), hterm, ?_⟩
  simpa only [Array.empty_append, List.append_toArray, List.nil_append] using hchain

def RowAllocated (ctx : WfIRContext OpCode) (values : ValueMap) (row : BlockLoweringPlan)
    (defs : List ValuePtr) : Prop :=
  DefinitionsAllocated ctx row.block 0 row.source.insts defs ∧
  ∀ j v, defs[j]? = some v → values (.inst (row.offset + j)) = some v

theorem allocRows_frame (h : ResolvesList (RowAllocated ctx values) rows groups)
    (hf : LoweringFrame ctx ctx' ws ins ex) (hw : ∀ o ∈ groups.flatMap definitionOps, o ∉ ws) :
    ResolvesList (RowAllocated ctx' values) rows groups := by
  exact h.imp_right fun _ defs hm ⟨ha, hk⟩ =>
    ⟨ha.frame hf (fun o ho => hw o (List.mem_flatMap.mpr ⟨defs, hm, ho⟩)), hk⟩

theorem allocRows_detached (h : ResolvesList (RowAllocated ctx values) rows groups)
    (hm : op ∈ groups.flatMap definitionOps) : op.getParent! ctx.raw = none := by
  obtain ⟨defs, hm, ho⟩ := List.mem_flatMap.mp hm
  exact (h.mem_right hm).elim fun _ hr => hr.2.1.detached ho

theorem wireRows_spec {blocks : Array BlockPtr} {rows : List BlockLoweringPlan}
    (h : ((rows.zip groups).forM (wirePlan (lookupValue values) fun values p =>
      lowerTerminator f blocks values p.block p.index p.source.terminator)).run ctx = .ok ((), ctx'))
    (ha : ResolvesList (RowAllocated ctx values) rows groups)
    (hop : (groups.flatMap definitionOps).Nodup) (hblocks : (rows.map BlockLoweringPlan.block).Nodup)
    (hempty : ∀ row ∈ rows, row.block.OpChain ctx.raw #[])
    (hv : ∀ id v, values id = some v → v.InBounds ctx.raw)
    (hd : ∀ row ∈ rows, ∀ dst ∈ row.source.terminator.successors, dst ≠ 0) :
    LoweringFrame ctx ctx' (groups.flatMap definitionOps) (rows.map BlockLoweringPlan.block) [] ∧
      ∀ row ∈ rows, LowersBlockCode ctx' f (fun i => blocks[i]?) values
        row.index row.offset row.source row.block := by
  induction rows generalizing ctx ctx' groups with
  | nil => cases ha; cases h; exact ⟨LoweringFrame.refl, by simp⟩
  | cons row rows ih =>
    cases ha
    rename_i ops groups hr ha
    simp only [List.zip_cons_cons, List.forM_eq_forM, List.forM_cons, lowerM_bind_ok] at h
    obtain ⟨_, c, hw, ht⟩ := h
    have ⟨hn, htail, hdisj⟩ := List.nodup_append.mp (show (definitionOps ops ++ (groups.flatMap definitionOps)).Nodup from hop)
    have ⟨hnew, hblocks⟩ := List.nodup_cons.mp hblocks
    obtain ⟨hf, hrow⟩ := wireBlock_spec hw hr.1 hr.2 hn (hempty _ List.mem_cons_self) hv (hd _ List.mem_cons_self)
    have ha' := allocRows_frame ha hf (fun op hm ho => hdisj op ho op hm rfl)
    have hkeep r (hm : r ∈ rows) : r.block ∉ [row.block] :=
      fun he => hnew ((List.mem_singleton.mp he) ▸ List.mem_map_of_mem hm)
    obtain ⟨hg, hrows⟩ := ih ht ha' htail hblocks (fun r hm => hf.opChains (hkeep r hm) (hempty _ (List.mem_cons_of_mem _ hm)))
      (fun i v h => hf.bounds (.value v) (hv i v h)) (fun r hm => hd _ (List.mem_cons_of_mem _ hm))
    refine ⟨(hf.trans hg).mono (fun _ h => .inl h) (fun _ h => .inl h) (by simp), ?_⟩
    exact List.forall_mem_cons.mpr ⟨hrow.frame hg hnew (fun _ => allocRows_detached ha'), hrows⟩

/-- A block-local definition is found at the corresponding flattened source index. -/
theorem indexedBlock_results
    (hlen : ResolvesList (fun (p : ResolvedBlock × BlockPtr) (defs : List ValuePtr) =>
      defs.length = p.1.insts.length) body groups)
    (hrow : (row, defs) ∈ (indexBlocks body start offset).zip groups)
    (hvalue : defs[i]? = some v) :
    groups.flatten[(row.offset + i) - offset]? = some v ∧ offset ≤ row.offset := by
  induction hlen generalizing start offset with
  | nil => simp [indexBlocks] at hrow
  | @cons p head body groups hhead htail ih =>
    rcases p with ⟨b, block⟩
    change head.length = b.insts.length at hhead
    simp only [indexBlocks, List.zip_cons_cons, List.mem_cons] at hrow
    rcases hrow with he | hm
    · cases he
      simp only [List.flatten_cons, Nat.add_sub_cancel_left]
      exact ⟨(List.getElem?_append_left (List.getElem?_eq_some_iff.mp hvalue).1).trans hvalue, Nat.le_refl _⟩
    · obtain ⟨hv, ho⟩ := ih hm
      simp only [List.flatten_cons]
      rw [List.getElem?_append_right (by rw [hhead]; omega), hhead]
      have he : row.offset + i - offset - b.insts.length =
          row.offset + i - (offset + b.insts.length) := by omega
      exact ⟨he.symm ▸ hv, by omega⟩

theorem allocationLengths {body : List (ResolvedBlock × BlockPtr)}
    (ha : ResolvesList (fun p defs => DefinitionsAllocated ctx p.block 0 p.source.insts defs)
      (indexBlocks body start offset) groups) :
    ResolvesList (fun (p : ResolvedBlock × BlockPtr) (defs : List ValuePtr) =>
      defs.length = p.1.insts.length) body groups := by
  rw [← indexBlocks_pairs body start offset]
  exact ResolvesList.map_left_iff.mpr (ha.imp fun _ _ _ h => h.length)

theorem resolvePlanRows {body : List (ResolvedBlock × BlockPtr)}
    (ha : ResolvesList (fun p defs => DefinitionsAllocated ctx p.block 0 p.source.insts defs)
      (indexBlocks body 0 0) groups) :
    ResolvesList (RowAllocated ctx (functionValues f entry groups)) (indexBlocks body 0 0) groups := by
  exact ha.and_of_mem_zip fun row defs hrow j v hv => by
    simpa [functionValues] using (indexedBlock_results (allocationLengths ha) hrow hv).1

/-- Keep allocation evidence at its original context: wiring changes operation fields,
but the source-to-definition correspondence used for phi arguments stays the same. -/
theorem lowerBlocks_body_spec {blocks : Array BlockPtr} {region : RegionPtr}
    (h : (lowerBlocks (plansOf f blocks)
      (fun groups => lookupValue (functionValues f entry groups))
      fun values p => lowerTerminator f blocks values p.block p.index p.source.terminator).run ctx = .ok ((), ctx'))
    (hc : Complete.Created ctx f entry blocks) (hck : checkBlocks f = .ok ())
    (hchain : region.BlockChain ctx.raw blocks)
    (he : ∀ b ∈ blocks, b.OpChain ctx.raw #[]) :
    LoweringFrame ctx ctx' [] blocks.toList [] ∧ ∃ groups allocCtx,
      ResolvesList (fun (p : ResolvedBlock × BlockPtr) defs => DefinitionsAllocated allocCtx p.2 0 p.1.insts defs) (f.blocks.toList.zip blocks.toList) groups ∧
      ∀ row ∈ plansOf f blocks, LowersBlockCode ctx' f (fun i => blocks[i]?)
        (functionValues f entry groups)
        row.index row.offset row.source row.block := by
  simp only [lowerBlocks, lowerM_bind_ok] at h
  obtain ⟨groups, c, ha, hw⟩ := h
  obtain ⟨hf, halloc, hop, hfresh⟩ := Complete.allocGroups_spec ha
  obtain ⟨hv, _⟩ := Complete.allocatedValues (hc.frame hf) hck halloc
  have htarget := plansOf_targets hc.size
  have hnd : blocks.toList.Nodup := List.nodup_iff_eq_of_getElem_eq.mpr fun i j hi hj h =>
    Classical.byContradiction fun hn => RegionPtr.BlockChain_array_injective hchain i j hi hj hn h
  have hnd' : ((plansOf f blocks).map BlockLoweringPlan.block).Nodup := by rwa [htarget]
  obtain ⟨hg, hrows⟩ := wireRows_spec hw (resolvePlanRows halloc) hop hnd'
    (fun row hm => hf.opChains (by simp) (he _ (by
      exact Array.mem_toList_iff.mp (htarget ▸ List.mem_map_of_mem (f := BlockLoweringPlan.block) hm))))
    hv (fun row hm => by
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hm
      have hs := (plansOf_get.mp (List.getElem?_eq_some_iff.mpr ⟨hk, hget⟩)).1
      intro dst hd
      exact ((checkBlocks_accepts_iff.mp hck).2.1 _ (Complete.mem_of_get hs) _ hd).1)
  have hl : ResolvesList (fun (p : ResolvedBlock × BlockPtr) defs => DefinitionsAllocated c p.2 0 p.1.insts defs)
      (f.blocks.toList.zip blocks.toList) groups := by
    rw [← indexBlocks_pairs (f.blocks.toList.zip blocks.toList) 0 0]
    exact ResolvesList.map_left_iff.mpr halloc
  refine ⟨(hf.trans hg).mono (fun op hm => .inr (hfresh op (by simpa using hm))) ?_ (by simp),
    groups, c, hl, hrows⟩
  intro block hm
  refine .inl ?_
  change block ∈ (plansOf f blocks).map BlockLoweringPlan.block at hm
  rwa [htarget] at hm

theorem definitions_length
    (h : ResolvesList (fun (p : ResolvedBlock × BlockPtr) (defs : List ValuePtr) =>
      defs.length = p.1.insts.length) body groups) :
    groups.flatten.length = (body.flatMap (·.1.insts)).length := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.flatten_cons, List.flatMap_cons, List.length_append, h, ih]

theorem validMappedRef {blocks : Array BlockPtr} {id : ValueId}
    (hs : blocks.size = f.blocks.size)
    (h : ResolvesList (fun (p : ResolvedBlock × BlockPtr) (defs : List ValuePtr) =>
      defs.length = p.1.insts.length) (f.blocks.toList.zip blocks.toList) groups)
    (hv : functionValues f entry groups id = some v) :
    ValidResolvedValue f.header.params.length (f.blocks.toList.flatMap (·.insts)).length (.ref id) := by
  cases id with
  | param i => simpa [ValidResolvedValue, functionValues] using (show i < f.header.params.length from by
      exact Classical.byContradiction fun h => by simp [functionValues, h] at hv)
  | inst i =>
    have he : groups.flatten[i]? = some v := by
      simpa [functionValues] using hv
    have hb := (List.getElem?_eq_some_iff.mp he).1
    have hm : (f.blocks.toList.zip blocks.toList).map Prod.fst = f.blocks.toList :=
      List.map_fst_zip (by simp [hs])
    rw [definitions_length h, ← List.flatMap_map, hm] at hb
    exact hb

theorem OperandTile.valid
    (h : OperandTile ctx values ty v ptr tile)
    (hvalid : ∀ id ptr, values id = some ptr →
      ValidResolvedValue f.header.params.length (f.blocks.toList.flatMap (·.insts)).length (.ref id)) :
    ValidResolvedValue f.header.params.length (f.blocks.toList.flatMap (·.insts)).length v := by
  cases v with
  | ref id => exact hvalid id ptr h.1
  | intConst => trivial

theorem binaryTile_valid
    (h : LowersResolvedInstTile ctx values (.bin i, key) tile)
    (hvalid : ∀ id ptr, values id = some ptr →
      ValidResolvedValue f.header.params.length (f.blocks.toList.flatMap (·.insts)).length (.ref id)) :
    ValidResolvedInst f.header.params.length (f.blocks.toList.flatMap (·.insts)).length f.blocks.size (.bin i) := by
  cases i
  obtain ⟨_, _, _, _, _, _, hl, hr, _⟩ := h
  exact ⟨OperandTile.valid hl hvalid, OperandTile.valid hr hvalid⟩

theorem terminatorTile_valid {blocks : BlockMap} {t : ResolvedTerminator}
    (h : LowersTerminatorTile ctx f blocks values src t tile)
    (hd : ∀ dst ∈ t.successors, dst < f.blocks.size)
    (hvalid : ∀ id ptr, values id = some ptr →
      ValidResolvedValue f.header.params.length (f.blocks.toList.flatMap (·.insts)).length (.ref id)) :
    ValidResolvedTerminator f.header.params.length (f.blocks.toList.flatMap (·.insts)).length f.blocks.size t := by
  cases t with
  | ret => obtain ⟨_, _, _, hv, _⟩ := h; exact OperandTile.valid hv hvalid
  | br dst => exact hd dst (by simp [ResolvedTerminator.successors])
  | condBr c yes no =>
    obtain ⟨_, _, _, _, _, _, _, hv, _⟩ := h
    exact ⟨OperandTile.valid hv hvalid, hd yes (by simp [ResolvedTerminator.successors]),
      hd no (by simp [ResolvedTerminator.successors])⟩

theorem phi_valid {blocks : BlockMap} {incoming : List (BlockId × ResolvedValue)}
    (ht : ∀ i b, f.blocks[i]? = some b → ∃ tile, LowersTerminatorTile ctx f blocks values i b.terminator tile)
    (hvalid : ∀ id ptr, values id = some ptr →
      ValidResolvedValue f.header.params.length (f.blocks.toList.flatMap (·.insts)).length (.ref id))
    (hb : f.blocks[dst]? = some b) (hm : .phi ty incoming ∈ b.insts)
    (ha : PhiInputsAgree incoming) (hp : HasPredEdges f dst (incoming.map Prod.fst)) :
    ValidResolvedInst f.header.params.length (f.blocks.toList.flatMap (·.insts)).length f.blocks.size (.phi ty incoming) := by
  intro ⟨src, value⟩ hv
  obtain ⟨b', hb', hd⟩ := Complete.HasPredEdges.src hp hv
  refine ⟨(Array.getElem?_eq_some_iff.mp hb').1, ?_⟩
  cases value with
  | intConst => trivial
  | ref id =>
    obtain ⟨_, ht⟩ := ht src b' hb'
    obtain ⟨_, _, he⟩ := Complete.term_edge ht hd
    obtain ⟨ptr, hr, _⟩ := Complete.LowersEdge.ref_typed he hb hm ha hv
    exact hvalid id ptr hr

theorem plansOf_code {blocks : Array BlockPtr}
    (h : ∀ row ∈ plansOf f blocks, LowersBlockCode ctx f (fun i => blocks[i]?) values
      row.index row.offset row.source row.block)
    (hs : f.blocks[k]? = some source) (hb : blocks[k]? = some target) :
    LowersBlockCode ctx f (fun i => blocks[i]?) values k
      ((f.blocks.toList.take k).map (·.insts.length)).sum source target := by
  let row := BlockLoweringPlan.mk source target k ((f.blocks.toList.take k).map (·.insts.length)).sum
  exact h row (List.mem_of_getElem? (plansOf_get.mpr ⟨hs, hb, rfl, rfl⟩))

theorem loweredFunction_valid {blocks : Array BlockPtr}
    (hsize : blocks.size = f.blocks.size)
    (hck : checkBlocks f = .ok ())
    (h : ∀ row ∈ plansOf f blocks, LowersBlockCode ctx f (fun i => blocks[i]?) values
      row.index row.offset row.source row.block)
    (hvalid : ∀ id ptr, values id = some ptr →
      ValidResolvedValue f.header.params.length (f.blocks.toList.flatMap (·.insts)).length (.ref id)) :
    ValidResolvedFunction f := by
  have hcode k b (hs : f.blocks[k]? = some b) :=
    plansOf_code h hs (Array.getElem?_eq_getElem (show k < blocks.size by rw [hsize]; exact (Array.getElem?_eq_some_iff.mp hs).1))
  have ht k (b : ResolvedBlock) (hs : f.blocks[k]? = some b) :
      ∃ tile, LowersTerminatorTile ctx f (fun i => blocks[i]?) values k b.terminator tile := by
    obtain ⟨_, tile, _, ht, _⟩ := hcode k b hs
    exact ⟨tile, ht⟩
  obtain ⟨_, hd, hphi⟩ := checkBlocks_accepts_iff.mp hck
  intro b hb
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hb
  have hs : f.blocks[k]? = some b := by simpa using List.getElem?_eq_some_iff.mpr ⟨hk, hget⟩
  obtain ⟨_, _, hi, hterm, _⟩ := hcode k b hs
  refine ⟨fun i hm => ?_, terminatorTile_valid hterm (fun dst hh => (hd b hb dst hh).2) hvalid⟩
  cases i with
  | bin i =>
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hm
    have hz : (.bin i, ((f.blocks.toList.take k).map (·.insts.length)).sum + j) ∈ b.insts.zipIdx ((f.blocks.toList.take k).map (·.insts.length)).sum := by
      simp [List.mk_mem_zipIdx_iff_le_and_getElem?_sub, List.getElem?_eq_some_iff.mpr ⟨hj, hget⟩]
    obtain ⟨_, -, htile⟩ := ResolvesList.mem_left hi hz
    exact binaryTile_valid htile hvalid
  | phi ty incoming =>
    have ⟨ha, hp⟩ := (hphi b k (List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using hs))).2 ty incoming hm
    exact phi_valid ht hvalid hs hm ha hp

theorem constructBlockArgs {blocks : Array BlockPtr} {b : ResolvedBlock}
    (hc : Complete.Created ctx f entry blocks) (hd : k ≠ 0)
    (hs : f.blocks[k]? = some b) (hb : blocks[k]? = some block)
    (hg : ResolvesList (fun (p : ResolvedBlock × BlockPtr) defs =>
      DefinitionsAllocated allocCtx p.2 0 p.1.insts defs) (f.blocks.toList.zip blocks.toList) groups)
    (hck : checkBlocks f = .ok ()) :
    LowersBlockArgs ctx.raw (functionValues f entry groups) f k
      (b.insts.zipIdx ((f.blocks.toList.take k).map (·.insts.length)).sum) block := by
  let offset := ((f.blocks.toList.take k).map (·.insts.length)).sum
  let row := BlockLoweringPlan.mk b block k offset
  have hrow : (plansOf f blocks)[k]? = some row := plansOf_get.mpr ⟨hs, hb, rfl, rfl⟩
  have hsrc : (f.blocks.toList.zip blocks.toList)[k]? = some (b, block) :=
    List.getElem?_zip_eq_some.mpr ⟨by simpa using hs, by simpa using hb⟩
  have hi : k < groups.length := hg.length_eq ▸ (List.getElem?_eq_some_iff.mp hsrc).1
  have hops := hg.getElem? hsrc (List.getElem?_eq_getElem hi)
  have hzip : (row, groups[k]) ∈ (plansOf f blocks).zip groups :=
    List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hrow, List.getElem?_eq_getElem hi⟩)
  have hvalues j v (hv : groups[k][j]? = some v) :
      functionValues f entry groups (.inst (offset + j)) = some v := by
    have he := indexedBlock_results (offset := 0) (start := 0) (hg.imp fun _ _ _ h => h.length) hzip hv
    simpa [functionValues, row] using he.1
  have htypes j ty (ht : (b.insts.filterMap ResolvedInst.phiType)[j]? = some ty) :=
    (Complete.blockArgs_ready hc hck hs hb ht).2
  have hphi := ((checkBlocks_accepts_iff.mp hck).2.2 b k
    (List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using hs))).2
  have hr := hops.phiArgs (dst := k) (raw := ctx.raw) hvalues
    (fun j ty ht => by simpa [BlockPtr.getArgument] using htypes j ty ht) hphi
  have hn : block.getNumArguments! ctx.raw = (b.insts.filterMap ResolvedInst.phiType).length := by
    rw [← BlockPtr.getArgumentTypes!.size_eq_getNumArguments!, hc.args k b block hd hs hb, ← List.map_filterMap]
    simp
  simpa [LowersBlockArgs, BlockPtr.getArguments!, hn, List.range_eq_range', offset] using hr

theorem frame_arguments {block : BlockPtr} (hf : LoweringFrame ctx ctx' ws ins ex) (hb : block.InBounds ctx.raw) :
    block.getArguments! ctx'.raw = block.getArguments! ctx.raw := by
  have he := congrArg Array.size (hf.arguments block hb)
  rw [BlockPtr.getArgumentTypes!.size_eq_getNumArguments!, BlockPtr.getArgumentTypes!.size_eq_getNumArguments!] at he
  simp [BlockPtr.getArguments!, he]

theorem frameBlockArgs {insts : List (ResolvedInst × Nat)}
    (h : LowersBlockArgs ctx.raw values f k insts block)
    (hf : LoweringFrame ctx ctx' ws ins ex) (hb : block.InBounds ctx.raw) :
    LowersBlockArgs ctx'.raw values f k insts block := by
  unfold LowersBlockArgs at *
  rw [frame_arguments hf hb]
  refine ResolvesList.imp_right h fun _ arg hm ⟨ty, incoming, he, ht, hv, ha, hh⟩ => ?_
  have hi := BlockPtr.getArguments!_inBounds ctx.wellFormed.inBounds hb (Array.mem_toList_iff.mp hm)
  exact ⟨ty, incoming, he, (hf.valueTypes arg hi).trans ht, hv, ha, hh⟩

theorem frameEntry {blocks : BlockMap}
    (h : LowersEntry ctx f blocks values block)
    (hf : LoweringFrame ctx ctx' [] ins ex) (hb : block ∉ ins) :
    LowersEntry ctx' f blocks values block := by
  obtain ⟨src, tiles, term, hs, hl, hargs, hvals, hp, ht, hr, hc⟩ := h
  refine ⟨src, tiles, term, hs, hl, (hf.arguments block hc.blockInBounds).trans hargs,
    fun i => by rw [frame_arguments hf hc.blockInBounds]; exact hvals i, hp,
    frameInstTiles ht hf (by simp), frameTerminator hr hf (by simp), hf.opChains hb hc⟩

theorem frameBlock {blocks : BlockMap}
    (h : LowersBlock ctx f blocks values k block)
    (hf : LoweringFrame ctx ctx' [] ins ex) (hb : block ∉ ins) :
    LowersBlock ctx' f blocks values k block := by
  obtain ⟨src, tiles, term, hs, hl, ho, ha, ht, hr, hc⟩ := h
  exact ⟨src, tiles, term, hs, hl, ho, frameBlockArgs ha hf hc.blockInBounds,
    frameInstTiles ht hf (by simp), frameTerminator hr hf (by simp), hf.opChains hb hc⟩

theorem frameFunction (h : LowersFunction ctx f op)
    (hf : LoweringFrame ctx ctx' [] [parent] [])
    (hm : MatchesOp ctx root Builtin.module #[] #[] #[r] default defaultModuleAttrs)
    (hb : r.BlockChain ctx.raw #[parent]) :
    LowersFunction ctx' f op := by
  obtain ⟨hv, region, body, entry, values, hfun, hr, hs, he, hentry, hblocks⟩ := h
  have hne : op ≠ root := by
    have h1 : op.getOpType! ctx.raw = ofDialect OpCode Llvm.func := by grind [MatchesOp]
    have h2 : root.getOpType! ctx.raw = ofDialect OpCode Builtin.module := by grind [MatchesOp]
    intro h; subst op; exact nomatch h1.symm.trans h2
  have ha : ∀ b ∈ body, b ∉ [parent] := by
    intro b hmem hparent
    cases List.mem_singleton.mp hparent
    have eq := Option.some.inj ((hr.opParent hmem).symm.trans (hb.opParent (by simp)))
    exact hne (Option.some.inj ((hfun.singletonRegion_parent hr.inBounds).symm.trans
      (eq ▸ hm.singletonRegion_parent hb.inBounds)))
  exact ⟨hv, region, body, entry, values, hf.fields (by simp) hfun, hf.blockChains (by simp) hr, hs,
    he, frameEntry hentry hf (ha _ (Array.mem_of_getElem? he)),
    fun i b hi get => frameBlock (hblocks i b hi get) hf (ha _ (Array.mem_of_getElem? get))⟩

theorem emit_function_spec
    (h : (emit .func #[] #[] #[region]
      { sym_name := ⟨f.header.name.toUTF8⟩
        function_type := { inputs := (f.header.params.toArray.map (lowerType ·.ty)).map Subtype.val,
                           outputs := #[(lowerType f.header.retType).val] }
        extra := defaultFuncExtra } parent).run ctx = .ok (op, ctx'))
    (hp : parent.OpChain ctx.raw ops) :
    LoweringFrame ctx ctx' [] [parent] [] ∧ parent.OpChain ctx'.raw (ops.push op) ∧
      MatchesOp ctx' op Llvm.func #[] #[] #[region]
        (LLVMFuncProperties.mk ⟨f.header.name.toUTF8⟩
          { inputs := f.header.params.toArray.map (fun p => (lowerType p.ty).val)
            outputs := #[(lowerType f.header.retType).val] } defaultFuncExtra) := by
  obtain ⟨hf, hm, _, _, he⟩ := emit_spec h
  have hinputs : (f.header.params.toArray.map (lowerType ·.ty)).map Subtype.val =
      f.header.params.toArray.map (fun p => (lowerType p.ty).val) := Array.map_map
  exact ⟨hf, he _ hp, by rwa [hinputs] at hm⟩

theorem assembleFunction {blocks : Array BlockPtr}
    (hc : Complete.Created ctx f entry blocks) (hregion : region.BlockChain ctx.raw blocks)
    (hcheck : checkBlocks f = .ok ())
    (hg : ResolvesList (fun (p : ResolvedBlock × BlockPtr) defs =>
      DefinitionsAllocated allocCtx p.2 0 p.1.insts defs) (f.blocks.toList.zip blocks.toList) groups)
    (hcode : ∀ row ∈ plansOf f blocks, LowersBlockCode ctx f (fun i => blocks[i]?)
      (functionValues f entry groups)
      row.index row.offset row.source row.block)
    (hm : MatchesOp ctx op Llvm.func #[] #[] #[region]
      (LLVMFuncProperties.mk ⟨f.header.name.toUTF8⟩
          { inputs := f.header.params.toArray.map (fun p => (lowerType p.ty).val)
            outputs := #[(lowerType f.header.retType).val] } defaultFuncExtra)) :
    LowersFunction ctx f op := by
  obtain ⟨⟨src, hsrc, hnone⟩, _, hphis⟩ := checkBlocks_accepts_iff.mp hcheck
  have hv := loweredFunction_valid hc.size hcheck hcode (fun _ _ => validMappedRef hc.size (hg.imp fun _ _ _ h => h.length))
  refine ⟨hv, region, blocks, entry, functionValues f entry groups, hm, hregion, hc.size, hc.first, ?_, ?_⟩
  · obtain ⟨tiles, term, ht, hterm, hchain⟩ := plansOf_code hcode hsrc hc.first
    exact ⟨src, tiles, term, hsrc, hc.first, hc.entryArgs, fun _ => functionValues_param hc.entryArgs,
      hnone, by simpa using ht, hterm, hchain⟩
  · intro k block hk hb
    have hs : k < f.blocks.size := hc.size ▸ (Array.getElem?_eq_some_iff.mp hb).1
    have hsrc := Array.getElem?_eq_getElem hs
    obtain ⟨tiles, term, ht, hterm, hchain⟩ := plansOf_code hcode hsrc hb
    have hmem : (f.blocks[k], k) ∈ f.blocks.toList.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (by
      simpa only [Array.getElem?_toList] using hsrc)
    have horder := (hphis _ k hmem).1
    exact ⟨_, tiles, term, hsrc, hb, horder, constructBlockArgs hc hk hsrc hb hg hcheck, ht, hterm, hchain⟩

theorem lowerFunction_spec (h : (lowerFunction parent f).run ctx = .ok (op, ctx'))
    (hp : parent.OpChain ctx.raw ops) :
    LoweringFrame ctx ctx' [] [parent] [] ∧ parent.OpChain ctx'.raw (ops.push op) ∧ LowersFunction ctx' f op := by
  have hck := lowerFunction_checkBlocks h
  obtain ⟨⟨src, hsrc, _⟩, _⟩ := checkBlocks_accepts_iff.mp hck
  simp only [lowerFunction, lowerM_bind_ok] at h
  obtain ⟨⟨⟩, c, hcheck, ⟨region, entry⟩, d, hbody, tail, e, htail, ⟨⟩, g, hw, hf⟩ := h
  have hce : c = ctx := by
    simpa [StateT.run, StateT.lift, hck, Functor.map, Except.map, eq_comm] using hcheck
  subst c
  obtain ⟨hbodyFrame, hentryRegion, hentry, hnewRegion, hnewEntry⟩ := createBody_spec hbody
  obtain ⟨htailFrame, hregion, hempty⟩ := createBlocks_spec htail hentryRegion
  obtain ⟨_, _, _, hent, htypes⟩ := Complete.createBody_ok hbody
  obtain ⟨hg, hts⟩ := Complete.createBlocks_ok htail
  let blocks := (entry :: tail).toArray
  have hc := Complete.created_of_tail hsrc (hg.bounds (.block entry) hent) ((hg.arguments entry hent).trans htypes) hts
  have hreg : region.BlockChain e.raw blocks := by
    change region.BlockChain e.raw (entry :: tail).toArray
    rw [List.toArray_cons]
    exact hregion
  have he : ∀ b ∈ blocks, b.OpChain e.raw #[] := by
    intro b hm
    rcases List.mem_cons.mp (List.mem_toArray.mp hm) with rfl | hm
    · exact htailFrame.opChains (by simp) hentry
    · exact (hempty b hm).1
  obtain ⟨hwf, groups, allocCtx, hgroups, hrows⟩ := lowerBlocks_body_spec hw hc hck hreg he
  have hnew b (hm : b ∈ blocks) : ¬b.InBounds ctx.raw := by
    rcases List.mem_cons.mp (List.mem_toArray.mp hm) with rfl | hm
    · exact hnewEntry
    · exact fun hi => (hempty b hm).2 (hbodyFrame.bounds (.block b) hi)
  have hframeBefore : LoweringFrame ctx g [] [] [] := by
    refine ((hbodyFrame.trans htailFrame).trans hwf).mono (by simp) ?_ (by simpa using hnewRegion)
    intro b hm
    exact .inr (hnew b (Array.mem_toList_iff.mp hm))
  obtain ⟨hf, hp', hmatch⟩ := emit_function_spec hf (hframeBefore.opChains (by simp) hp)
  refine ⟨hframeBefore.trans hf, hp', assembleFunction ((hc.frame hwf).frame hf)
    (hf.blockChains (by simp) (hwf.blockChains (by simp) hreg)) hck hgroups ?_ hmatch⟩
  intro row hm
  refine (hrows row hm).frame hf ?_ (by simp)
  intro heq
  have hmem : row.block ∈ blocks := by
    have hh := List.mem_map_of_mem (f := BlockLoweringPlan.block) hm
    rw [plansOf_targets hc.size] at hh
    exact Array.mem_toList_iff.mp hh
  have he : row.block = parent := List.mem_singleton.mp heq
  subst parent
  exact hnew _ hmem hp.blockInBounds

theorem lowerFunctions_spec {fs : List ResolvedFunction}
    (h : (fs.forM fun f => do let _ ← lowerFunction parent f).run ctx = .ok ((), ctx'))
    (hm : MatchesOp ctx root Builtin.module #[] #[] #[region] default defaultModuleAttrs)
    (hr : region.BlockChain ctx.raw #[parent]) (hp : parent.OpChain ctx.raw ops) :
    LoweringFrame ctx ctx' [] [parent] [] ∧ ∃ newOps,
      ResolvesList (LowersFunction ctx') fs newOps ∧ parent.OpChain ctx'.raw (ops ++ newOps.toArray) := by
  induction fs generalizing ctx ops with
  | nil => cases h; exact ⟨LoweringFrame.refl.mono (by simp) (by simp) (by simp), [], .nil, by simpa using hp⟩
  | cons f fs ih =>
    simp only [List.forM_eq_forM, List.forM_cons, lowerM_bind_ok] at h
    obtain ⟨_, _, ⟨op, c, hf, he⟩, ht⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (lowerM_pure_ok.mp he)
    obtain ⟨hf, hc, hof⟩ := lowerFunction_spec hf hp
    have hmod := hf.fields (by simp) hm
    have hrc := hf.blockChains (by simp) hr
    obtain ⟨hg, os, hos, hchain⟩ := ih ht hmod hrc hc
    refine ⟨(hf.trans hg).mono (by simp) (by simp) (by simp), op :: os, .cons (frameFunction hof hg hmod hrc) hos, ?_⟩
    have he : ops.push op ++ os.toArray = ops ++ (op :: os).toArray := by
      apply Array.toList_inj.mp
      simp only [Array.toList_append, Array.toList_push, List.append_assoc, List.singleton_append]
    exact he ▸ hchain

end Sound

theorem lowerModule_sound (h : lowerModule m = .ok (ctx, root)) : LowersModule ctx m root := by
  rcases hc : createModule with _ | ⟨c, op⟩
  · simp [lowerModule, hc] at h
  obtain ⟨r, block, hm, hr, hp, _, hargs⟩ := createModule_sound hc
  have he : (op.getRegion! c.raw 0).getFirstBlock! c.raw = some block := by
    rw [← OperationPtr.getRegions!.getElem!_eq_getRegion!, hm.regions_eq]
    simpa using hr.first
  simp only [lowerModule, hc, he, Except.bind_eq_ok] at h
  obtain ⟨⟨⟨⟩, d⟩, hf, hon⟩ := h
  change Except.ok (d, op) = _ at hon
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hon)
  obtain ⟨hf, os, hos, hchain⟩ := Sound.lowerFunctions_spec hf hm hr hp
  exact ⟨r, block, os, hf.fields (by simp) hm, hf.blockChains (by simp) hr, by simpa using hchain,
    (hf.arguments block hp.blockInBounds).trans hargs, hos⟩

theorem lowersModule_of_lowerModule_iso
    (he : lowerModule m = .ok (ctx', root'))
    (hi : equivalent_modulo_renaming ctx root ctx' root') :
    LowersModule ctx m root :=
  (lowerModule_sound he).of_iso hi.symm

theorem lowerModule_correct_of_unique
    (unique : ∀ {ctx₁ ctx₂ root₁ root₂}, LowersModule ctx₁ m root₁ → LowersModule ctx₂ m root₂ →
      equivalent_modulo_renaming ctx₁ root₁ ctx₂ root₂) :
    LowersModule ctx m root ↔ ∃ ctx₂ root₂, lowerModule m = .ok (ctx₂, root₂) ∧
      equivalent_modulo_renaming ctx root ctx₂ root₂ := by
  constructor
  · intro h
    obtain ⟨ctx₂, root₂, he⟩ := lowerModule_total h
    exact ⟨ctx₂, root₂, he, unique h (lowerModule_sound he)⟩
  · rintro ⟨_, _, he, hi⟩
    exact lowersModule_of_lowerModule_iso he hi

/-! ## Reversal -/

theorem collectLoweredChain_loop_eq {next : α → Option α} {xs : List α} {fuel : Nat}
    (hf : xs.length ≤ fuel) (hn : ∀ i x, xs[i]? = some x → next x = xs[i+1]?) (acc : List α) :
    collectLoweredChain.loop next fuel xs.head? acc = .ok (acc.reverse ++ xs) := by
  induction xs generalizing fuel acc with
  | nil => simp [collectLoweredChain.loop]
  | cons x xs ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hnext : next x = xs.head? := by simpa [List.head?_eq_getElem?] using hn 0 x rfl
      simp only [List.head?_cons, collectLoweredChain.loop, hnext]
      rw [ih (by simpa using hf) (fun i y hy => hn (i+1) y hy)]
      simp

theorem collectLoweredChain_eq {next : α → Option α} {xs : Array α} {fuel : Nat}
    (hf : xs.size ≤ fuel) (hn : ∀ i (hi : i < xs.size), next xs[i] = xs[i+1]?) :
    collectLoweredChain next fuel xs[0]? = .ok xs.toList := by
  simpa [collectLoweredChain, List.head?_eq_getElem?] using
    collectLoweredChain_loop_eq (xs := xs.toList) (by simpa using hf)
      (fun i x hx => by
        have ⟨hi, he⟩ := Array.getElem?_eq_some_iff.mp (by simpa using hx : xs[i]? = some x)
        simpa [he] using hn i hi) []

theorem size_le_hashMap_of_nodup {xs : Array α} [BEq α] [LawfulBEq α] [Hashable α]
    (m : Std.HashMap α β) (hn : xs.toList.Nodup) (hm : ∀ x ∈ xs, x ∈ m) :
    xs.size ≤ m.size := by
  simpa using hn.length_le_of_subset (l₂ := m.keys) (fun x hx => Std.HashMap.mem_keys.mpr (hm x (by simpa using hx)))

theorem reverseBlockOps_eq (h : BlockPtr.OpChain b raw ops) :
    reverseBlockOps raw b = .ok ops.toList := by
  rw [reverseBlockOps, h.first]
  exact collectLoweredChain_eq
    (size_le_hashMap_of_nodup _ (BlockPtr.OpChain_array_toList_Nodup h) (fun _ => h.arrayInBounds)) (fun _ => h.next)

theorem reverseRegion_eq (ho : op.getRegions! raw = #[r]) (h : RegionPtr.BlockChain r raw bs) :
    reverseRegion raw op = .ok bs.toList := by
  have hn : bs.toList.Nodup := List.nodup_iff_eq_of_getElem_eq.mpr fun i j hi hj he =>
    Classical.byContradiction fun hne => RegionPtr.BlockChain_array_injective h i j hi hj hne he
  rw [reverseRegion, ho]
  change collectLoweredChain _ _ (r.getFirstBlock! raw) = _
  rw [h.first]
  exact collectLoweredChain_eq (size_le_hashMap_of_nodup _ hn (fun _ => h.arrayInBounds)) (fun _ => h.next)

theorem reverseModule_eq_mapM {ops : List OperationPtr}
    (hm : MatchesOp ctx root Builtin.module #[] #[] #[r] default defaultModuleAttrs)
    (hr : RegionPtr.BlockChain r ctx.raw #[b]) (hb : BlockPtr.OpChain b ctx.raw ops.toArray) :
    reverseModule ctx root = ResolvedModule.mk <$> ops.mapM (reverseFunction ctx.raw) := by
  have hroot : ctx.raw.operations.contains root = true := Std.HashMap.mem_iff_contains.mp hm.1
  have hcode : root.getOpType! ctx.raw = .builtin .module := congrArg Prod.fst hm.2.2
  rw [reverseModule]
  simp [hroot, hcode, reverseRegion_eq hm.regions_eq hr, reverseBlockOps_eq hb, bind, Except.bind,
    pure, Except.pure, Functor.map, Except.map]

theorem reverseModule_of_lowers (h : LowersModule ctx m root)
    (hfunction : ∀ f op, LowersFunction ctx f op →
      ∃ f', reverseFunction ctx.raw op = .ok f' ∧ f'.Equiv f) :
    ∃ m', reverseModule ctx root = .ok m' ∧ m'.Equiv m := by
  obtain ⟨r, b, ops, hm, hr, hb, _, hf⟩ := h
  rw [reverseModule_eq_mapM hm hr hb]
  have recovers {fs ops} (h : ResolvesList (LowersFunction ctx) fs ops) :
      ∃ fs', ops.mapM (reverseFunction ctx.raw) = .ok fs' ∧ ResolvesList ResolvedFunction.Equiv fs' fs := by
    induction h with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons h _ ih =>
      obtain ⟨f', he, hEq⟩ := hfunction _ _ h
      obtain ⟨fs', ht, hEq'⟩ := ih
      exact ⟨f' :: fs', by simp [List.mapM_cons, he, ht, bind, Except.bind, pure, Except.pure], .cons hEq hEq'⟩
  obtain ⟨fs', he, heq⟩ := recovers hf
  exact ⟨⟨fs'⟩, by rw [he]; rfl, heq⟩

theorem reverseModule_lowerModule_of_reverseFunction
    (h : ValidResolvedModule m)
    (hfunction : ∀ ctx f op, LowersFunction ctx f op →
      ∃ f', reverseFunction ctx.raw op = .ok f' ∧ f'.Equiv f) :
    ∃ m', (lowerModule m >>= reverseModule.uncurry) = .ok m' ∧ m'.Equiv m := by
  obtain ⟨ctx, root, hl⟩ := lowerModule_total_of_valid h
  obtain ⟨m', hr, he⟩ := reverseModule_of_lowers (lowerModule_sound hl) (hfunction ctx)
  exact ⟨m', by rw [hl]; exact hr, he⟩

end Veir.LLVMLowering
