import Veir.Parser.LLVM.Readback.Terminators

namespace Veir.LLVMReadback
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend Skeleton
attribute [local simp] ok_bind map_ok pure_eq_ok

variable {ctx : WfIRContext OpCode} {p : Placement} {whole : Op} {pre : OpPath} {f : ResolvedFunction}
  (hr : p.Realizes ctx whole) (he : whole.at pre = some (rebase pre (function f)))
include hr he

theorem block_read (hd : FunctionDomain f) (hb : f.blocks[i]? = some source) :
    ∃ decoded, reverseBlock ctx.raw (functionBlockIds p pre f) (functionValue ctx p pre f)
      (placedOps p (bodyBlock pre i) (block f (definitionLocations f) source i).operations) = .ok decoded ∧
      BlockDecodes f i source decoded := by
  have atBlock := function_opsAt hb
  have finish := instructions_end (definitionLocations f) (bodyBlock [] i) source.insts 0
  simp only [Nat.zero_add] at finish
  let insts := (source.insts.filter (·.phiType.isNone)).map ResolvedInst.canonicalize
  have instRead := instructions_read hr he hd
    (hd.references source (LLVMSource.mem_of_get hb)).1 atBlock.left
  obtain ⟨before, last, layout, skip, decoded, termRead, termAgree⟩ := terminator_read hr he hd hb (by
    simpa only [Nat.zero_add, ← finish] using atBlock.right)
  rw [← slicePointers_placed]
  simp only [block, slicePointers_append, Nat.zero_add, ← finish]
  rw [layout, ← List.append_assoc]
  refine ⟨(insts, decoded), ?_, rfl, termAgree⟩
  have prefixRead := filterMapM_append_ok instRead skip
  simp only [List.append_nil] at prefixRead
  simp only [reverseBlock, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.reverse_reverse, prefixRead, ok_bind, termRead]
  rfl

/-- Ordered source positions identify every decoded block; no pointer-index inverse is needed. -/
theorem decoded_blocks (hd : FunctionDomain f) :
    ∃ decoded, (bodyRows p pre f).mapM (fun row =>
        reverseBlock ctx.raw (functionBlockIds p pre f) (functionValue ctx p pre f) row.2) = .ok decoded ∧
      decoded.length = f.blocks.size ∧
      ∀ i source d, f.blocks[i]? = some source → decoded[i]? = some d → BlockDecodes f i source d := by
  obtain ⟨decoded, read, agree⟩ := ResolvesList.mapM_ok (xs := f.blocks.toList.zipIdx)
    (g := fun (source, i) => reverseBlock ctx.raw (functionBlockIds p pre f) (functionValue ctx p pre f)
      (placedOps p (bodyBlock pre i) (block f (definitionLocations f) source i).operations))
    (P := fun row d => BlockDecodes f row.2 row.1 d) fun (source, i) hm =>
      block_read hr he hd (by simpa using List.mk_mem_zipIdx_iff_getElem?.mp hm)
  refine ⟨decoded, ?_, by simpa using agree.length_eq.symm, ?_⟩
  · simpa only [bodyRows, List.mapM_map, Function.comp_def] using read
  · intro i source d hs hd
    exact agree.getElem? (x := (source, i)) (by simp [List.getElem?_zipIdx, hs]) hd

theorem rebuilt_block (hd : FunctionDomain f) (hE : EdgesAgree f edges)
    (hb : f.blocks[i]? = some source) (hdec : BlockDecodes f i source (insts, term, outgoing)) :
    (do
      let ps ← if i == 0 then pure [] else
        reversePhis ctx.raw (p.block (bodyBlock pre i)) (incomingEdges edges i)
      return ResolvedBlock.mk (ps ++ insts) term) =
        Except.ok (source.canonicalize f.header.retType) := by
  have hz : (source, i) ∈ f.blocks.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using hb)
  have ordered := (hd.phis source i hz).1
  by_cases hi : i = 0
  · subst i
    obtain ⟨entry, he, noPhi⟩ := hd.entry
    cases he.symm.trans hb
    have empty : phis source = [] := List.filter_eq_nil_iff.mpr fun x hx => by simp [noPhi x hx]
    change Except.ok (ResolvedBlock.mk insts term) = _
    exact congrArg Except.ok (block_eq ordered (ps := []) (by simp [empty]) hdec)
  · have types := (function_block_observation hr he hb).arguments
    have htypes : ((p.block (bodyBlock pre i)).getArgumentTypes! ctx.raw).toList =
        (phis source).filterMap (·.phiType.map lowerType) := by
      simp [types, block, hi, filterMap_phis]
    have read := reversePhis_ok hE hb htypes fun ty incoming hm => by
      obtain ⟨ha, counts⟩ := (hd.phis source i hz).2 ty incoming (List.mem_filter.mp hm).1
      refine ⟨ha, fun s => ?_⟩
      have count := counts s
      have predicates : (fun x : BlockId × ResolvedValue => decide (x.1 = s)) = (fun x => x.1 == s) :=
        funext fun x => Bool.eq_iff_iff.mpr (by simp)
      rw [predicates]
      cases hs : f.blocks[s]? <;>
        simpa [hs, List.count_eq_countP, List.countP_map, Function.comp_def] using count
    simpa [hi, read] using congrArg (Except.ok (ε := LoweringError))
      (block_eq ordered (ps := (phis source).map ResolvedInst.canonicalize) rfl hdec)

theorem rebuilt_blocks (hd : FunctionDomain f)
    {decoded : List (List ResolvedInst × ResolvedTerminator × List ReverseEdge)}
    (hlen : decoded.length = f.blocks.size)
    (hdec : ∀ (i : Nat) source d, f.blocks[i]? = some source → decoded[i]? = some d → BlockDecodes f i source d) :
    (((functionBlocks p pre f).zip decoded).zipIdx.mapM fun ((b, insts, term, _), i) => do
      let ps ← if i == 0 then pure [] else reversePhis ctx.raw b (incomingEdges (decoded.map (·.2.2)) i)
      return ResolvedBlock.mk (ps ++ insts) term) =
        Except.ok (f.blocks.toList.map (·.canonicalize f.header.retType)) := by
  have edges : EdgesAgree f (decoded.map (·.2.2)) := ⟨by simp [hlen], fun i es source hes hs => by
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ hes)
    exact (hdec i source d hs hd).2.2⟩
  apply mapM_eq_ok_of_getElem?
  · simp [functionBlocks, hlen]
  · intro i row rb hrow hrb
    simp only [List.getElem?_zipIdx, Nat.zero_add] at hrow
    obtain ⟨⟨b, insts, term, outgoing⟩, hpair, rfl⟩ := Option.map_eq_some_iff.mp hrow
    obtain ⟨hb, hdecoded⟩ := List.getElem?_zip_eq_some.mp hpair
    obtain ⟨source, hs, rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ hrb)
    have sourceAt : f.blocks[i]? = some source := by simpa using hs
    have pointer : b = p.block (bodyBlock pre i) := by
      simpa [functionBlocks, (Array.getElem?_eq_some_iff.mp sourceAt).1] using hb.symm
    subst b
    exact rebuilt_block hr he hd edges sourceAt (hdec i source _ sourceAt hdecoded)

end Veir.LLVMReadback
