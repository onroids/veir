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
  obtain ⟨insts, instRead, instAgree⟩ := instructions_read hr he hd
    (hd.references source (LLVMSource.mem_of_get hb)).1 atBlock.left
  obtain ⟨before, last, layout, skip, decoded, termRead, termAgree⟩ := terminator_read hr he hd hb (by
    simpa only [Nat.zero_add, ← finish] using atBlock.right)
  rw [← slicePointers_placed]
  simp only [block, slicePointers_append, Nat.zero_add, ← finish]
  rw [layout, ← List.append_assoc]
  refine ⟨(insts, decoded), ?_, instAgree, termAgree⟩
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
    ∃ rb, (do
      let ps ← if i == 0 then pure [] else
        reversePhis ctx.raw (p.block (bodyBlock pre i)) (incomingEdges edges i)
      return ResolvedBlock.mk (ps ++ insts) term) = Except.ok rb ∧ LLVMSource.Equivalence.BlockEq f.header.retType rb source := by
  have hz : (source, i) ∈ f.blocks.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using hb)
  have ordered := (hd.phis source i hz).1
  by_cases hi : i = 0
  · subst i
    obtain ⟨entry, he, noPhi⟩ := hd.entry
    cases he.symm.trans hb
    have empty : phis source = [] := List.filter_eq_nil_iff.mpr fun x hx => by simp [noPhi x hx]
    exact ⟨_, rfl, block_equiv ordered (by rw [empty]; exact .nil) hdec⟩
  · have types := (function_block_observation hr he hb).arguments
    have htypes : ((p.block (bodyBlock pre i)).getArgumentTypes! ctx.raw).toList =
        (phis source).filterMap (·.phiType.map lowerType) := by
      simp [types, block, hi, filterMap_phis]
    obtain ⟨ps, read, agree⟩ := reversePhis_ok hE hb htypes fun ty incoming hm => by
      obtain ⟨ha, counts⟩ := (hd.phis source i hz).2 ty incoming (List.mem_filter.mp hm).1
      refine ⟨ha, fun s => ?_⟩
      have count := counts s
      have predicates : (fun x : BlockId × ResolvedValue => decide (x.1 = s)) = (fun x => x.1 == s) :=
        funext fun x => Bool.eq_iff_iff.mpr (by simp)
      rw [predicates]
      cases hs : f.blocks[s]? <;>
        simpa [hs, List.count_eq_countP, List.countP_map, Function.comp_def] using count
    exact ⟨_, by simp [hi, read], block_equiv ordered agree hdec⟩

theorem rebuilt_blocks (hd : FunctionDomain f)
    {decoded : List (List ResolvedInst × ResolvedTerminator × List ReverseEdge)}
    (hlen : decoded.length = f.blocks.size)
    (hdec : ∀ (i : Nat) source d, f.blocks[i]? = some source → decoded[i]? = some d → BlockDecodes f i source d) :
    ∃ blocks, (((functionBlocks p pre f).zip decoded).zipIdx.mapM fun ((b, insts, term, _), i) => do
      let ps ← if i == 0 then pure [] else reversePhis ctx.raw b (incomingEdges (decoded.map (·.2.2)) i)
      return ResolvedBlock.mk (ps ++ insts) term) = Except.ok blocks ∧ blocks.length = f.blocks.size ∧
      ∀ (i : Nat) rb source, blocks[i]? = some rb → f.blocks[i]? = some source → LLVMSource.Equivalence.BlockEq f.header.retType rb source := by
  have edges : EdgesAgree f (decoded.map (·.2.2)) := ⟨by simp [hlen], fun i es source hes hs => by
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ hes)
    exact (hdec i source d hs hd).2.2⟩
  refine ResolvesList.mapM_ok' (fun (row : (BlockPtr × List ResolvedInst × ResolvedTerminator × List ReverseEdge) × Nat) rb =>
      ∀ source, f.blocks[row.2]? = some source → LLVMSource.Equivalence.BlockEq f.header.retType rb source) (fun row hm => ?_) fun blocks agree => ?_
  · obtain ⟨⟨b, insts, term, outgoing⟩, i⟩ := row
    obtain ⟨hb, hdecoded⟩ := List.getElem?_zip_eq_some.mp (List.mk_mem_zipIdx_iff_getElem?.mp hm)
    obtain ⟨source, hs⟩ : ∃ source, f.blocks[i]? = some source :=
      Option.isSome_iff_exists.mp (by simp [← hlen, (List.getElem?_eq_some_iff.mp hdecoded).1])
    have pointer : b = p.block (bodyBlock pre i) := by
      simpa [functionBlocks, (Array.getElem?_eq_some_iff.mp hs).1] using hb.symm
    subst b
    obtain ⟨rb, read, same⟩ := rebuilt_block hr he hd edges hs (hdec i source _ hs hdecoded)
    exact ⟨rb, read, fun source' hs' => by cases hs.symm.trans hs'; exact same⟩
  · refine ⟨by simp [← agree.length_eq, functionBlocks, hlen], ?_⟩
    intro i rb source hrb hs
    have sourceBound := (Array.getElem?_eq_some_iff.mp hs).1
    have pair : ((functionBlocks p pre f).zip decoded).zipIdx[i]? =
        some ((p.block (bodyBlock pre i), decoded[i]'(hlen ▸ sourceBound)), i) := by
      simp [functionBlocks, sourceBound, hlen]
    exact agree.getElem? pair hrb source hs

end Veir.LLVMReadback
