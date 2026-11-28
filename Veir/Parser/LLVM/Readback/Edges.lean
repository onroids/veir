import Veir.Parser.LLVM.Readback.Instructions
import Veir.Parser.LLVM.Inputs

namespace Veir.LLVMReadback
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend Skeleton
attribute [local simp] ok_bind map_ok pure_eq_ok

abbrev functionBlockIds (p : Placement) (pre : OpPath) (f : ResolvedFunction) :=
  Std.HashMap.ofList (functionBlocks p pre f).zipIdx

theorem operands_refs_length (defs : Array ValueRef) (b : BlockPath)
    (inputs : List (LLType × ResolvedValue)) (next : Nat) :
    (operands defs b inputs next).2.1.length = inputs.length := by
  induction inputs generalizing next with
  | nil => rfl
  | cons input rest ih => obtain ⟨ty, value⟩ := input; simpa [operands] using ih (next + literalOpCount value)

theorem selected_phis (h : selectPhiInputs src insts = some inputs) :
    ResolvesList (PhiArg src) (phis ⟨insts, term⟩) (inputs.map fun tv => storedValue tv.1 tv.2) ∧
      inputs.map (lowerType ∘ Prod.fst) = insts.filterMap (·.phiType.map lowerType) := by
  induction insts generalizing inputs with
  | nil => cases h; exact ⟨.nil, rfl⟩
  | cons inst rest ih =>
    cases inst with
    | bin => simpa [phis, ResolvedInst.phiType] using ih h
    | phi ty incoming =>
      obtain ⟨value, hv, tail, ht, rfl⟩ := by
        simpa [selectPhiInputs, Option.bind_eq_some_iff] using h
      obtain ⟨hr, htypes⟩ := ih ht
      have hm : (src, value) ∈ incoming := by
        obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp hv
        simp
      exact ⟨.cons ⟨value, hm, storedValue_decodes _ _⟩ hr, by simp [htypes, ResolvedInst.phiType]⟩

theorem edge_selection (hd : FunctionDomain f) (hb : f.blocks[src]? = some source)
    (hs : dst ∈ source.terminator.successors) :
    ∃ target, f.blocks[dst]? = some target ∧ dst ≠ 0 ∧
      selectPhiInputs src target.insts = some (edgeInputs f src dst) := by
  obtain ⟨hne, hbound⟩ := hd.successors source (LLVMSource.mem_of_get hb) dst hs
  have ht : f.blocks[dst]? = some f.blocks[dst] := Array.getElem?_eq_getElem hbound
  have hz := List.mk_mem_zipIdx_iff_getElem?.mpr (by simp : f.blocks.toList[dst]? = some f.blocks[dst])
  obtain ⟨inputs, hi⟩ := selectPhiInputs_exists (fun ty incoming hm =>
    HasPredEdges.phiInput ((hd.phis _ dst hz).2 ty incoming hm).2 hb hs)
  exact ⟨_, ht, hne, by simp [edgeInputs, ht, hi]⟩

variable {ctx : WfIRContext OpCode} {p : Placement} {whole : Op} {pre : OpPath} {f : ResolvedFunction}
  (hr : p.Realizes ctx whole) (he : whole.at pre = some (rebase pre (function f)))
include hr he

theorem block_id (hb : f.blocks[i]? = some source) :
    (functionBlockIds p pre f)[p.block (bodyBlock pre i)]? = some i := by
  have unique := functionBlocks_nodup hr he
  apply Std.HashMap.getElem?_ofList_of_mem (k := p.block (bodyBlock pre i)) (by simp)
  · have h : ((functionBlocks p pre f).zipIdx.map Prod.fst).Nodup := by simpa using unique
    have pairs := List.pairwise_map.mp h
    simpa using pairs
  · apply List.mk_mem_zipIdx_iff_getElem?.mpr
    simp [functionBlocks, (Array.getElem?_eq_some_iff.mp hb).1]

theorem operands_read (hd : FunctionDomain f)
    (hv : ∀ input ∈ inputs, ValidResolvedValue f.header.params.length (NumInsts f) input.2)
    (hl : OpsAt (function f) b next (operands (definitionLocations f) b inputs next).2.2) :
    ((operands (definitionLocations f) b inputs next).2.1.map
      (fun v => p.value (v.prefixed pre))).mapM (functionValue ctx p pre f) =
        .ok (inputs.map fun tv => storedValue tv.1 tv.2) ∧
    (slicePointers p pre b next (operands (definitionLocations f) b inputs next).2.2).filterMapM
      (reverseInst ctx.raw (functionValue ctx p pre f)) = .ok [] := by
  induction inputs generalizing next with
  | nil => exact ⟨rfl, rfl⟩
  | cons input rest ih =>
    obtain ⟨ty, value⟩ := input
    have hvalue := operand_read hr he hd (hv _ List.mem_cons_self) hl.left
    obtain ⟨hrest, hskip⟩ := ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))
      (by simpa only [Array.length_toList, literalOps_size] using hl.right)
    refine ⟨by simp only [operands, List.map_cons, List.mapM_cons, hvalue, ok_bind, hrest]; rfl, ?_⟩
    simp only [operands, slicePointers_append, Array.length_toList, literalOps_size]
    exact filterMapM_append_ok (literals_skipped hr he hl.left) hskip

theorem edge_read (hd : FunctionDomain f) (hb : f.blocks[src]? = some source)
    (hs : dst ∈ source.terminator.successors)
    (hl : OpsAt (function f) (bodyBlock [] src) next
      (operands (definitionLocations f) (bodyBlock [] src) (edgeInputs f src dst) next).2.2) :
    let emitted := operands (definitionLocations f) (bodyBlock [] src) (edgeInputs f src dst) next
    ∃ edge, reverseEdge ctx.raw (functionBlockIds p pre f) (functionValue ctx p pre f)
      (p.block (bodyBlock pre dst)) (emitted.2.1.map fun v => p.value (v.prefixed pre)) = .ok edge ∧
      edge.1 = dst ∧ EdgeArgs f src edge ∧
      emitted.2.1.length = ((p.block (bodyBlock pre dst)).getArguments! ctx.raw).size := by
  obtain ⟨target, ht, hne, selected⟩ := edge_selection hd hb hs
  obtain ⟨hvals, _⟩ := operands_read hr he hd (fun input hm => (edgeInputs_valid hd hb hs).2 input hm |>.1) hl
  obtain ⟨hphis, htypes⟩ := selected_phis (term := target.terminator) selected
  have count : (operands (definitionLocations f) (bodyBlock [] src) (edgeInputs f src dst) next).2.1.length =
      ((p.block (bodyBlock pre dst)).getArguments! ctx.raw).size := by
    rw [operands_refs_length]
    change _ = (((p.block (bodyBlock pre dst)).getArguments! ctx.raw).toList).length
    rw [arguments_of_types (function_block_observation hr he ht).arguments]
    simpa [block, hne] using congrArg List.length htypes
  refine ⟨(dst, ((edgeInputs f src dst).map fun tv => storedValue tv.1 tv.2).toArray), ?_, rfl,
    ⟨target, ht, by simpa using hphis⟩, count⟩
  simp [reverseEdge, block_id hr he ht, hne, ← count, hvals]

end Veir.LLVMReadback
