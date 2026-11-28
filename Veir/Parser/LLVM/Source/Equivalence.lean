import Veir.Parser.LLVM.Source.Domain
import Veir.Parser.LLVM.Source.Attributes

/-! Exact source equivalence: local names and phi-input permutation. -/
namespace Veir.LLVMSource.Equivalence
open LLVMParserProp NameResolutionSketch LLVMSource

variable {f g : ResolvedFunction}

theorem function_ret_eq (h : f.Equiv g) : f.header.retType = g.header.retType := by
  simpa only [ResolvedFunction.eraseLocalNames] using congrArg FuncHeader.retType h.1

theorem function_param_types (h : f.Equiv g) :
    f.header.params.map Param.ty = g.header.params.map Param.ty := by
  simpa only [ResolvedFunction.eraseLocalNames, List.map_map, Function.comp_def] using
    congrArg (fun hdr => hdr.params.map Param.ty) h.1

theorem function_size (h : f.Equiv g) : f.blocks.size = g.blocks.size := by
  simpa using h.2.length_eq

theorem function_get {i : Nat} (h : f.Equiv g) (hf : f.blocks[i]? = some b) :
    ∃ c, g.blocks[i]? = some c ∧ b.Equiv c := by
  obtain ⟨hi, _⟩ := Array.getElem?_eq_some_iff.mp hf
  have hg : i < g.blocks.size := function_size h ▸ hi
  exact ⟨g.blocks[i], Array.getElem?_eq_getElem hg,
    h.2.getElem? (by simpa using hf) (by simp [hg])⟩

theorem inst_phiType {a b : ResolvedInst} (h : a.Equiv b) : a.phiType = b.phiType := by
  cases a <;> cases b <;> simp_all [ResolvedInst.Equiv, ResolvedInst.phiType]

theorem inst_valid {a b : ResolvedInst} (h : a.Equiv b) (hv : ValidResolvedInst np ni nb b) :
    ValidResolvedInst np ni nb a := by
  cases a <;> cases b <;> simp_all [ResolvedInst.Equiv]
  exact fun p hp => hv p (h.2.mem_iff.mp hp)

theorem function_valid (h : f.Equiv g) (hv : ValidResolvedFunction g) :
    ValidResolvedFunction f := by
  have hp : f.header.params.length = g.header.params.length := by
    simpa using congrArg List.length (function_param_types h)
  have hi : (f.blocks.toList.flatMap (·.insts)).length = (g.blocks.toList.flatMap (·.insts)).length := by
    simp only [List.length_flatMap, h.2.map_eq (fun _ _ hb => hb.1.length_eq)]
  intro b hb
  obtain ⟨c, hc, hbc⟩ := h.2.mem_left hb
  rw [hp, hi, function_size h]
  refine ⟨fun i hi => ?_, hbc.2 ▸ (hv c hc).2⟩
  obtain ⟨j, hj, hij⟩ := hbc.1.mem_left hi
  exact inst_valid hij ((hv c hc).1 j hj)

theorem instructionType_eq {a b : ResolvedInst} (h : a.Equiv b) : instructionType a = instructionType b := by
  cases a <;> cases b <;> simp_all [ResolvedInst.Equiv, instructionType]

theorem valueType_eq {id : ValueId} (h : f.Equiv g) : f.valueType id = g.valueType id := by
  have hi := h.2.map_eq (fun _ _ hb => hb.1.map_eq (fun _ _ hi => instructionType_eq hi))
  have insts : (f.blocks.toList.flatMap (·.insts)).map instructionType =
      (g.blocks.toList.flatMap (·.insts)).map instructionType := by
    simpa only [List.map_flatMap, List.flatMap_def, List.map_flatten, List.map_map, Function.comp_def] using congrArg List.flatten hi
  cases id with
  | param i => simpa only [ResolvedFunction.valueType, ← List.getElem?_map] using congrArg (fun xs => xs[i]?) (function_param_types h)
  | inst i =>
    have types (fn : ResolvedFunction) : fn.valueType (.inst i) =
        ((fn.blocks.toList.flatMap (·.insts))[i]?).map instructionType := by
      unfold ResolvedFunction.valueType
      congr 1
    rw [types, types, ← List.getElem?_map, ← List.getElem?_map]
    exact congrArg (fun xs => xs[i]?) insts

theorem hasType_eq (h : f.Equiv g) (v : ResolvedValue) : f.HasType ty v ↔ g.HasType ty v := by
  cases v <;> simp [ResolvedFunction.HasType, valueType_eq h]

theorem predEdges_transport (h : f.Equiv g) (hp : xs.Perm ys)
    (hg : HasPredEdges g dst ys) : HasPredEdges f dst xs := by
  intro src
  rw [hp.count_eq, hg src]
  cases hf : f.blocks[src]? with
  | none =>
    have hn : g.blocks[src]? = none := Array.getElem?_eq_none_iff.mpr (by
      rw [← function_size h]; exact Array.getElem?_eq_none_iff.mp hf)
    simp [hn]
  | some b =>
    obtain ⟨c, hc, hbc⟩ := function_get h hf
    simp [hc, hbc.2]

theorem phiTypes_transport (h : f.Equiv g) (hg : PhiTypes g) : PhiTypes f := by
  intro b hb i hi
  obtain ⟨c, hc, hbc⟩ := h.2.mem_left hb
  obtain ⟨j, hj, hij⟩ := hbc.1.mem_left hi
  cases i with
  | bin => trivial
  | phi ty xs =>
    cases j with
    | bin => simp [ResolvedInst.Equiv] at hij
    | phi ty' ys =>
      obtain ⟨rfl, hp⟩ := hij
      intro edge he
      exact (hasType_eq h edge.2).mpr (hg c hc _ hj edge (hp.mem_iff.mp he))

theorem conditionTypes_transport (h : f.Equiv g) (hg : ConditionTypes g) : ConditionTypes f := by
  intro b hb
  obtain ⟨c, hc, hbc⟩ := h.2.mem_left hb
  rw [show b.terminator = c.terminator from hbc.2]
  have typed := hg c hc
  cases hc : c.terminator <;> simp_all [ConditionTyped, hasType_eq h]

/-- Domain transport needs no literal normal-form side condition for this relation. -/
theorem functionDomain_transport (hf : FunctionDomain f) (he : g.Equiv f) : FunctionDomain g := by
  refine ⟨function_valid he hf.references, ?_, ?_, ?_,
    phiTypes_iff.mp (phiTypes_transport he (phiTypes_iff.mpr hf.phiTypes)),
    conditionTypes_iff.mp (conditionTypes_transport he (conditionTypes_iff.mpr hf.conditionTypes))⟩
  · obtain ⟨entry, hent, hno⟩ := hf.entry
    have bound : 0 < g.blocks.size := by rw [function_size he]; exact (Array.getElem?_eq_some_iff.mp hent).1
    have hget : g.blocks[0]? = some g.blocks[0] := Array.getElem?_eq_getElem bound
    have paired : g.blocks[0].Equiv entry := he.2.getElem? (i := 0) (by simp) (by simpa using hent)
    refine ⟨_, hget, fun i hi => ?_⟩
    obtain ⟨j, hj, hij⟩ := paired.1.mem_left hi
    exact (inst_phiType hij).trans (hno j hj)
  · intro b hb dst hd
    obtain ⟨c, hc, hbc⟩ := he.2.mem_left hb
    rw [show b.terminator = c.terminator from hbc.2] at hd
    simpa only [function_size he] using hf.successors c hc dst hd
  · intro b id hb
    have hget : g.blocks[id]? = some b := by simpa using List.mk_mem_zipIdx_iff_getElem?.mp hb
    obtain ⟨c, hc, hbc⟩ := function_get he hget
    obtain ⟨ordered, phis⟩ := hf.phis c id (List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using hc))
    have tags := hbc.1.map_eq (fun _ _ hi => inst_phiType hi)
    refine ⟨?_, fun ty xs hi => ?_⟩
    · have mapped : (c.insts.map ResolvedInst.phiType).Pairwise (fun a b => b ≠ none → a ≠ none) := by
        simpa only [List.pairwise_map] using ordered
      rw [← tags] at mapped
      simpa only [List.pairwise_map] using mapped
    · obtain ⟨j, hj, hij⟩ := hbc.1.mem_left hi
      cases j with
      | bin => simp [ResolvedInst.Equiv] at hij
      | phi ty' ys =>
        obtain ⟨rfl, hp⟩ := hij
        obtain ⟨agree, edges⟩ := phis _ _ hj
        exact ⟨fun x hx y hy he => agree x (hp.mem_iff.mp hx) y (hp.mem_iff.mp hy) he,
          predEdges_transport he (hp.map Prod.fst) edges⟩

theorem function_name_eq (h : f.Equiv g) : f.header.name = g.header.name := by
  simpa only [ResolvedFunction.eraseLocalNames] using congrArg FuncHeader.name h.1

theorem instEquiv_trans {a b c : ResolvedInst} (h : a.Equiv b) (h' : b.Equiv c) : a.Equiv c := by
  cases a with
  | bin a =>
    cases b with
    | bin b =>
      have he : a = b := by simpa only [ResolvedInst.Equiv, ResolvedInst.bin.injEq] using h
      cases he
      exact h'
    | phi => simp only [ResolvedInst.Equiv] at h; cases h
  | phi ty xs =>
    cases b with
    | bin => simp only [ResolvedInst.Equiv] at h; cases h
    | phi ty' ys =>
      cases c with
      | bin => simp only [ResolvedInst.Equiv] at h'; cases h'
      | phi ty'' zs => exact ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem functionEquiv_trans {f g k : ResolvedFunction} (h : f.Equiv g) (h' : g.Equiv k) : f.Equiv k := by
  refine ⟨h.1.trans h'.1, ResolvesList.trans h.2 h'.2 fun _ _ _ hb hc => ?_⟩
  exact ⟨ResolvesList.trans hb.1 hc.1 fun _ _ _ hi hj => instEquiv_trans hi hj, hb.2.trans hc.2⟩

theorem moduleEquiv_trans {m n p : ResolvedModule} (h : m.Equiv n) (h' : n.Equiv p) : m.Equiv p :=
  ResolvesList.trans h h' fun _ _ _ hf hg => functionEquiv_trans hf hg

/-- Permuting phi inputs preserves their canonical literal values. -/
theorem inst_normalized {a b : ResolvedInst} (h : a.Equiv b) (hb : b.normalizeLiterals = b) : a.normalizeLiterals = a := by
  cases a <;> cases b <;> simp_all only [ResolvedInst.Equiv, reduceCtorEq]
  rename_i ty xs ty' ys
  obtain ⟨rfl, hp⟩ := h
  simp only [ResolvedInst.normalizeLiterals, ResolvedInst.phi.injEq, true_and, List.map_eq_self_iff] at hb ⊢
  exact fun p hp' => hb p (hp.mem_iff.mp hp')

theorem block_normalized {a b : ResolvedBlock} (h : a.Equiv b) (hb : b.normalizeLiterals ret = b) : a.normalizeLiterals ret = a := by
  have hi := congrArg ResolvedBlock.insts hb
  have ht := congrArg ResolvedBlock.terminator hb
  have insts : a.insts.map ResolvedInst.normalizeLiterals = a.insts := by
    apply List.map_eq_self_iff.mpr
    intro i hi'
    obtain ⟨j, hj, hij⟩ := h.1.mem_left hi'
    exact inst_normalized hij ((List.map_eq_self_iff.mp hi) j hj)
  have term : a.terminator.normalizeLiterals ret = a.terminator := by rw [h.2]; exact ht
  cases a
  simp only [ResolvedBlock.normalizeLiterals, insts, term]

theorem function_normalized (h : f.Equiv g) (hg : g.normalizeLiterals = g) : f.normalizeLiterals = f := by
  have blocks := congrArg (fun f : ResolvedFunction => f.blocks.toList) hg
  have targets : ∀ b ∈ g.blocks.toList, b.normalizeLiterals g.header.retType = b := by
    simpa only [ResolvedFunction.normalizeLiterals, Array.toList_map, List.map_eq_self_iff] using blocks
  have source : f.blocks.map (·.normalizeLiterals f.header.retType) = f.blocks := by
    apply Array.ext'
    simp only [Array.toList_map, List.map_eq_self_iff]
    intro b hb
    obtain ⟨c, hc, hbc⟩ := h.2.mem_left hb
    rw [function_ret_eq h]
    exact block_normalized hbc (targets c hc)
  cases f
  exact congrArg (ResolvedFunction.mk _) source

theorem module_normalized {m n : ResolvedModule} (h : m.Equiv n) (hn : n.normalizeLiterals = n) : m.normalizeLiterals = m := by
  have targets := List.map_eq_self_iff.mp (congrArg ResolvedModule.funcs hn)
  have functions : m.funcs.map ResolvedFunction.normalizeLiterals = m.funcs := by
    apply List.map_eq_self_iff.mpr
    intro f hf
    obtain ⟨g, hg, hfg⟩ := h.mem_left hf
    exact function_normalized hfg (targets g hg)
  cases m
  exact congrArg ResolvedModule.mk functions

theorem moduleDomain_transport (hm : ModuleDomain m) (he : n.Equiv m) : ModuleDomain n := by
  refine ⟨module_normalized he hm.canonical, fun f hf => ?_⟩
  obtain ⟨g, hg, hfg⟩ := he.mem_left hf
  exact functionDomain_transport (hm.functions g hg) hfg

#print axioms moduleDomain_transport
end Veir.LLVMSource.Equivalence
