import Experiment.LLVM.Source.Domain

/-! Source-only observations preserved by equivalence. No executable is changed. -/
namespace Veir.LLVMSource.NormalizedPhi
open LLVMParserProp NameResolutionSketch

def NormalizedPhis (f : ResolvedFunction) : Prop :=
  ∀ b ∈ f.blocks.toList, ∀ ty incoming, .phi ty incoming ∈ b.insts →
    incoming.map (fun p => (p.1, p.2.normalize ty)) = incoming

def NormalizedModulePhis (m : ResolvedModule) : Prop := ∀ f ∈ m.funcs, NormalizedPhis f

abbrev InstEq (a b : ResolvedInst) := a.normalizeLiterals.Equiv b.normalizeLiterals
abbrev BlockEq (ret : LLType) (a b : ResolvedBlock) :=
  ResolvesList InstEq a.insts b.insts ∧ a.terminator.normalizeLiterals ret = b.terminator.normalizeLiterals ret

variable {f g : ResolvedFunction}

theorem function_ret_eq (h : f.Equiv g) : f.header.retType = g.header.retType := by
  simpa only [ResolvedFunction.normalizeLiterals, ResolvedFunction.eraseLocalNames] using
    congrArg FuncHeader.retType h.1

theorem function_param_types (h : f.Equiv g) : f.header.params.map Param.ty = g.header.params.map Param.ty := by
  simpa only [ResolvedFunction.normalizeLiterals, ResolvedFunction.eraseLocalNames, List.map_map, Function.comp_def] using
    congrArg (fun hdr => hdr.params.map Param.ty) h.1

theorem function_blocks (h : f.Equiv g) : ResolvesList (BlockEq f.header.retType) f.blocks.toList g.blocks.toList := by
  have hh := h.2
  simp only [ResolvedFunction.normalizeLiterals, ResolvedFunction.eraseLocalNames, Array.toList_map,
    ResolvesList.map_left_iff, ResolvesList.map_right_iff, ResolvedBlock.Equiv] at hh
  simpa only [← function_ret_eq h, BlockEq, InstEq,
    ResolvesList.map_left_iff, ResolvesList.map_right_iff] using hh

theorem function_size (h : f.Equiv g) : f.blocks.size = g.blocks.size := by simpa using (function_blocks h).length_eq

theorem function_get {i : Nat} (h : f.Equiv g) (hf : f.blocks[i]? = some b) :
    ∃ c, g.blocks[i]? = some c ∧ BlockEq f.header.retType b c := by
  obtain ⟨hi, _⟩ := Array.getElem?_eq_some_iff.mp hf
  have hg : i < g.blocks.size := function_size h ▸ hi
  exact ⟨g.blocks[i], Array.getElem?_eq_getElem hg,
    (function_blocks h).getElem? (by simpa using hf) (by simp [hg])⟩

theorem inst_phiType (h : InstEq a b) : a.phiType = b.phiType := by
  cases a <;> cases b <;> simp_all [InstEq, ResolvedInst.normalizeLiterals, ResolvedInst.Equiv, ResolvedInst.phiType]

theorem successors_eq {a b : ResolvedTerminator} (h : a.normalizeLiterals ret = b.normalizeLiterals ret) : a.successors = b.successors := by
  have same (t : ResolvedTerminator) : (t.normalizeLiterals ret).successors = t.successors := by cases t <;> rfl
  simpa only [same] using congrArg ResolvedTerminator.successors h

theorem value_valid_normalize : ValidResolvedValue np ni (v.normalize ty) ↔ ValidResolvedValue np ni v := by
  cases v <;> cases ty <;> rfl

theorem inst_valid_normalize : ValidResolvedInst np ni nb a.normalizeLiterals ↔ ValidResolvedInst np ni nb a := by
  cases a with
  | bin b => cases b; simp only [ResolvedInst.normalizeLiterals, ValidResolvedInst, value_valid_normalize]
  | phi ty incoming =>
    simp only [ResolvedInst.normalizeLiterals, ValidResolvedInst, List.mem_map, forall_exists_index, and_imp]
    constructor
    · intro h p hp; exact ⟨(h _ p hp rfl).1, value_valid_normalize.mp (h _ p hp rfl).2⟩
    · rintro h _ p hp rfl; exact ⟨(h p hp).1, value_valid_normalize.mpr (h p hp).2⟩

theorem instEquiv_valid (h : a.Equiv b) (hv : ValidResolvedInst np ni nb b) : ValidResolvedInst np ni nb a := by
  cases a <;> cases b <;> simp_all [ResolvedInst.Equiv]
  exact fun p hp => hv p (h.2.mem_iff.mp hp)

theorem inst_valid (h : InstEq a b) (hv : ValidResolvedInst np ni nb b) : ValidResolvedInst np ni nb a :=
  inst_valid_normalize.mp (instEquiv_valid h (inst_valid_normalize.mpr hv))

theorem term_valid_normalize :
    ValidResolvedTerminator np ni nb (t.normalizeLiterals ret) ↔ ValidResolvedTerminator np ni nb t := by
  cases t <;> simp only [ResolvedTerminator.normalizeLiterals, ValidResolvedTerminator, value_valid_normalize]

theorem function_valid (h : f.Equiv g) (hv : ValidResolvedFunction g) : ValidResolvedFunction f := by
  have hp : f.header.params.length = g.header.params.length := by simpa using congrArg List.length (function_param_types h)
  have hi : (f.blocks.toList.flatMap (·.insts)).length = (g.blocks.toList.flatMap (·.insts)).length := by
    simp only [List.length_flatMap, (function_blocks h).map_eq (fun _ _ hb => hb.1.length_eq)]
  intro b hb
  obtain ⟨c, hc, hbc⟩ := (function_blocks h).mem_left hb
  rw [hp, hi, function_size h]
  refine ⟨fun i hi => ?_, term_valid_normalize.mp (hbc.2 ▸ term_valid_normalize.mpr (hv c hc).2)⟩
  obtain ⟨j, hj, hij⟩ := hbc.1.mem_left hi
  exact inst_valid hij ((hv c hc).1 j hj)

def resultType : ResolvedInst → LLType
  | .bin (.bin _ ty _ _) => ty
  | .phi ty _ => ty

theorem inst_resultType (h : InstEq a b) : resultType a = resultType b := by
  cases a with
  | phi => cases b <;> simp_all [InstEq, ResolvedInst.normalizeLiterals, ResolvedInst.Equiv, resultType]
  | bin a => cases a; cases b with
    | phi => simp [InstEq, ResolvedInst.normalizeLiterals, ResolvedInst.Equiv] at h
    | bin b => cases b; simp_all [InstEq, ResolvedInst.normalizeLiterals, ResolvedInst.Equiv, resultType]

theorem valueType_eq {id : ValueId} (h : f.Equiv g) : f.valueType id = g.valueType id := by
  have hi := (function_blocks h).map_eq (fun _ _ hb => hb.1.map_eq (fun _ _ hi => inst_resultType hi))
  have insts : (f.blocks.toList.flatMap (·.insts)).map resultType = (g.blocks.toList.flatMap (·.insts)).map resultType := by
    simpa only [List.map_flatMap, List.flatMap_def, List.map_flatten, List.map_map, Function.comp_def] using congrArg List.flatten hi
  cases id with
  | param i => simpa only [ResolvedFunction.valueType, ← List.getElem?_map] using congrArg (fun xs => xs[i]?) (function_param_types h)
  | inst i =>
    have types (fn : ResolvedFunction) : fn.valueType (.inst i) =
        ((fn.blocks.toList.flatMap (·.insts))[i]?).map resultType := by
      unfold ResolvedFunction.valueType
      congr 1
    rw [types, types, ← List.getElem?_map, ← List.getElem?_map]
    exact congrArg (fun xs => xs[i]?) insts

theorem hasType_eq (h : f.Equiv g) (hv : a.normalize ty = b.normalize ty) : f.HasType ty a ↔ g.HasType ty b := by
  cases a <;> cases b <;> cases ty <;> simp_all [ResolvedValue.normalize, ResolvedFunction.HasType, valueType_eq h]

end Veir.LLVMSource.NormalizedPhi
