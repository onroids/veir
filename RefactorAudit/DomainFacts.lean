import Veir.Parser.LLVMParser
import Veir.Parser.LoweringReverse

/- Small reusable proof-boundary facts. No change to executable definitions or maintained source. -/
namespace RoundTripDomain
open Veir Veir.LLVMParserProp Veir.NameResolutionSketch Veir.LLVMLowering

/-- The only names kept by unresolution are global function names. -/
def PrintableNames (m : ResolvedModule) : Prop :=
  ∀ f ∈ m.funcs, bareName f.header.name

/-- Proof-domain proposal: an exact lowered graph with printable global names. -/
def PrintableLowered (ctx : WfIRContext OpCode) (root : OperationPtr) : Prop :=
  ∃ m, LowersModule ctx m root ∧ PrintableNames m

theorem reverseModule_of_spec (h : LowersModule ctx m root) :
    ∃ m', reverseModule ctx root = .ok m' ∧ m'.Equiv m :=
  reverseModule_of_lowers h fun _ _ hf => Reverse.reverseFunction_of_lowers hf

theorem function_name_eq {f g : ResolvedFunction} (h : f.Equiv g) : f.header.name = g.header.name := by
  simpa only [ResolvedFunction.normalizeLiterals, ResolvedFunction.eraseLocalNames] using
    congrArg FuncHeader.name h.1

theorem printableNames_of_equiv (h : m.Equiv n) (hn : PrintableNames n) : PrintableNames m := by
  intro f hf
  obtain ⟨g, hg, he⟩ := ResolvesList.mem_left h hf
  rw [function_name_eq he]
  exact hn g hg

theorem resolve_round_trip_of_refs (m : ResolvedModule)
    (hv : ∀ f ∈ m.funcs, ValidResolvedFunction f) :
    ∃ m', resolveModule (unresolveModule m) = some m' ∧ m'.Equiv m := by
  obtain ⟨fs⟩ := m
  simp only [unresolveModule, resolveModule_iff, ResolvesModule, ResolvedModule.Equiv]
  induction fs with
  | nil => exact ⟨⟨[]⟩, .nil, .nil⟩
  | cons f fs ih =>
    obtain ⟨g, hg, he⟩ := resolveFunction_round_trip f (hv f (by simp))
    obtain ⟨m', hr, hm⟩ := ih (fun x hx => hv x (by simp [hx]))
    exact ⟨⟨g :: m'.funcs⟩, .cons ((resolveFunction_iff _ _).mp hg) hr, .cons he.equiv hm⟩

theorem phi_agree_map (h : PhiInputsAgree xs) (F : ResolvedValue → ResolvedValue) :
    PhiInputsAgree (xs.map fun p => (p.1, F p.2)) := by
  rintro _ hx _ hy he
  obtain ⟨x, hxin, rfl⟩ := List.mem_map.mp hx
  obtain ⟨y, hyin, rfl⟩ := List.mem_map.mp hy
  exact congrArg F (h x hxin y hyin he)

theorem phi_agree_perm (h : PhiInputsAgree xs) (hp : xs.Perm ys) : PhiInputsAgree ys := by
  intro x hx y hy he
  exact h x (hp.mem_iff.mpr hx) y (hp.mem_iff.mpr hy) he

/-- A normalized target repairs the direction invalidated by arbitrary raw literal spellings. -/
theorem phi_agree_normalized_target (h : PhiInputsAgree xs)
    (hp : (Reverse.normIncoming ty xs).Perm (Reverse.normIncoming ty ys))
    (hn : Reverse.normIncoming ty ys = ys) : PhiInputsAgree ys := by
  rw [← hn]
  exact phi_agree_perm (phi_agree_map h (·.normalize ty)) hp

theorem normalize_phi_idempotent (inst : ResolvedInst) :
    inst.normalizePhiLiterals.normalizePhiLiterals = inst.normalizePhiLiterals := by
  cases inst <;> simp [ResolvedInst.normalizePhiLiterals, List.map_map,
    Function.comp_def, ResolvedValue.normalize_idem]

/-- Attribute materialization is unchanged when a signless literal is normalized. -/
theorem integerAttr_normalize (w : Nat) (n : Int) :
    IntegerAttr.ofInt (BitVec.ofInt w n).toInt (.signless w) = IntegerAttr.ofInt n (.signless w) := by
  simp only [IntegerAttr.ofInt, IntegerAttr.normalizeValue]
  split <;> simp only [IntegerType.signless, BitVec.ofInt_toInt]

/-- Operand tiles depend only on the bit pattern, without changing their operation list. -/
theorem operandTile_normalize (h : OperandTile ctx values ty v ptr ops) :
    OperandTile ctx values ty (v.normalize ty) ptr ops := by
  cases ty with
  | int w =>
    cases v with
    | ref id => exact h
    | intConst n =>
      obtain ⟨c, hc, hp, hm⟩ := h
      refine ⟨c, hc, hp, ?_⟩
      change MatchesOp ctx c Llvm.mlir__constant #[lowerType (.int w)] #[] #[]
        (LLVMConstantProperties.mk (.integer (IntegerAttr.ofInt (BitVec.ofInt w n).toInt (.signless w))))
      rw [integerAttr_normalize]
      exact hm

theorem operandTile_normalize_iff :
    OperandTile ctx values ty (v.normalize ty) ptr ops ↔ OperandTile ctx values ty v ptr ops := by
  cases ty with
  | int w =>
    cases v with
    | ref id => rfl
    | intConst n =>
      simp only [ResolvedValue.normalize, OperandTile, integerAttr_normalize]

theorem operandTile_of_eq (he : v.normalize ty = v'.normalize ty)
    (h : OperandTile ctx values ty v ptr ops) : OperandTile ctx values ty v' ptr ops := by
  apply operandTile_normalize_iff.mp
  rw [← he]
  exact operandTile_normalize h

abbrev InstEq (a b : ResolvedInst) : Prop := a.normalizeLiterals.Equiv b.normalizeLiterals
abbrev TermEq (ret : LLType) (a b : ResolvedTerminator) : Prop :=
  a.normalizeLiterals ret = b.normalizeLiterals ret
abbrev BlockEq (ret : LLType) (a b : ResolvedBlock) : Prop :=
  ResolvesList InstEq a.insts b.insts ∧ TermEq ret a.terminator b.terminator

theorem instEquiv_symm {a b : ResolvedInst} (h : a.Equiv b) : b.Equiv a := by
  cases a <;> cases b <;> simp_all [ResolvedInst.Equiv]
  exact h.2.symm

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

theorem resolves_trans {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop}
    (h : ResolvesList R as bs) (h' : ResolvesList S bs cs)
    (step : ∀ a b c, R a b → S b c → T a c) : ResolvesList T as cs := by
  induction h generalizing cs with
  | nil => cases h'; exact .nil
  | cons hr ht ih => cases h' with | cons hs htail => exact .cons (step _ _ _ hr hs) (ih htail)

theorem functionEquiv_symm {f g : ResolvedFunction} (h : f.Equiv g) : g.Equiv f := by
  refine ⟨h.1.symm, ?_⟩
  exact h.2.flip.imp fun _ _ _ hb => ⟨hb.1.flip.imp fun _ _ _ hi => instEquiv_symm hi, hb.2.symm⟩

theorem functionEquiv_trans {f g k : ResolvedFunction} (h : f.Equiv g) (h' : g.Equiv k) : f.Equiv k := by
  refine ⟨h.1.trans h'.1, resolves_trans h.2 h'.2 fun _ _ _ hb hc => ?_⟩
  exact ⟨resolves_trans hb.1 hc.1 fun _ _ _ hi hj => instEquiv_trans hi hj, hb.2.trans hc.2⟩

theorem moduleEquiv_trans {m n p : ResolvedModule} (h : m.Equiv n) (h' : n.Equiv p) : m.Equiv p :=
  resolves_trans h h' fun _ _ _ hf hg => functionEquiv_trans hf hg

theorem value_valid_normalize :
    ValidResolvedValue np ni (v.normalize ty) ↔ ValidResolvedValue np ni v := by
  cases v <;> cases ty <;> rfl

theorem inst_valid_normalize :
    ValidResolvedInst np ni nb a.normalizeLiterals ↔ ValidResolvedInst np ni nb a := by
  cases a with
  | bin b => cases b; simp only [ResolvedInst.normalizeLiterals, ValidResolvedInst, value_valid_normalize]
  | phi ty incoming =>
    simp only [ResolvedInst.normalizeLiterals, ValidResolvedInst, List.mem_map, forall_exists_index, and_imp]
    constructor
    · intro h p hp; exact ⟨(h _ p hp rfl).1, value_valid_normalize.mp (h _ p hp rfl).2⟩
    · rintro h _ p hp rfl; exact ⟨(h p hp).1, value_valid_normalize.mpr (h p hp).2⟩

theorem instEquiv_valid {a b : ResolvedInst} (h : a.Equiv b) (hv : ValidResolvedInst np ni nb a) :
    ValidResolvedInst np ni nb b := by
  cases a with
  | bin a => cases b <;> simp_all [ResolvedInst.Equiv]
  | phi ty xs =>
    cases b with
    | bin b => simp [ResolvedInst.Equiv] at h
    | phi ty' ys => exact fun p hp => hv p (h.2.mem_iff.mpr hp)

theorem InstEq.valid (h : InstEq a b) (hv : ValidResolvedInst np ni nb a) :
    ValidResolvedInst np ni nb b :=
  inst_valid_normalize.mp (instEquiv_valid h (inst_valid_normalize.mpr hv))

theorem InstEq.phiType (h : InstEq a b) : a.phiType = b.phiType := by
  cases a <;> cases b <;> simp_all [InstEq, ResolvedInst.normalizeLiterals, ResolvedInst.Equiv, ResolvedInst.phiType]

theorem term_valid_normalize :
    ValidResolvedTerminator np ni nb (t.normalizeLiterals ret) ↔ ValidResolvedTerminator np ni nb t := by
  cases t <;> simp only [ResolvedTerminator.normalizeLiterals, ValidResolvedTerminator, value_valid_normalize]

theorem TermEq.valid (h : TermEq ret a b) (hv : ValidResolvedTerminator np ni nb a) :
    ValidResolvedTerminator np ni nb b :=
  term_valid_normalize.mp (h ▸ term_valid_normalize.mpr hv)

theorem normalize_successors (t : ResolvedTerminator) :
    (t.normalizeLiterals ret).successors = t.successors := by cases t <;> rfl

theorem TermEq.successors (h : TermEq ret a b) : a.successors = b.successors := by
  simpa only [normalize_successors] using congrArg ResolvedTerminator.successors h

theorem function_ret_eq {f g : ResolvedFunction} (h : f.Equiv g) : f.header.retType = g.header.retType := by
  simpa only [ResolvedFunction.normalizeLiterals, ResolvedFunction.eraseLocalNames] using
    congrArg FuncHeader.retType h.1

theorem function_param_types {f g : ResolvedFunction} (h : f.Equiv g) :
    f.header.params.map Param.ty = g.header.params.map Param.ty := by
  simpa only [ResolvedFunction.normalizeLiterals, ResolvedFunction.eraseLocalNames, List.map_map, Function.comp_def] using
    congrArg (fun hdr => hdr.params.map Param.ty) h.1

theorem function_blocks {f g : ResolvedFunction} (h : f.Equiv g) :
    ResolvesList (BlockEq f.header.retType) f.blocks.toList g.blocks.toList := by
  change ResolvesList (fun a b => ResolvesList InstEq a.insts b.insts ∧
    TermEq f.header.retType a.terminator b.terminator) f.blocks.toList g.blocks.toList
  have hh := h.2
  simp only [ResolvedFunction.normalizeLiterals, ResolvedFunction.eraseLocalNames, Array.toList_map,
    ResolvesList.map_left_iff, ResolvesList.map_right_iff, ResolvedBlock.Equiv] at hh
  simpa only [← function_ret_eq h, BlockEq, InstEq, TermEq,
    ResolvesList.map_left_iff, ResolvesList.map_right_iff] using hh

theorem function_blocks_size {f g : ResolvedFunction} (h : f.Equiv g) : f.blocks.size = g.blocks.size := by
  simpa using (function_blocks h).length_eq

theorem function_inst_lengths {f g : ResolvedFunction} (h : f.Equiv g) :
    f.blocks.toList.map (·.insts.length) = g.blocks.toList.map (·.insts.length) :=
  (function_blocks h).map_eq fun _ _ hb => hb.1.length_eq

theorem function_numInsts {f g : ResolvedFunction} (h : f.Equiv g) :
    (f.blocks.toList.flatMap (·.insts)).length = (g.blocks.toList.flatMap (·.insts)).length := by
  simp only [List.length_flatMap, function_inst_lengths h]

theorem function_offset {f g : ResolvedFunction} (h : f.Equiv g) (i : Nat) : blockOffset f i = blockOffset g i := by
  simp only [blockOffset, List.map_take, function_inst_lengths h]

theorem function_valid {f g : ResolvedFunction} (h : f.Equiv g) (hv : ValidResolvedFunction f) :
    ValidResolvedFunction g := by
  have hp : f.header.params.length = g.header.params.length := by
    simpa using congrArg List.length (function_param_types h)
  intro b hb
  obtain ⟨a, ha, hab⟩ := (function_blocks h).mem_right hb
  have hvalid := hv a ha
  rw [hp, function_numInsts h, function_blocks_size h] at hvalid
  refine ⟨fun i hi => ?_, hab.2.valid hvalid.2⟩
  obtain ⟨j, hj, hji⟩ := hab.1.mem_right hi
  exact hji.valid (hvalid.1 j hj)

#print axioms reverseModule_of_spec
#print axioms printableNames_of_equiv
#print axioms resolve_round_trip_of_refs
#print axioms phi_agree_normalized_target
#print axioms operandTile_normalize
#print axioms function_valid
#print axioms function_offset
#print axioms moduleEquiv_trans

end RoundTripDomain
