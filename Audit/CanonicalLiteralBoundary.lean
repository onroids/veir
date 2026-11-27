import Veir.Parser.LoweringReverse

/-!
Canonical literal boundary audit, based on parser/simplify at
8f92a5cb0497e19b726e618718ec19505c82d255 (Lean v4.35.0-rc4).

Reproduce from this audit checkout after building project dependencies:
  lake build Veir.Parser.LoweringReverse
  lake env lean Audit/CanonicalLiteralBoundary.lean

This experiment changes no production definitions. It proves that using the
same signless integer representation as IntegerAttr removes literal normalization
from the equivalence relation on canonical data. It also proves why moving that
normalization before raw phi checks is not valid for arbitrary resolved inputs.
Neither theorem repairs or relies on the admitted graph round-trip statement.
-/

/- Audit against 8f92a5cb0497e19b726e618718ec19505c82d255.
   Equivalence normalizes literals; phi checking compares their raw representations. -/
namespace PhiEquivalenceAudit
open Veir Veir.LLVMParserProp Veir.NameResolutionSketch Veir.LLVMLowering

def repeatedEdgeFunction (second : Int) : ResolvedFunction :=
  ⟨⟨.int 8, "f", []⟩, #[
    ⟨[], .condBr (.intConst 1) 1 1⟩,
    ⟨[.phi (.int 8) [(0, .intConst 0), (0, .intConst second)]], .ret (.ref (.inst 0))⟩]⟩

def accepted := repeatedEdgeFunction 0
def rejected := repeatedEdgeFunction 256

theorem equivalent : accepted.Equiv rejected :=
  EqModuloRenaming.equiv (by unfold EqModuloRenaming; decide +kernel)

theorem accepted_checks : checkBlocks accepted = .ok () := by
  simp [checkBlocks, accepted, repeatedEdgeFunction, collectBlockPredecessors,
    addPredecessor, ResolvedTerminator.successors, checkPhi, PhiInputsAgree,
    List.forM_eq_forM, List.forM_cons, List.forM_nil, List.foldlM,
    bind, Except.bind, pure, Except.pure]

theorem rejected_checks : checkBlocks rejected =
    .error "phi has different values for edges from the same predecessor" := by
  simp [checkBlocks, rejected, repeatedEdgeFunction, collectBlockPredecessors,
    addPredecessor, ResolvedTerminator.successors, checkPhi, PhiInputsAgree,
    List.forM_eq_forM, List.forM_cons, List.foldlM,
    bind, Except.bind, pure, Except.pure]

theorem not_checkBlocks_invariant :
    ¬ (∀ f g : ResolvedFunction, f.Equiv g → checkBlocks f = .ok () → checkBlocks g = .ok ()) := by
  intro invariant
  have h := invariant accepted rejected equivalent accepted_checks
  rw [rejected_checks] at h
  cases h

#print axioms equivalent
#print axioms accepted_checks
#print axioms rejected_checks
#print axioms not_checkBlocks_invariant

end PhiEquivalenceAudit

/- External canonical-boundary prototype; executable contracts in the project are unchanged. -/
namespace CanonicalBoundary
open Veir Veir.LLVMParserProp Veir.NameResolutionSketch Veir.LLVMLowering

/-- Attribute materialization is unchanged when a signless literal is normalized. -/
theorem integerAttr_normalize (w : Nat) (n : Int) :
    IntegerAttr.ofInt (BitVec.ofInt w n).toInt (.signless w) = IntegerAttr.ofInt n (.signless w) := by
  simp only [IntegerAttr.ofInt, IntegerAttr.normalizeValue]
  split <;> simp only [IntegerType.signless, BitVec.ofInt_toInt]

/-- Match the signless IntegerAttr representation, including unsigned presentation of i1. -/
def canonicalValue (ty : LLType) : ResolvedValue → ResolvedValue
  | .ref id => .ref id
  | .intConst n => match ty with
    | .int w => .intConst (IntegerAttr.normalizeValue (.signless w) n)

def mapInstValues (M : LLType → ResolvedValue → ResolvedValue) : ResolvedInst → ResolvedInst
  | .bin (.bin op ty lhs rhs) => .bin (.bin op ty (M ty lhs) (M ty rhs))
  | .phi ty incoming => .phi ty (incoming.map fun p => (p.1, M ty p.2))

def mapTermValues (M : LLType → ResolvedValue → ResolvedValue) (ret : LLType) :
    ResolvedTerminator → ResolvedTerminator
  | .ret v => .ret (M ret v)
  | .br dst => .br dst
  | .condBr c yes no => .condBr (M (.int 1) c) yes no

def mapFunctionValues (M : LLType → ResolvedValue → ResolvedValue) (f : ResolvedFunction) :
    ResolvedFunction :=
  { f with blocks := f.blocks.map fun b =>
    { b with insts := b.insts.map (mapInstValues M)
             terminator := mapTermValues M f.header.retType b.terminator } }

def canonicalizeFunction := mapFunctionValues canonicalValue
def canonicalizeModule (m : ResolvedModule) : ResolvedModule :=
  ⟨m.funcs.map canonicalizeFunction⟩

def CanonicalFunction (f : ResolvedFunction) : Prop := canonicalizeFunction f = f
def CanonicalModule (m : ResolvedModule) : Prop := canonicalizeModule m = m

/-- On canonical data, only parameter-name erasure and phi input order remain. -/
def SimpleFunctionEquiv (f g : ResolvedFunction) : Prop :=
  f.eraseLocalNames.header = g.eraseLocalNames.header ∧
    ResolvesList ResolvedBlock.Equiv f.blocks.toList g.blocks.toList

def SimpleModuleEquiv (m n : ResolvedModule) : Prop :=
  ResolvesList SimpleFunctionEquiv m.funcs n.funcs

theorem bits_canonical (w : Nat) (n : Int) :
    BitVec.ofInt w (IntegerAttr.normalizeValue (.signless w) n) = BitVec.ofInt w n := by
  simp only [IntegerAttr.normalizeValue]
  split <;> simp only [IntegerType.signless, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt]

theorem old_after_canonical (ty : LLType) (v : ResolvedValue) :
    (canonicalValue ty v).normalize ty = v.normalize ty := by
  cases ty with
  | int w => cases v <;> simp only [canonicalValue, ResolvedValue.normalize, bits_canonical]

theorem canonical_after_old (ty : LLType) (v : ResolvedValue) :
    canonicalValue ty (v.normalize ty) = canonicalValue ty v := by
  cases ty with
  | int w =>
    cases v with
    | ref => rfl
    | intConst n =>
      exact congrArg ResolvedValue.intConst (congrArg IntegerAttr.value (integerAttr_normalize w n))

theorem canonicalValue_idem (ty : LLType) (v : ResolvedValue) :
    canonicalValue ty (canonicalValue ty v) = canonicalValue ty v := by
  rw [← canonical_after_old ty (canonicalValue ty v), old_after_canonical, canonical_after_old]

theorem mapInst_comp (M N : LLType → ResolvedValue → ResolvedValue) (i : ResolvedInst) :
    mapInstValues M (mapInstValues N i) = mapInstValues (fun ty v => M ty (N ty v)) i := by
  cases i with
  | bin b => cases b; rfl
  | phi => simp [mapInstValues, List.map_map, Function.comp_def]

theorem mapTerm_comp (M N : LLType → ResolvedValue → ResolvedValue) (ret : LLType)
    (t : ResolvedTerminator) :
    mapTermValues M ret (mapTermValues N ret t) = mapTermValues (fun ty v => M ty (N ty v)) ret t := by
  cases t <;> rfl

theorem mapFunction_comp (M N : LLType → ResolvedValue → ResolvedValue) (f : ResolvedFunction) :
    mapFunctionValues M (mapFunctionValues N f) = mapFunctionValues (fun ty v => M ty (N ty v)) f := by
  simp only [mapFunctionValues, Array.map_map, List.map_map, Function.comp_def,
    mapInst_comp, mapTerm_comp]

theorem mapInst_old (i : ResolvedInst) :
    mapInstValues (fun ty v => v.normalize ty) i = i.normalizeLiterals := by
  cases i with
  | bin b => cases b; rfl
  | phi => rfl

theorem mapTerm_old (ret : LLType) (t : ResolvedTerminator) :
    mapTermValues (fun ty v => v.normalize ty) ret t = t.normalizeLiterals ret := by
  cases t <;> rfl

theorem mapFunction_old (f : ResolvedFunction) :
    mapFunctionValues (fun ty v => v.normalize ty) f = f.normalizeLiterals := by
  have hi : mapInstValues (fun ty v => v.normalize ty) = ResolvedInst.normalizeLiterals :=
    funext mapInst_old
  simp only [mapFunctionValues, hi, mapTerm_old, ResolvedFunction.normalizeLiterals]

theorem canonicalizeFunction_idem (f : ResolvedFunction) :
    canonicalizeFunction (canonicalizeFunction f) = canonicalizeFunction f := by
  unfold canonicalizeFunction
  rw [mapFunction_comp]
  simp only [canonicalValue_idem]

theorem canonicalizeModule_idem (m : ResolvedModule) :
    canonicalizeModule (canonicalizeModule m) = canonicalizeModule m := by
  simp only [canonicalizeModule, List.map_map, Function.comp_def, canonicalizeFunction_idem]

theorem canonicalizeModule_canonical (m : ResolvedModule) : CanonicalModule (canonicalizeModule m) :=
  canonicalizeModule_idem m

theorem function_old_after_canonical (f : ResolvedFunction) :
    (canonicalizeFunction f).normalizeLiterals = f.normalizeLiterals := by
  rw [← mapFunction_old, canonicalizeFunction, mapFunction_comp]
  simp only [old_after_canonical, mapFunction_old]

theorem function_canonical_after_old (f : ResolvedFunction) :
    canonicalizeFunction f.normalizeLiterals = canonicalizeFunction f := by
  rw [canonicalizeFunction, ← mapFunction_old, mapFunction_comp]
  simp only [canonical_after_old]

theorem mapInst_equiv (M : LLType → ResolvedValue → ResolvedValue) {a b : ResolvedInst}
    (h : a.Equiv b) : (mapInstValues M a).Equiv (mapInstValues M b) := by
  cases a with
  | bin a =>
    cases b with
    | bin b =>
      have he : a = b := by simpa only [ResolvedInst.Equiv, ResolvedInst.bin.injEq] using h
      cases he; exact ResolvedInst.Equiv.refl _
    | phi => simp only [ResolvedInst.Equiv] at h; cases h
  | phi ty xs =>
    cases b with
    | bin => simp only [ResolvedInst.Equiv] at h; cases h
    | phi ty' ys =>
      obtain ⟨rfl, hp⟩ := h
      exact ⟨rfl, hp.map (fun p => (p.1, M ty p.2))⟩

theorem simple_map (M : LLType → ResolvedValue → ResolvedValue) {f g : ResolvedFunction}
    (h : SimpleFunctionEquiv f g) : SimpleFunctionEquiv (mapFunctionValues M f) (mapFunctionValues M g) := by
  have hr : f.header.retType = g.header.retType := by
    simpa only [ResolvedFunction.eraseLocalNames] using congrArg FuncHeader.retType h.1
  refine ⟨h.1, ?_⟩
  simp only [mapFunctionValues, Array.toList_map]
  refine ResolvesList.map h.2 fun a b hab => ?_
  exact ⟨ResolvesList.map hab.1 fun _ _ hi => mapInst_equiv M hi,
    by rw [← hr, hab.2]⟩

theorem equiv_iff_simple_canonical {f g : ResolvedFunction} :
    f.Equiv g ↔ SimpleFunctionEquiv (canonicalizeFunction f) (canonicalizeFunction g) := by
  have old_iff : f.Equiv g ↔ SimpleFunctionEquiv f.normalizeLiterals g.normalizeLiterals := Iff.rfl
  rw [old_iff]
  constructor
  · intro h
    have hh := simple_map canonicalValue h
    change SimpleFunctionEquiv (canonicalizeFunction f.normalizeLiterals)
      (canonicalizeFunction g.normalizeLiterals) at hh
    simpa only [function_canonical_after_old] using hh
  · intro h
    have hh := simple_map (fun ty v => v.normalize ty) h
    simpa only [mapFunction_old, function_old_after_canonical] using hh

theorem equiv_iff_simple_on_canonical {f g : ResolvedFunction}
    (hf : CanonicalFunction f) (hg : CanonicalFunction g) :
    f.Equiv g ↔ SimpleFunctionEquiv f g := by
  rw [equiv_iff_simple_canonical, hf, hg]

theorem module_equiv_iff_simple_canonical {m n : ResolvedModule} :
    m.Equiv n ↔ SimpleModuleEquiv (canonicalizeModule m) (canonicalizeModule n) := by
  simp only [ResolvedModule.Equiv, SimpleModuleEquiv, canonicalizeModule,
    ResolvesList.map_left_iff, ResolvesList.map_right_iff]
  constructor <;> intro h
  · exact h.imp fun _ _ _ hi => equiv_iff_simple_canonical.mp hi
  · exact h.imp fun _ _ _ hi => equiv_iff_simple_canonical.mpr hi

theorem module_equiv_iff_simple_on_canonical {m n : ResolvedModule}
    (hm : CanonicalModule m) (hn : CanonicalModule n) : m.Equiv n ↔ SimpleModuleEquiv m n := by
  rw [module_equiv_iff_simple_canonical, hm, hn]

example : canonicalValue (.int 1) (.intConst (-1)) = .intConst 1 := by decide +kernel
example : canonicalValue (.int 1) (.intConst 1) = .intConst 1 := by decide +kernel
example : canonicalValue (.int 8) (.intConst 300) = .intConst 44 := by decide +kernel
example : canonicalValue (.int 8) (.intConst 44) = .intConst 44 := by decide +kernel

/-- Canonicalization merges these source representations, despite different raw acceptance. -/
theorem repeated_phi_same_canonical :
    canonicalizeFunction PhiEquivalenceAudit.accepted =
      canonicalizeFunction PhiEquivalenceAudit.rejected := by decide +kernel

theorem repeated_phi_acceptance_not_preserved :
    checkBlocks PhiEquivalenceAudit.rejected ≠
      checkBlocks (canonicalizeFunction PhiEquivalenceAudit.rejected) := by
  have hcanonical : canonicalizeFunction PhiEquivalenceAudit.accepted = PhiEquivalenceAudit.accepted := by
    decide +kernel
  rw [← repeated_phi_same_canonical, hcanonical, PhiEquivalenceAudit.rejected_checks,
    PhiEquivalenceAudit.accepted_checks]
  intro h; cases h

#print axioms canonicalizeModule_canonical
#print axioms equiv_iff_simple_on_canonical
#print axioms module_equiv_iff_simple_canonical
#print axioms module_equiv_iff_simple_on_canonical
#print axioms repeated_phi_acceptance_not_preserved

end CanonicalBoundary
