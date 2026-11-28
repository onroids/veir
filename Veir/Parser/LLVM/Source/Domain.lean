import Veir.Parser.LLVM.Source.ControlFlow
import Veir.Parser.LLVM.Source.Typing
import Veir.Parser.LLVM.Source.Canonical

/-! Independent source domain for validation and total expansion.
The clauses mention neither validator execution nor graph construction. Global
names, dominance, positive widths and binary/return type matching remain unrestricted;
the module's normal form fixes parameter names. -/

namespace Veir.LLVMSource

open LLVMParserProp NameResolutionSketch

structure FunctionDomain (f : ResolvedFunction) : Prop where
  references : ValidResolvedFunction f
  entry : ∃ b, f.blocks[0]? = some b ∧ ∀ i ∈ b.insts, i.phiType = none
  successors : ∀ b ∈ f.blocks.toList, ∀ dst ∈ b.terminator.successors,
    dst ≠ 0 ∧ dst < f.blocks.size
  phis : ∀ b id, (b, id) ∈ f.blocks.toList.zipIdx →
    b.insts.Pairwise (fun earlier later => later.phiType ≠ none → earlier.phiType ≠ none) ∧
    ∀ ty incoming, ResolvedInst.phi ty incoming ∈ b.insts →
      PhiInputsAgree incoming ∧ HasPredEdges f id (incoming.map Prod.fst)
  phiTypes : PhiTyped f
  conditionTypes : CondTyped f

/-- Validated modules have canonical literals, incoming order and parameter names.
Raw callers are normalized before the unchanged structural clauses are checked. -/
structure ModuleDomain (m : ResolvedModule) : Prop where
  canonical : m.canonicalize = m
  functions : ∀ f ∈ m.funcs, FunctionDomain f

theorem FunctionDomain.checkBlocks (h : FunctionDomain f) : checkBlocks f = .ok () :=
  checkBlocks_accepts_iff.mpr ⟨h.entry, h.successors, h.phis⟩

/-! Finite decision, equivalent to the independent source clauses above. -/

def FiniteChecks (f : ResolvedFunction) : Prop :=
  ValidResolvedFunction f ∧ checkBlocks f = .ok () ∧ PhiTypes f ∧ ConditionTypes f

instance decidableFiniteChecks (f : ResolvedFunction) : Decidable (FiniteChecks f) := by
  unfold FiniteChecks PhiTypes ConditionTypes
  infer_instance

theorem functionDomain_iff : FunctionDomain f ↔ FiniteChecks f := by
  constructor
  · intro h
    exact ⟨h.references, h.checkBlocks, phiTypes_iff.mpr h.phiTypes,
      conditionTypes_iff.mpr h.conditionTypes⟩
  · rintro ⟨hv, hc, hp, ht⟩
    obtain ⟨entry, successors, phis⟩ := checkBlocks_accepts_iff.mp hc
    exact ⟨hv, entry, successors, phis, phiTypes_iff.mp hp, conditionTypes_iff.mp ht⟩

instance decidableFunctionDomain (f : ResolvedFunction) : Decidable (FunctionDomain f) :=
  decidable_of_iff (FiniteChecks f) functionDomain_iff.symm

instance decidableModuleDomain (m : ResolvedModule) : Decidable (ModuleDomain m) := by
  exact decidable_of_iff (m.canonicalize = m ∧ ∀ f ∈ m.funcs, FunctionDomain f)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.canonical, h.functions⟩⟩

abbrev ValidatedModule := {m : ResolvedModule // ModuleDomain m}

#print axioms functionDomain_iff

end Veir.LLVMSource
