import Audit.CanonicalOrder.CanonicalFacts
import Audit.CanonicalOrder.Expansion
import Veir.Parser.LLVM.PrintableSource

namespace Veir.FullCanonicalAudit
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend Skeleton

/-- These are the independent old and new source clauses, not successful-run aliases. -/
def LiteralDomain (m : ResolvedModule) : Prop :=
  m.migrationNormalizeLiterals = m ∧ ∀ f ∈ m.funcs, FunctionDomain f

def CanonicalDomain (m : ResolvedModule) : Prop :=
  m.migrationCanonicalize = m ∧ ∀ f ∈ m.funcs, FunctionDomain f

def rawExpansion (m : ResolvedModule) : Op :=
  moduleOp (m.funcs.zipIdx.map fun (f, i) => rebase [⟨0, 0, i⟩] (LLVMFrontend.function f))

theorem expansion_link (m : ValidatedModule) : expand m = rawExpansion m.val := rfl

theorem canonical_domain (h : LiteralDomain m) : CanonicalDomain m.migrationCanonicalize := by
  refine ⟨m.migrationCanonicalize_idem, checkModule_ok.mp ?_⟩
  rw [canonical_check, h.1]
  exact checkModule_ok.mpr h.2

theorem canonical_is_literal (h : CanonicalDomain m) : LiteralDomain m := by
  refine ⟨?_, h.2⟩
  rw [← h.1, literal_after_canonical_module]

theorem rawExpansion_equiv (hm : ∀ f ∈ m.funcs, FunctionDomain f)
    (hn : ∀ f ∈ n.funcs, FunctionDomain f) (he : m.migrationEquiv n) :
    rawExpansion m = rawExpansion n := by
  have paired := he.imp fun f g hmem hfg => MigrationEquivalence.function_eq_of_equiv
    (hm f (List.of_mem_zip hmem).1) (hn g (List.of_mem_zip hmem).2) hfg
  unfold rawExpansion
  apply congrArg moduleOp
  exact MigrationEquivalence.map_indexed_eq paired
    (fun f i => rebase [⟨0, 0, i⟩] (LLVMFrontend.function f))
    (fun g i => rebase [⟨0, 0, i⟩] (LLVMFrontend.function g))
    (fun _ _ i h => congrArg (rebase [⟨0, 0, i⟩]) h)

theorem canonical_expansion (h : LiteralDomain m) :
    rawExpansion m.migrationCanonicalize = rawExpansion m := by
  apply rawExpansion_equiv (canonical_domain h).2 h.2
  simpa only [h.1] using canonical_module m

/-- Global names and function types are observations; parameter spellings are deliberately absent. -/
def signatures (m : ResolvedModule) : List (String × LLType × List LLType) :=
  m.funcs.map fun f => (f.header.name, f.header.retType, f.header.params.map Param.ty)

theorem signatures_equiv (h : m.migrationEquiv n) : signatures m = signatures n := by
  apply h.map_eq
  intro f g hf
  simp only [LLVMSource.MigrationEquivalence.function_name_eq hf,
    LLVMSource.MigrationEquivalence.function_ret_eq hf,
    LLVMSource.MigrationEquivalence.function_param_types hf]

theorem canonical_signatures (m : ResolvedModule) : signatures m.migrationCanonicalize = signatures m := by
  have h := signatures_equiv (canonical_module m)
  simpa only [signatures, ResolvedModule.migrationNormalizeLiterals,
    ResolvedFunction.migrationNormalizeLiterals, List.map_map, Function.comp_def] using h

/-- Arbitrary graph and global-signature observations have exactly the same supported range. -/
theorem supported_range (R : Op → Prop) (H : List (String × LLType × List LLType) → Prop) :
    (∃ m, LiteralDomain m ∧ R (rawExpansion m) ∧ H (signatures m)) ↔
    (∃ m, CanonicalDomain m ∧ R (rawExpansion m) ∧ H (signatures m)) := by
  constructor
  · rintro ⟨m, hm, hr, hh⟩
    exact ⟨m.migrationCanonicalize, canonical_domain hm,
      (canonical_expansion hm).symm ▸ hr, (canonical_signatures m).symm ▸ hh⟩
  · rintro ⟨m, hm, hr, hh⟩
    exact ⟨m, canonical_is_literal hm, hr, hh⟩

theorem printable_signatures (m : ResolvedModule) : PrintableSource.PrintableNames m ↔
    ∀ s ∈ signatures m, bareName s.1 := by
  simp [PrintableSource.PrintableNames, signatures]

#print axioms canonical_domain
#print axioms canonical_expansion
#print axioms supported_range
#print axioms printable_signatures
end Veir.FullCanonicalAudit
