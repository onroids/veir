import Audit.CanonicalOrder.Range
import Audit.CanonicalOrder.Text

/-! Compile only against K83662200. No old provider objects participate. -/
namespace Veir.FullCanonicalAudit.NewLinks
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend

theorem sort_exact : MigrationPhiInputs.sort = PhiInputs.sort := rfl

theorem params_exact : migrationCanonicalParams = canonicalParams := rfl

theorem inst_exact : ResolvedInst.migrationCanonicalize = ResolvedInst.canonicalize := rfl

theorem block_exact : ResolvedBlock.migrationCanonicalize = ResolvedBlock.canonicalize := rfl

theorem function_exact : ResolvedFunction.migrationCanonicalize = ResolvedFunction.canonicalize := rfl

theorem module_exact : ResolvedModule.migrationCanonicalize = ResolvedModule.canonicalize := rfl

theorem domain_exact : ModuleDomain m ↔ CanonicalDomain m :=
  ⟨fun h => ⟨h.canonical, h.functions⟩, fun h => ⟨h.1, h.2⟩⟩

theorem validation_erased (m : ResolvedModule) :
    (validate m).map (fun _ => ()) = checkModule m.migrationNormalizeLiterals := by
  have direct : (validate m).map (fun _ => ()) = checkModule m.canonicalize := by
    unfold validate
    split <;> simp_all only [Except.map]
  rw [direct, ← module_exact]
  exact canonical_check m

theorem raw_acceptance (m : ResolvedModule) :
    (∃ valid, validate m = .ok valid) ↔ CanonicalDomain m.migrationCanonicalize := by
  rw [validate_accepts, domain_exact, module_exact]

/-- Same shared executable on every String, including errors and their exact text. -/
theorem all_text (src : String) :
    (LLVMParser.parseAndLower src).map (fun _ => ()) = frozenText src :=
  prefix_of_validation validation_erased

theorem actual_range (R : Op → Prop) (H : List (String × LLType × List LLType) → Prop) :
    (∃ m : ValidatedModule, R (expand m) ∧ H (signatures m.val)) ↔
    (∃ m, LiteralDomain m ∧ R (rawExpansion m) ∧ H (signatures m)) := by
  rw [supported_range R H]
  constructor
  · rintro ⟨m, hr, hh⟩
    exact ⟨m.val, domain_exact.mp m.property, hr, hh⟩
  · rintro ⟨m, hm, hr, hh⟩
    exact ⟨⟨m, domain_exact.mpr hm⟩, hr, hh⟩

theorem actual_printable_range (R : Op → Prop) :
    (∃ m : ValidatedModule, R (expand m) ∧ PrintableSource.PrintableNames m.val) ↔
    (∃ m, LiteralDomain m ∧ R (rawExpansion m) ∧ PrintableSource.PrintableNames m) := by
  simpa only [← printable_signatures] using
    actual_range R (fun ss => ∀ s ∈ ss, bareName s.1)

/-- Fixed embedded roots are covered; no detached-root premise is added. -/
theorem graph_range (ctx : WfIRContext OpCode) (root : OperationPtr) :
    (∃ m : ValidatedModule, Skeleton.Represents ctx root (expand m)) ↔
    (∃ m, LiteralDomain m ∧ Skeleton.Represents ctx root (rawExpansion m)) := by
  simpa only [and_true] using actual_range (Skeleton.Represents ctx root) (fun _ => True)

theorem printable_graph_range (ctx : WfIRContext OpCode) (root : OperationPtr) :
    (∃ m : ValidatedModule, Skeleton.Represents ctx root (expand m) ∧ PrintableSource.PrintableNames m.val) ↔
    (∃ m, LiteralDomain m ∧ Skeleton.Represents ctx root (rawExpansion m) ∧ PrintableSource.PrintableNames m) :=
  actual_printable_range (Skeleton.Represents ctx root)

#print axioms graph_range
#print axioms printable_graph_range

#print axioms raw_acceptance
#print axioms module_exact
#print axioms domain_exact
#print axioms validation_erased
#print axioms all_text
#print axioms actual_range
#print axioms actual_printable_range
end Veir.FullCanonicalAudit.NewLinks
