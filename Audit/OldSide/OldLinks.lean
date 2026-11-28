import Audit.CanonicalOrder.Range
import Audit.CanonicalOrder.Text

/-! Compile only against N90deec44. All extracted interfaces reduce to the actual old definitions. -/
namespace Veir.FullCanonicalAudit.OldLinks
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend

theorem relation_exact : ResolvedModule.migrationEquiv = ResolvedModule.Equiv := rfl

theorem literal_exact : ResolvedModule.migrationNormalizeLiterals = ResolvedModule.normalizeLiterals := rfl

theorem domain_exact : ModuleDomain m ↔ LiteralDomain m :=
  ⟨fun h => ⟨h.canonical, h.functions⟩, fun h => ⟨h.1, h.2⟩⟩

theorem validation_erased (m : ResolvedModule) :
    (validate m).map (fun _ => ()) = checkModule m.migrationNormalizeLiterals := by
  change (validate m).map (fun _ => ()) = checkModule m.normalizeLiterals
  unfold validate
  split <;> simp_all only [Except.map]

/-- Same shared executable on every String, including errors and their exact text. -/
theorem all_text (src : String) :
    (LLVMParser.parseAndLower src).map (fun _ => ()) = frozenText src :=
  prefix_of_validation validation_erased

theorem actual_range (R : Op → Prop) (H : List (String × LLType × List LLType) → Prop) :
    (∃ m : ValidatedModule, R (expand m) ∧ H (signatures m.val)) ↔
    (∃ m, LiteralDomain m ∧ R (rawExpansion m) ∧ H (signatures m)) := by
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

#print axioms relation_exact
#print axioms literal_exact
#print axioms validation_erased
#print axioms all_text
#print axioms actual_range
#print axioms actual_printable_range
end Veir.FullCanonicalAudit.OldLinks
