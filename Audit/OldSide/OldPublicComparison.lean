import Audit.OldSide.ExtractionAudit
import Audit.CanonicalMigration.OldFrontend
import Audit.CanonicalMigration.PublicPrefix

/-! Old-side receipt only: compile against M, never the new resolver. -/
namespace Veir.CanonicalMigration.OldPublicComparison
open LLVMParserProp NameResolutionSketch LLVMFrontend

theorem validate_check (m : ResolvedModule) :
    (validate m).map (fun _ => ()) = checkModule m := by
  unfold validate
  split <;> simp_all [Except.map]

theorem checkAST_eq_old (ast : Module) : PublicPrefix.checkAST ast = OldFrontend.checkAST ast := by
  simp only [PublicPrefix.checkAST, OldFrontend.checkAST, ExtractionAudit.resolveModule_exact,
    ExtractionAudit.checkModule_exact, validate_check]
  cases resolveModule ast <;> rfl

theorem parseAndLower_erased_eq_old (src : String) :
    (LLVMParser.parseAndLower src).map (fun _ => ()) = OldFrontend.checkText src := by
  rw [PublicPrefix.parseAndLower_erased]
  simp only [PublicPrefix.checkText, OldFrontend.checkText, checkAST_eq_old]

#print axioms parseAndLower_erased_eq_old

end Veir.CanonicalMigration.OldPublicComparison
