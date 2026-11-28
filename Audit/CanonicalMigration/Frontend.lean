import Audit.CanonicalMigration.Resolver
import Audit.CanonicalMigration.Diagnostics
import Audit.CanonicalMigration.OldFrontend
import Audit.CanonicalMigration.PublicPrefix

namespace Veir.CanonicalMigration
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend

theorem validate_check (m : ResolvedModule) :
    (validate m).map (fun _ => ()) = checkModule m.normalizeLiterals := by
  unfold validate
  split <;> simp_all [Except.map]

theorem checkAST_eq_old (ast : Module) : PublicPrefix.checkAST ast = OldFrontend.checkAST ast := by
  unfold PublicPrefix.checkAST OldFrontend.checkAST
  rw [resolveModule_map]
  cases h : Old.resolveModule ast with
  | none => rfl
  | some m =>
    simp only [Option.map_some, validate_check, ResolvedModule.normalizeLiterals_idem, checkModule_resolved h]

theorem checkText_eq_old (src : String) : PublicPrefix.checkText src = OldFrontend.checkText src := by
  simp only [PublicPrefix.checkText, OldFrontend.checkText, checkAST_eq_old]

/-- Equality includes parsing/resolution failure and the full rendered first diagnostic. -/
theorem parseAndLower_erased_eq_old (src : String) :
    (LLVMParser.parseAndLower src).map (fun _ => ()) = OldFrontend.checkText src :=
  (PublicPrefix.parseAndLower_erased src).trans (checkText_eq_old src)

#print axioms checkAST_eq_old
#print axioms parseAndLower_erased_eq_old

end Veir.CanonicalMigration
