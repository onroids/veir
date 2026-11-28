import Audit.CanonicalOrder.Extraction
import Audit.CanonicalOrder.PublicPrefix
import Audit.CanonicalOrder.CanonicalFacts

namespace Veir.FullCanonicalAudit
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend

/-- Shared exact old executable prefix: includes parse, resolution and every diagnostic. -/
def frozenAST (ast : Module) : Except String Unit :=
  match Frozen.resolveModule ast with
  | none => .error "resolveModule failed"
  | some m => (Frozen.checkModule m.migrationNormalizeLiterals).mapError Diagnostic.render

def frozenText (src : String) : Except String Unit := do
  let ast ← (parse src).mapError (fun err => s!"parse: {reprStr err}")
  frozenAST ast

theorem prefix_of_validation
    (validation : ∀ m, (validate m).map (fun _ => ()) = checkModule m.migrationNormalizeLiterals) :
    (LLVMParser.parseAndLower src).map (fun _ => ()) = frozenText src := by
  rw [PublicPrefix.parseAndLower_erased]
  unfold PublicPrefix.checkText frozenText
  cases hp : parse src with
  | error => rfl
  | ok ast =>
    simp only [Except.mapError, Bind.bind, Except.bind]
    unfold PublicPrefix.checkAST frozenAST
    rw [Extraction.resolveModule_exact]
    cases resolveModule ast with
    | none => rfl
    | some m =>
      change ((validate m).map (fun _ => ())).mapError Diagnostic.render =
        (Frozen.checkModule m.migrationNormalizeLiterals).mapError Diagnostic.render
      rw [validation, Extraction.checkModule_exact]

#print axioms prefix_of_validation
end Veir.FullCanonicalAudit
