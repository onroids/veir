import Audit.CanonicalMigration.OldValidator

/-! One shared reference implementation, compiled in both old and new environments. -/
namespace Veir.CanonicalMigration.OldFrontend
open LLVMParserProp NameResolutionSketch LLVMFrontend

def checkAST (ast : Module) : Except String Unit :=
  match Old.resolveModule ast with
  | none => .error "resolveModule failed"
  | some m => (Old.checkModule m).mapError Diagnostic.render

def checkText (src : String) : Except String Unit := do
  let ast ← (parse src).mapError (fun err => s!"parse: {reprStr err}")
  checkAST ast

end Veir.CanonicalMigration.OldFrontend
