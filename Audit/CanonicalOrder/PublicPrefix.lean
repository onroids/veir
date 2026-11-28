import Veir.Parser.LLVM.Importer

/-! Identical source is compiled separately against frozen N and K.
The erased result records exact acceptance and error strings, not graph equality. -/
namespace Veir.FullCanonicalAudit.PublicPrefix
open LLVMParserProp NameResolutionSketch LLVMFrontend

def checkAST (ast : Module) : Except String Unit :=
  match resolveModule ast with
  | none => .error "resolveModule failed"
  | some m => ((validate m).map (fun _ => ())).mapError Diagnostic.render

def checkText (src : String) : Except String Unit := do
  let ast ← (parse src).mapError (fun err => s!"parse: {reprStr err}")
  checkAST ast

theorem parseAndLower_erased (src : String) :
    (LLVMParser.parseAndLower src).map (fun _ => ()) = checkText src := by
  unfold LLVMParser.parseAndLower checkText
  cases hp : parse src with
  | error => rfl
  | ok ast =>
    simp only [Except.mapError, Bind.bind, Except.bind]
    change (match resolveModule ast with
      | some m => (lowerResolved m).mapError Diagnostic.render
      | _ => .error "resolveModule failed").map (fun _ => ()) = checkAST ast
    unfold checkAST
    cases hr : resolveModule ast with
    | none => rfl
    | some m =>
      change ((lowerResolved m).mapError Diagnostic.render).map (fun _ => ()) =
        ((validate m).map (fun _ => ())).mapError Diagnostic.render
      unfold lowerResolved
      cases validate m <;> rfl

#print axioms parseAndLower_erased

end Veir.FullCanonicalAudit.PublicPrefix
