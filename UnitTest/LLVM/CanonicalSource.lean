import Veir.Parser.LLVM.Validator

namespace Veir.LLVMSource.CanonicalSource.Examples
open LLVMParserProp NameResolutionSketch LLVMFrontend

theorem i1_positive : (ResolvedValue.intConst (-1)).normalize (.int 1) = .intConst 1 := by decide
theorem i8_wrapping : (ResolvedValue.intConst 300).normalize (.int 8) = .intConst 44 := by decide
theorem width_zero : (ResolvedValue.intConst (-300)).normalize (.int 0) = .intConst 0 := by decide
theorem resolved_i1 : resolveIncoming (fun _ => some 0) (fun _ => none) (.int 1) ⟨.intConst (-1), "entry"⟩ =
    some (0, .intConst 1) := by decide

def repeatedPhi (width : Nat) (left right : Int) : ResolvedFunction :=
  ⟨⟨.int width, "repeated", []⟩, #[⟨[], .condBr (.intConst 1) 1 1⟩,
    ⟨[.phi (.int width) [(0, .intConst left), (0, .intConst right)]], .ret (.ref (.inst 0))⟩]⟩

def cases : List (String × ResolvedFunction × Bool) := [
  ("i8 wrapping agreement", repeatedPhi 8 0 256, true),
  ("i1 stored agreement", repeatedPhi 1 (-1) 1, true),
  ("i8 actual disagreement", repeatedPhi 8 0 1, false),
  ("i1 actual disagreement", repeatedPhi 1 0 1, false),
  ("zero-width agreement", repeatedPhi 0 (-300) 17, true)]

/-- Raw and textual inputs meet the same canonical validation boundary. -/
def run : IO Unit := do
  for (name, f, accepted) in cases do
    let raw : ResolvedModule := ⟨[f]⟩
    let text := (unresolveModule raw).print
    let .ok ast := parse text | throw (IO.userError s!"{name}: print did not parse")
    let some resolved := resolveModule ast | throw (IO.userError s!"{name}: resolution failed")
    let rawResult := validate raw
    let textResult := validate resolved
    unless rawResult.toOption.isSome == accepted && textResult.toOption.isSome == accepted do
      throw (IO.userError s!"{name}: raw/text acceptance mismatch")
    match rawResult, textResult with
    | .ok a, .ok b =>
      unless a.val == raw.normalizeLiterals && a.val == b.val && a.val.normalizeLiterals == a.val do
        throw (IO.userError s!"{name}: canonical payload mismatch")
    | .error a, .error b =>
      unless a == b && a.clause == .phiAgreement && a.block == some 1 && a.instruction == some 0 do
        throw (IO.userError s!"{name}: agreement diagnostic mismatch")
    | _, _ => throw (IO.userError s!"{name}: inconsistent result")
    IO.println s!"CANONICAL_PASS {name}"
  let .ok ast := parse "define i1 @boolean() { entry: ret i1 true }"
    | throw (IO.userError "boolean spelling did not parse")
  let some m := resolveModule ast | throw (IO.userError "boolean spelling did not resolve")
  unless m == (⟨[⟨⟨.int 1, "boolean", []⟩, #[⟨[], .ret (.intConst 1)⟩]⟩]⟩ : ResolvedModule) do
    throw (IO.userError "true did not become canonical+1")
  IO.println "CANONICAL_PASS boolean true"

#eval run
#print axioms i1_positive
#print axioms i8_wrapping
#print axioms width_zero
#print axioms resolved_i1
end Veir.LLVMSource.CanonicalSource.Examples
