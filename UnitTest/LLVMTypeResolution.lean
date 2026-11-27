import Veir.Parser.LLVMParser

open Veir Veir.LLVMParserProp Veir.NameResolutionSketch

namespace LLVMTypeResolutionTest

/-- These are syntactically valid inputs; rejection must happen during resolution. -/
def check (label source : String) (accepted : Bool) : IO Unit := do
  let ast ← IO.ofExcept ((parse source).mapError reprStr)
  unless (resolveModule ast).isSome == accepted do
    throw (IO.userError s!"{label}: unexpected name-resolution verdict")
  match LLVMParser.parseAndLower source with
  | .ok _ => unless accepted do throw (IO.userError s!"{label}: invalid boolean reached lowering")
  | .error error =>
    if accepted then throw (IO.userError s!"{label}: {error}") else pure ()

def returnSource (ty value : String) : String :=
  "define " ++ ty ++ " @f() { entry: ret " ++ ty ++ " " ++ value ++ " }"

def binarySource (ty lhs rhs : String) : String :=
  "define " ++ ty ++ " @f() { entry: %x = xor " ++ ty ++ " " ++ lhs ++ ", " ++ rhs ++
    " ret " ++ ty ++ " %x }"

def phiSource (ty value : String) : String :=
  "define " ++ ty ++ " @f() { entry: br label %join join: %x = phi " ++ ty ++
    " [" ++ value ++ ", %entry] ret " ++ ty ++ " %x }"

def branchSource (condition : String) : String :=
  "define i1 @f() { entry: br i1 " ++ condition ++
    ", label %yes, label %no yes: ret i1 1 no: ret i1 0 }"

#eval show IO Unit from do
  for ty in ["i1", "i8", "i32"] do
    for value in ["true", "false", "1", "0"] do
      let accepted := ty == "i1" || value == "1" || value == "0"
      check s!"return {ty} {value}" (returnSource ty value) accepted
      check s!"binary lhs {ty} {value}" (binarySource ty value "0") accepted
      check s!"binary rhs {ty} {value}" (binarySource ty "0" value) accepted
      check s!"phi {ty} {value}" (phiSource ty value) accepted
  for value in ["true", "false", "1", "0"] do
    check s!"branch condition {value}" (branchSource value) true
  -- Boolean and numeric spellings still agree when repeated edges feed an i1 phi.
  check "repeated phi edges" "define i1 @f() {
    entry: br i1 true, label %join, label %join
    join: %x = phi i1 [true, %entry], [1, %entry] ret i1 %x }" true

end LLVMTypeResolutionTest
