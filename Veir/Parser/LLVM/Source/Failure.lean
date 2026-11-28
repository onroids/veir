/-! Shared source-validation failures and public diagnostics. -/

namespace Veir.LLVMFrontend

inductive Clause where
  | missingEntry | entryPhi | entrySuccessor | successorBounds
  | phiOrder | phiPredecessors | phiAgreement
  | references | phiTypes | conditionTypes
  deriving Repr, DecidableEq

/-- One mapping from named failures to existing, useful lowering messages. -/
def Clause.message : Clause → String
  | .missingEntry => "function has no entry block"
  | .entryPhi => "phi in entry block"
  | .entrySuccessor => "branch to the entry block"
  | .successorBounds => "invalid branch destination"
  | .phiOrder => "phi follows a non-phi instruction"
  | .phiPredecessors => "phi incoming blocks do not match the predecessor edges"
  | .phiAgreement => "phi has different values for edges from the same predecessor"
  | .references => "undefined value"
  | .phiTypes => "phi incoming value has the wrong type"
  | .conditionTypes => "branch condition must be i1"

/-- All positions are zero-based. Instruction position `insts.length` denotes the
terminator. Function index disambiguates repeated or empty function names. -/
structure Diagnostic where
  clause : Clause
  functionIndex : Nat
  functionName : String
  block : Option Nat := none
  instruction : Option Nat := none
  deriving Repr, DecidableEq

def Diagnostic.render (d : Diagnostic) : String :=
  let location := s!"function {d.functionIndex} ({d.functionName})" ++
    (d.block.map (s!", block {·}")).getD "" ++
    (d.instruction.map (s!", instruction {·}")).getD ""
  s!"{location}: {d.clause.message}"

end Veir.LLVMFrontend

namespace Veir.LLVMSource

/-- A source check knows its clause and local position. The validator adds the
function index and name to produce a public diagnostic. Positions are zero-based;
`insts.length` denotes a terminator. -/
structure Failure where
  clause : LLVMFrontend.Clause
  block : Option Nat := none
  instruction : Option Nat := none
  deriving Repr, DecidableEq

end Veir.LLVMSource
