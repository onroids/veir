import Veir.Parser.LLVM.Frontend

/-! Runtime assertions compare diagnostic clauses, complete locations and message
text. This is separate from the inherited 38-case acceptance-only rejection test. -/

namespace Veir.LLVMFrontend.DiagnosticTests

open LLVMParserProp NameResolutionSketch

private def header : FuncHeader := ⟨.int 32, "test", [⟨.int 32, "x"⟩]⟩
private def source (blocks : Array ResolvedBlock) : ResolvedFunction := ⟨header, blocks⟩
private def literal : ResolvedValue := .intConst 0
private def ret : ResolvedBlock := ⟨[], .ret literal⟩
private def binary (lhs rhs : ResolvedValue := literal) : ResolvedInst :=
  .bin (.bin .xor (.int 32) lhs rhs)

def identity : ResolvedFunction := source #[⟨[], .ret (.ref (.param 0))⟩]
def forward : ResolvedFunction := source #[
  ⟨[binary (.ref (.inst 1)), binary (.intConst 4)], .ret (.ref (.inst 0))⟩]
def loop : ResolvedFunction := source #[⟨[], .br 1⟩,
  ⟨[.phi (.int 32) [(0, literal), (1, .ref (.inst 1))],
    binary (.ref (.inst 0)) (.intConst 1)], .br 1⟩]
def duplicate : ResolvedFunction := source #[⟨[], .condBr (.intConst 7) 1 1⟩,
  ⟨[.phi (.int 32) [(0, .intConst 5), (0, .intConst 5)]], .ret (.ref (.inst 0))⟩]
def permissive : ResolvedFunction :=
  ⟨⟨.int 16, "odd name", [⟨.int 64, "x"⟩]⟩,
    #[⟨[binary (.ref (.param 0))], .ret (.ref (.inst 0))⟩]⟩
def zeroWidth : ResolvedFunction := ⟨⟨.int 0, "", []⟩, #[⟨[], .ret (.intConst (-300))⟩]⟩
def rawDisagreement : ResolvedFunction := source #[⟨[], .condBr (.intConst 1) 1 1⟩,
  ⟨[.phi (.int 8) [(0, .intConst 0), (0, .intConst 1)]], .ret literal⟩]
def wrongPhiType : ResolvedFunction := source #[⟨[], .br 1⟩,
  ⟨[.phi (.int 8) [(0, .ref (.param 0))]], .ret literal⟩]
def wrongConditionType : ResolvedFunction := source #[⟨[], .condBr (.ref (.param 0)) 1 1⟩, ret]

structure Rejection where
  name : String
  function : ResolvedFunction
  clause : Clause
  block : Option Nat
  instruction : Option Nat
  text : String

private def rejected : List Rejection := [
  ⟨"no entry", source #[], .missingEntry, none, none, "function has no entry block"⟩,
  ⟨"entry phi", source #[⟨[binary, .phi (.int 32) []], .ret literal⟩],
    .entryPhi, some 0, some 1, "phi in entry block"⟩,
  ⟨"entry backedge", source #[⟨[], .br 1⟩, ⟨[], .br 0⟩],
    .entrySuccessor, some 1, some 0, "branch to the entry block"⟩,
  ⟨"missing branch target", source #[⟨[], .br 2⟩],
    .successorBounds, some 0, some 0, "invalid branch destination"⟩,
  ⟨"late phi", source #[⟨[], .br 1⟩, ⟨[binary, .phi (.int 32) [(0, literal)]], .ret literal⟩],
    .phiOrder, some 1, some 1, "phi follows a non-phi instruction"⟩,
  ⟨"missing phi edge", source #[⟨[], .br 1⟩, ⟨[.phi (.int 32) []], .ret literal⟩],
    .phiPredecessors, some 1, some 0, "phi incoming blocks do not match the predecessor edges"⟩,
  ⟨"duplicate edge multiplicity", source #[⟨[], .condBr (.intConst 1) 1 1⟩,
      ⟨[.phi (.int 32) [(0, literal)]], .ret literal⟩],
    .phiPredecessors, some 1, some 0, "phi incoming blocks do not match the predecessor edges"⟩,
  ⟨"invalid phi predecessor", source #[⟨[], .br 1⟩, ⟨[.phi (.int 32) [(8, literal)]], .ret literal⟩],
    .phiPredecessors, some 1, some 0, "phi incoming blocks do not match the predecessor edges"⟩,
  ⟨"raw i8 disagreement", rawDisagreement, .phiAgreement, some 1, some 0,
    "phi has different values for edges from the same predecessor"⟩,
  ⟨"undefined binary lhs", source #[⟨[binary (.ref (.inst 1))], .ret literal⟩],
    .references, some 0, some 0, "undefined value"⟩,
  ⟨"undefined binary rhs", source #[⟨[binary literal (.ref (.param 1))], .ret literal⟩],
    .references, some 0, some 0, "undefined value"⟩,
  ⟨"undefined return", source #[⟨[binary], .ret (.ref (.inst 1))⟩],
    .references, some 0, some 1, "undefined value"⟩,
  ⟨"undefined phi input", source #[⟨[], .br 1⟩,
      ⟨[.phi (.int 32) [(0, .ref (.inst 1))]], .ret literal⟩],
    .references, some 1, some 0, "undefined value"⟩,
  ⟨"undefined condition", source #[⟨[], .condBr (.ref (.inst 0)) 1 1⟩, ret],
    .references, some 0, some 0, "undefined value"⟩,
  ⟨"phi input type", wrongPhiType, .phiTypes, some 1, some 0,
    "phi incoming value has the wrong type"⟩,
  ⟨"condition type", wrongConditionType, .conditionTypes, some 0, some 0,
    "branch condition must be i1"⟩]

private def accepted : List (String × ResolvedModule) := [
  ("empty module", ⟨[]⟩), ("identity", ⟨[identity]⟩), ("forward definition", ⟨[forward]⟩),
  ("loop/backedge reference", ⟨[loop]⟩), ("duplicate edges and raw agreement", ⟨[duplicate]⟩),
  ("unchecked binary/return types", ⟨[permissive]⟩), ("zero width and arbitrary literal", ⟨[zeroWidth]⟩),
  ("unreachable empty block", ⟨[source #[ret, ret]]⟩),
  ("unreachable phi with no edges", ⟨[source #[ret, ⟨[.phi (.int 32) []], .ret literal⟩]]⟩),
  ("duplicate function names", ⟨[identity, forward, loop, duplicate]⟩)]

theorem missing_entry_diagnostic : checkFunction 0 (source #[]) =
    .error ⟨.missingEntry, 0, "test", none, none⟩ := by cbv

theorem raw_agreement_diagnostic : checkFunction 0 rawDisagreement =
    .error ⟨.phiAgreement, 0, "test", some 1, some 0⟩ := by cbv

-- Multi-fault cases pin pass priority as well as the reported local position.
theorem entry_phi_before_successors : checkFunction 0
    (source #[⟨[binary, .phi (.int 32) []], .br 0⟩]) =
    .error ⟨.entryPhi, 0, "test", some 0, some 1⟩ := by cbv

theorem all_successors_before_phis : checkFunction 0
    (source #[⟨[], .br 1⟩, ⟨[binary, .phi (.int 32) []], .ret literal⟩,
      ⟨[binary], .br 8⟩]) =
    .error ⟨.successorBounds, 0, "test", some 2, some 1⟩ := by cbv

theorem conditional_edge_order : checkFunction 0
    (source #[⟨[], .condBr literal 8 0⟩]) =
    .error ⟨.successorBounds, 0, "test", some 0, some 0⟩ := by cbv

theorem entry_destination_before_bounds : LLVMSource.addPredecessor 0 0 #[] =
    .error ⟨.entrySuccessor, none, none⟩ := by cbv

theorem predecessor_mismatch_before_agreement : checkFunction 0
    (source #[⟨[], .br 1⟩,
      ⟨[.phi (.int 32) [(0, literal), (0, .intConst 1)]], .ret literal⟩]) =
    .error ⟨.phiPredecessors, 0, "test", some 1, some 0⟩ := by cbv

theorem first_later_phi_position : checkFunction 0
    (source #[⟨[], .br 1⟩,
      ⟨[.phi (.int 32) [(0, literal)], binary, binary,
        .phi (.int 32) [], .phi (.int 32) []], .ret literal⟩]) =
    .error ⟨.phiOrder, 0, "test", some 1, some 3⟩ := by cbv

theorem wrong_phi_type_outside_domain : ¬ LLVMSource.FunctionDomain wrongPhiType := by
  intro h
  have ht := (LLVMSource.functionDomain_iff.mp h).2.2.1
  simp [LLVMSource.PhiTypes, LLVMSource.PhiInstructionTyped,
    ResolvedFunction.HasType, ResolvedFunction.valueType, wrongPhiType, source, header] at ht

theorem wrong_condition_type_outside_domain : ¬ LLVMSource.FunctionDomain wrongConditionType := by
  intro h
  have ht := (LLVMSource.functionDomain_iff.mp h).2.2.2
  simp [LLVMSource.ConditionTypes, LLVMSource.ConditionTyped,
    ResolvedFunction.HasType, ResolvedFunction.valueType, wrongConditionType, source, header] at ht

#eval (do
  for (name, m) in accepted do
    match validate m with
    | .error d => throw (IO.userError s!"FAIL accept {name}: {d.render}")
    | .ok checked =>
      unless checked.val == m.canonicalize do throw (IO.userError s!"FAIL canonical source {name}")
      match validateAndExpand m with
      | .error d => throw (IO.userError s!"FAIL expansion boundary {name}: {d.render}")
      | .ok _ => IO.println s!"PASS accept {name}"
  for t in rejected do
    -- The valid prefix deliberately has the same function name: the failing index must be 1.
    let m : ResolvedModule := ⟨[identity, t.function]⟩
    let expected : Diagnostic := ⟨t.clause, 1, t.function.header.name, t.block, t.instruction⟩
    match validate m with
    | .ok _ => throw (IO.userError s!"FAIL reject {t.name}: accepted")
    | .error actual =>
      unless actual == expected do
        throw (IO.userError s!"FAIL location {t.name}: {repr actual}, expected {repr expected}")
      unless actual.clause.message == t.text do
        throw (IO.userError s!"FAIL message {t.name}: {actual.clause.message}")
      -- The shared CFG checker supplies the same clause without function context.
      match LLVMSource.checkBlocks t.function with
      | .error failure =>
        unless failure.clause.message == actual.clause.message do
          throw (IO.userError s!"FAIL CFG text {t.name}: {failure.clause.message}")
      | .ok () => pure ()
      IO.println s!"PASS reject {t.name}: {actual.render}"
  IO.println s!"SUMMARY accepted={accepted.length} rejected={rejected.length}; diagnostics/locations/text verified"
  : IO Unit)

#print axioms missing_entry_diagnostic
#print axioms raw_agreement_diagnostic
#print axioms wrong_phi_type_outside_domain
#print axioms wrong_condition_type_outside_domain

end Veir.LLVMFrontend.DiagnosticTests
