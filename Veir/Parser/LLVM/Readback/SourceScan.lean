import Veir.Parser.LLVM.Readback.Numbering
import Veir.Parser.LLVM.Definitions

namespace Veir.LLVMReadback
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend Skeleton

/-- Symbolic evaluation of the decoder's binary-result filter at existing tree positions. -/
def scanResults (b : BlockPath) (ops : List Op) (start : Nat) : List ValueRef :=
  (ops.zipIdx start).filterMap fun (op, i) =>
    (reverseBinOp op.label.code).map fun _ => .result (b.child i) 0

theorem scanResults_append : scanResults b (xs ++ ys) start =
    scanResults b xs start ++ scanResults b ys (start + xs.length) := by
  simp only [scanResults, List.zipIdx_append, List.filterMap_append]

theorem scanResults_literals (b : BlockPath) (ty : LLType) (value : ResolvedValue) (start : Nat) :
    scanResults b (literalOps ty value).toList start = [] := by cases value <;> cases ty <;> rfl

theorem scanResults_instruction (path b : BlockPath) (defs : Array ValueRef) (next : Nat) :
    scanResults path (instructionOps defs b next inst) next =
      match inst with
      | .phi .. => []
      | .bin _ => [.result (path.child (next + tileSize inst - 1)) 0] := by
  cases inst with
  | phi => rfl
  | bin binary => cases binary with
    | bin code ty lhs rhs =>
      cases code <;> cases lhs <;> cases rhs <;>
        simp [instructionOps, literalOps, literalOpCount, tileSize, constant, leaf,
          scanResults, Skeleton.Operation.label, reverseBinOp, ofDialect, HasDialect.inject, Nat.add_assoc]

theorem scanResults_operands (path b : BlockPath) (defs : Array ValueRef)
    (inputs : List (LLType × ResolvedValue)) (next start : Nat) :
    scanResults path (operands defs b inputs next).2.2 start = [] := by
  induction inputs generalizing next start with
  | nil => rfl
  | cons input inputs ih =>
    obtain ⟨ty, value⟩ := input
    simp only [operands, scanResults_append, scanResults_literals, ih, List.nil_append]

theorem scanResults_terminator (path : BlockPath) (f : ResolvedFunction) (defs : Array ValueRef) (src next start : Nat) (term : ResolvedTerminator) :
    scanResults path (terminatorOps f defs src next term) start = [] := by
  cases term <;> simp only [terminatorOps, scanResults_append, scanResults_literals,
    scanResults_operands, List.nil_append] <;>
    simp [scanResults, leaf, Skeleton.Operation.label, reverseBinOp, ofDialect, HasDialect.inject]

/-- Phi-prefix ordering is exactly what makes argument-first decoder numbering
equal the existing source-order definition table. -/
theorem scanResults_instructions (ordered : insts.Pairwise
    (fun earlier later => later.phiType ≠ none → earlier.phiType ≠ none))
    (defs : Array ValueRef) (path b : BlockPath) (arg next : Nat) :
    ((List.range' arg (phiArguments insts).length).map (ValueRef.argument path)) ++
      scanResults path (instructions defs b insts next).2 next = blockDefinitions path insts arg next := by
  induction insts generalizing arg next with
  | nil => rfl
  | cons inst rest ih =>
    obtain ⟨prefixOrder, hrest⟩ := List.pairwise_cons.mp ordered
    cases inst with
    | phi ty incoming =>
      simpa [phiArguments, ResolvedInst.phiType, instructions, instructionOps,
        blockDefinitions, tileSize, List.range'_succ] using
        congrArg (List.cons (.argument path arg)) (ih hrest (arg + 1) next)
    | bin binary =>
      have noPhi : phiArguments rest = [] := List.filterMap_eq_nil_iff.mpr fun i hi => by
        have hn : i.phiType = none := Classical.byContradiction fun hp => prefixOrder i hi hp rfl
        simp [hn]
      have tail := ih hrest arg (next + tileSize (.bin binary))
      simp only [noPhi, List.length_nil, List.range'_zero, List.map_nil, List.nil_append] at tail
      have argsEmpty : phiArguments (.bin binary :: rest) = [] := by simpa only [phiArguments, List.filterMap_cons, ResolvedInst.phiType, Option.map_none] using noPhi
      simp only [argsEmpty, List.length_nil, List.range'_zero, List.map_nil, List.nil_append,
        instructions, scanResults_append, scanResults_instruction, instructionOps_length,
        List.singleton_append, blockDefinitions]
      exact congrArg (List.cons (.result (path.child (next + tileSize (.bin binary) - 1)) 0)) tail

end Veir.LLVMReadback
