import RefactorAudit.Reimport

/-! External end-to-end correctness proof. The supported graph domain is a
validated source expansion with printable global names. It does not assume
that printing or reparsing succeeds. Migration-only dependencies remain here,
outside the maintained tree, pending direct decoder readback proofs. -/
namespace Veir.LLVMFrontend.RoundTrip

open LLVMParserProp NameResolutionSketch LLVMSource SkeletonPrototype
variable {ctx : WfIRContext OpCode} {root : OperationPtr}

/-- Structural support and lexical names, independent of decoder success. -/
def PrintableModule (ctx : WfIRContext OpCode) (root : OperationPtr) : Prop :=
  ∃ m : ValidatedModule,
    Represents ctx root (expand m) ∧ RoundTripDomain.PrintableNames m.val

theorem printable_round_trip (h : PrintableModule ctx root) :
    ∃ (ctx' : WfIRContext OpCode) (root' : OperationPtr),
      (LLVMParser.printLLVM ctx root >>= parseLower) = .ok (ctx', root') ∧
      RootedIso ctx root ctx' root' := by
  obtain ⟨m, represented, names⟩ := h
  exact print_parseLower_round_trip m represented names

#print axioms print_parseLower_round_trip
#print axioms printable_round_trip

end Veir.LLVMFrontend.RoundTrip
