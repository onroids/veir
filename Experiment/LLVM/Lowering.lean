import Experiment.LLVM.Frontend
import Experiment.Skeleton.Build

/-! Compose source validation, total expansion and the generic graph builder.
The result represents the expanded source. Equivalence with the existing LLVM
graph specification has been checked in external migration evidence. Default
importer integration and the graph print/parse round trip remain separate tasks. -/

namespace Veir.LLVMFrontend

open NameResolutionSketch LLVMSource SkeletonPrototype

/-- A validated source expands to a closed skeleton and builds a well-formed graph. -/
def lowerValidated (m : ValidatedModule) : WfIRContext OpCode × OperationPtr :=
  Builder.build (expand m) (expand_closed m)

/-- Preserve located source errors; successful validation feeds the total pipeline. -/
def lowerResolved (m : ResolvedModule) : Except Diagnostic (WfIRContext OpCode × OperationPtr) :=
  (validate m).map lowerValidated

theorem lowerValidated_represents (m : ValidatedModule) :
    Represents (lowerValidated m).1 (lowerValidated m).2 (expand m) :=
  Builder.build_spec (expand m) (expand_closed m)

theorem lowerResolved_accepts :
    (∃ graph, lowerResolved m = .ok graph) ↔ ModuleDomain m := by
  rw [← validate_accepts]
  cases h : validate m <;> simp [lowerResolved, h, Except.map]

/-- Every successful graph represents the expansion of the exact input source. -/
theorem lowerResolved_sound (h : lowerResolved m = .ok graph) :
    ∃ valid : ValidatedModule, valid.val = m ∧
      Represents graph.1 graph.2 (expand valid) := by
  unfold lowerResolved at h
  cases hv : validate m with
  | error => simp [hv, Except.map] at h
  | ok valid =>
    simp only [hv, Except.map, Except.ok.injEq] at h
    exact ⟨valid, validate_preserves hv, h ▸ lowerValidated_represents valid⟩

#print axioms lowerValidated_represents
#print axioms lowerResolved_accepts
#print axioms lowerResolved_sound

end Veir.LLVMFrontend
