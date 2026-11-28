import RefactorAudit.RoundTrip
import Experiment.LLVM.Tests.Fixtures
import RefactorAudit.NormalizedPhi.Examples

namespace Veir.LLVMFrontend.RoundTrip.Examples

open LLVMParserProp NameResolutionSketch LLVMSource SkeletonPrototype Fixtures

/-- Parameters, duplicate function occurrences, a loop with a forward SSA
reference, and repeated CFG edges with equal phi inputs. -/
def source : ResolvedModule :=
  ⟨[identitySource, identitySource, loopSource, NormalizedPhi.Examples.repeatedEdgeFunction 0]⟩

theorem source_domain : ModuleDomain source := by
  have loop : FunctionDomain loopSource := by
    apply functionDomain_iff.mpr
    refine ⟨by decide, ?_, ?_, ?_⟩
    · simp [loopSource, checkBlocks, collectBlockPredecessors,
        addPredecessor, checkPhi, ResolvedTerminator.successors, PhiInputsAgree]
      rfl
    · unfold PhiTypes; decide
    · unfold ConditionTypes; decide
  simpa [ModuleDomain, source] using
    And.intro (show FunctionDomain identitySource by decide)
      (And.intro loop NormalizedPhi.Examples.accepted)

def validated : ValidatedModule := ⟨source, source_domain⟩

theorem source_names : RoundTripDomain.PrintableNames source := by
  intro f hf
  simp only [source, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> decide

/-- Applies to arbitrary represented graphs, including embedded roots; the
fixture is not restricted to a fresh builder output. -/
theorem represented_fixture (h : Represents ctx root (expand validated)) :
    ∃ ctx' root', (LLVMParser.printLLVM ctx root >>= parseLower) = .ok (ctx', root') ∧
      RootedIso ctx root ctx' root' :=
  print_parseLower_round_trip validated h source_names

theorem constructed_fixture :
    ∃ ctx' root',
      (LLVMParser.printLLVM (lowerValidated validated).1 (lowerValidated validated).2 >>= parseLower) =
        .ok (ctx', root') ∧
      RootedIso (lowerValidated validated).1 (lowerValidated validated).2 ctx' root' :=
  represented_fixture (lowerValidated_represents validated)

def empty : ValidatedModule := ⟨⟨[]⟩, by intro f hf; cases hf⟩

theorem empty_fixture :
    ∃ ctx' root',
      (LLVMParser.printLLVM (lowerValidated empty).1 (lowerValidated empty).2 >>= parseLower) =
        .ok (ctx', root') ∧
      RootedIso (lowerValidated empty).1 (lowerValidated empty).2 ctx' root' :=
  print_parseLower_round_trip empty (lowerValidated_represents empty) (by intro f hf; cases hf)

#print axioms constructed_fixture
#print axioms empty_fixture

end Veir.LLVMFrontend.RoundTrip.Examples
