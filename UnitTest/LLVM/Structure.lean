import Veir.Parser.LLVM.Frontend
import UnitTest.LLVM.Fixtures

/-! Exact structural/location equations use extracted pure fixtures and leaf/property
constructors. They do not independently verify every default or materialized graph. -/

namespace Veir.LLVMFrontend.StructuralTests

open LLVMParserProp NameResolutionSketch
open LLVMSource Skeleton LLVMFrontend.Fixtures

theorem constant_accepted : FunctionDomain constantSource := by exact of_decide_eq_true (by cbv)
theorem identity_accepted : FunctionDomain identitySource := by exact of_decide_eq_true (by cbv)
theorem loop_accepted : FunctionDomain loopSource := by
  apply functionDomain_iff.mpr
  refine ⟨by decide, ?_, ?_, ?_⟩
  · simp [loopSource, LLVMSource.checkBlocks, LLVMSource.collectBlockPredecessors,
      LLVMSource.addPredecessor, LLVMSource.checkPhi, ResolvedTerminator.successors,
      PhiInputsAgree, Except.mapError, pure, Except.pure, bind, Except.bind]
  · unfold PhiTypes; decide
  · unfold ConditionTypes; decide
theorem forward_accepted : FunctionDomain forwardSource := by exact of_decide_eq_true (by cbv)
theorem duplicate_accepted : FunctionDomain duplicateSource := by
  apply functionDomain_iff.mpr
  refine ⟨by decide, ?_, ?_, ?_⟩
  · simp [duplicateSource, LLVMSource.checkBlocks, LLVMSource.collectBlockPredecessors,
      LLVMSource.addPredecessor, LLVMSource.checkPhi, ResolvedTerminator.successors,
      PhiInputsAgree, Except.mapError, pure, Except.pure, bind, Except.bind]
  · unfold PhiTypes; decide
  · unfold ConditionTypes; decide
theorem permissive_accepted : FunctionDomain permissiveSource := by exact of_decide_eq_true (by cbv)

def zeroWidthSource : ResolvedFunction :=
  ⟨⟨.int 0, "zero", []⟩, #[⟨[], .ret (.intConst 300)⟩]⟩

theorem zero_width_accepted : FunctionDomain zeroWidthSource := by exact of_decide_eq_true (by cbv)

def rawDisagreementSource : ResolvedFunction :=
  ⟨⟨.int 8, "raw", []⟩, #[⟨[], .condBr (.intConst 1) 1 1⟩,
    ⟨[.phi (.int 8) [(0, .intConst 0), (0, .intConst 1)]], .ret (.ref (.inst 0))⟩]⟩

theorem raw_disagreement_rejected : ¬ FunctionDomain rawDisagreementSource := by
  intro h
  have hc := h.checkBlocks
  simp [rawDisagreementSource, LLVMSource.checkBlocks, LLVMSource.collectBlockPredecessors,
    LLVMSource.addPredecessor, LLVMSource.checkPhi, ResolvedTerminator.successors,
    PhiInputsAgree, Except.mapError, pure, Except.pure, bind, Except.bind] at hc
theorem empty_body_rejected : ¬ FunctionDomain ⟨constantSource.header, #[]⟩ := by exact of_decide_eq_true (by cbv)
theorem missing_reference_rejected : ¬ FunctionDomain
    ⟨constantSource.header, #[⟨[], .ret (.ref (.inst 0))⟩]⟩ := by exact of_decide_eq_true (by cbv)
theorem wrong_phi_reference_type_rejected : ¬ FunctionDomain
    ⟨identitySource.header, #[⟨[], .br 1⟩,
      ⟨[.phi (.int 8) [(0, .ref (.param 0))]], .ret (.intConst 0)⟩]⟩ := by
  intro h
  have ht := (functionDomain_iff.mp h).2.2.1
  simp [PhiTypes, PhiInstructionTyped, ResolvedFunction.HasType,
    ResolvedFunction.valueType, identitySource] at ht
theorem wrong_condition_type_rejected : ¬ FunctionDomain
    ⟨identitySource.header, #[⟨[], .condBr (.ref (.param 0)) 1 1⟩,
      ⟨[], .ret (.intConst 0)⟩]⟩ := by
  intro h
  have ht := (functionDomain_iff.mp h).2.2.2
  simp [ConditionTypes, ConditionTyped, ResolvedFunction.HasType,
    ResolvedFunction.valueType, identitySource] at ht

theorem constant_expected : function constantSource = constantTree [] := by cbv
theorem identity_expected : function identitySource = identityTree [] := by cbv
theorem loop_definitions : definitionLocations loopSource =
    #[argument [] 1 0, result [] 1 1] := by cbv
theorem loop_expected : function loopSource = loopTree [] := by cbv
theorem forward_definitions : definitionLocations forwardSource =
    #[result [] 0 1, result [] 0 4] := by cbv
theorem forward_expected : function forwardSource = forwardTree [] := by cbv
theorem duplicate_definitions : definitionLocations duplicateSource = #[argument [] 1 0] := by cbv
theorem duplicate_expected : function duplicateSource = duplicateTree [] := by cbv

theorem loop_rebased : rebase [⟨0, 0, 2⟩] (function loopSource) =
    loopTree [⟨0, 0, 2⟩] := by cbv
theorem duplicate_rebased : rebase [⟨0, 0, 3⟩] (function duplicateSource) =
    duplicateTree [⟨0, 0, 3⟩] := by cbv

theorem combined_domain : ModuleDomain ⟨[loopSource, duplicateSource]⟩ := by
  exact ⟨by cbv, by simpa using And.intro loop_accepted duplicate_accepted⟩

theorem module_expected : expand ⟨⟨[loopSource, duplicateSource]⟩, combined_domain⟩ =
    moduleOp [loopTree [⟨0, 0, 0⟩], duplicateTree [⟨0, 0, 1⟩]] := by cbv

theorem cross_block_definitions : definitionLocations crossBlockSource =
    #[result [] 0 2, argument [] 1 0, result [] 1 1] := by cbv

theorem cross_block_entry_edge : ((function crossBlockSource).at [⟨0, 0, 3⟩]).map
    (·.label.operands) = some #[result [] 0 2] := by cbv

theorem cross_block_backedge : ((function crossBlockSource).at [⟨0, 1, 2⟩]).map
    (·.label.operands) = some #[result [] 1 1] := by cbv

/- An executable assertion exercises the compiled decision procedure and proof erasure. -/
#eval (do
  let accepted := [constantSource, identitySource, loopSource, forwardSource, duplicateSource,
    permissiveSource, zeroWidthSource]
  unless (validateAndExpand ⟨accepted⟩).toOption.isSome do throw (IO.userError "valid module rejected")
  if (validateAndExpand ⟨[rawDisagreementSource]⟩).toOption.isSome then
    throw (IO.userError "raw phi disagreement accepted")
  : IO Unit)

#print axioms loop_accepted
#print axioms forward_accepted
#print axioms duplicate_accepted
#print axioms permissive_accepted
#print axioms zero_width_accepted
#print axioms raw_disagreement_rejected
#print axioms loop_expected
#print axioms forward_expected
#print axioms duplicate_expected
#print axioms loop_rebased
#print axioms duplicate_rebased
#print axioms module_expected

end Veir.LLVMFrontend.StructuralTests
