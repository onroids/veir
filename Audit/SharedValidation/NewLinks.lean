import Audit.SharedValidation.NewCFG
import Audit.SharedValidation.Reference

/-! New-side only. All identities quantify over arbitrary raw sources and complete results. -/
namespace Veir.SharedValidationAudit.NewLinks
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend

theorem checkCFG_exact : LLVMFrontend.checkCFG = Frozen.checkCFG :=
  funext fun fi => funext fun f => NewCFG.checkCFG_exact fi f

theorem checkReferences_exact : LLVMFrontend.checkReferences = Frozen.checkReferences := rfl

theorem checkPhiTypes_exact : LLVMFrontend.checkPhiTypes = Frozen.checkPhiTypes := rfl

theorem checkConditionTypes_exact : LLVMFrontend.checkConditionTypes = Frozen.checkConditionTypes := rfl

theorem checkFunction_exact : LLVMFrontend.checkFunction = Frozen.checkFunction := by
  funext fi f
  simp only [LLVMFrontend.checkFunction, Frozen.checkFunction, checkCFG_exact,
    checkReferences_exact, checkPhiTypes_exact, checkConditionTypes_exact]

theorem checkModule_exact : LLVMFrontend.checkModule = Frozen.checkModule := by
  funext m
  simp only [LLVMFrontend.checkModule, Frozen.checkModule, checkFunction_exact]

theorem checker_sound : Frozen.CheckerSound := checker_sound_of_identity checkModule_exact

theorem checker_sound_exists : Nonempty Frozen.CheckerSound := ⟨checker_sound⟩

theorem validate_exact (m : ResolvedModule) :
    validate m = Frozen.validate checker_sound m := validate_of_identity checkModule_exact checker_sound m

theorem lowerResolved_exact (m : ResolvedModule) :
    lowerResolved m = Frozen.lowerResolved checker_sound m := lowerResolved_of_identity checkModule_exact checker_sound m

theorem parseAndLower_exact (src : String) :
    LLVMParser.parseAndLower src = Frozen.parseAndLower checker_sound src :=
  parseAndLower_of_identity checkModule_exact checker_sound src

#print axioms checkCFG_exact
#print axioms checkFunction_exact
#print axioms checkModule_exact
#print axioms checker_sound_exists
#print axioms validate_exact
#print axioms lowerResolved_exact
#print axioms parseAndLower_exact
end Veir.SharedValidationAudit.NewLinks
