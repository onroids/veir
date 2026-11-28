import Audit.SharedValidation.Reference

/-! Old-side only: compile against the frozen83662200 provider. -/
namespace Veir.SharedValidationAudit.OldLinks
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend

theorem checkPhi_exact : LLVMSource.checkPhi = Frozen.checkPhi := by
  funext preds insts
  induction insts with
  | nil => rfl
  | cons i xs ih => cases i <;> simp only [LLVMSource.checkPhi, Frozen.checkPhi, ih]

theorem addPredecessor_exact : LLVMSource.addPredecessor = Frozen.addPredecessor := rfl

theorem collectBlockPredecessors_exact : LLVMSource.collectBlockPredecessors = Frozen.collectBlockPredecessors := rfl

theorem checkBlocks_exact : LLVMSource.checkBlocks = Frozen.checkBlocks := by
  funext f
  simp only [LLVMSource.checkBlocks, Frozen.checkBlocks, checkPhi_exact]
  rfl

theorem checkPhis_exact : LLVMFrontend.checkPhis = Frozen.checkPhis := by
  funext site preds insts next
  induction insts generalizing next with
  | nil => rfl
  | cons i xs ih => cases i <;> simp only [LLVMFrontend.checkPhis, Frozen.checkPhis, ih]

theorem predecessors_exact : LLVMFrontend.predecessors = Frozen.predecessors := rfl

theorem checkCFG_exact : LLVMFrontend.checkCFG = Frozen.checkCFG := by
  funext fi f
  simp only [LLVMFrontend.checkCFG, Frozen.checkCFG, checkPhis_exact, predecessors_exact]
  rfl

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

#print axioms checkBlocks_exact
#print axioms checkCFG_exact
#print axioms checkFunction_exact
#print axioms checkModule_exact
#print axioms checker_sound_exists
#print axioms validate_exact
#print axioms lowerResolved_exact
#print axioms parseAndLower_exact
end Veir.SharedValidationAudit.OldLinks
