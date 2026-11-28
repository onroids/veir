import Audit.CanonicalMigration.OldValidator

namespace Veir.CanonicalMigration.CheckerIdentity

theorem checkPhis_exact : Old.checkPhis = LLVMFrontend.checkPhis := by
  funext site preds insts next
  induction insts generalizing next with
  | nil => rfl
  | cons inst rest ih => cases inst <;> simp only [Old.checkPhis, LLVMFrontend.checkPhis, ih]

theorem predecessors_exact : Old.predecessors = LLVMFrontend.predecessors := rfl

theorem checkCFG_exact : Old.checkCFG = LLVMFrontend.checkCFG := by
  funext fi f
  simp only [Old.checkCFG, LLVMFrontend.checkCFG, predecessors_exact, checkPhis_exact]
  rfl

theorem checkReferences_exact : Old.checkReferences = LLVMFrontend.checkReferences := rfl
theorem checkPhiTypes_exact : Old.checkPhiTypes = LLVMFrontend.checkPhiTypes := rfl
theorem checkConditionTypes_exact : Old.checkConditionTypes = LLVMFrontend.checkConditionTypes := rfl

theorem checkFunction_exact : Old.checkFunction = LLVMFrontend.checkFunction := by
  funext fi f
  simp only [Old.checkFunction, LLVMFrontend.checkFunction, checkCFG_exact,
    checkReferences_exact, checkPhiTypes_exact, checkConditionTypes_exact]

theorem checkModule_exact : Old.checkModule = LLVMFrontend.checkModule := by
  funext m
  simp only [Old.checkModule, LLVMFrontend.checkModule, checkFunction_exact]

#print axioms checkModule_exact

end Veir.CanonicalMigration.CheckerIdentity
