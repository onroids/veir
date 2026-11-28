import Audit.CanonicalMigration.OldValidator

/-! Compile ONLY against the old frozen M provider. The new-side overlay excludes this module. -/
namespace Veir.CanonicalMigration.ExtractionAudit

theorem bindings_exact : Old.bindings = NameResolutionSketch.bindings := rfl
theorem resolveValue_exact : Old.resolveValue = NameResolutionSketch.resolveValue := rfl
theorem resolveBinInst_exact : Old.resolveBinInst = NameResolutionSketch.resolveBinInst := rfl
theorem signedPhiNormalize_exact : Old.signedPhiNormalize = NameResolutionSketch.ResolvedValue.normalize := rfl
theorem resolveIncoming_exact : Old.resolveIncoming = NameResolutionSketch.resolveIncoming := rfl
theorem resolveInst_exact : Old.resolveInst = NameResolutionSketch.resolveInst := rfl
theorem resolveTerminator_exact : Old.resolveTerminator = NameResolutionSketch.resolveTerminator := rfl
theorem resolveBlock_exact : Old.resolveBlock = NameResolutionSketch.resolveBlock := rfl
theorem labelBindings_exact : Old.labelBindings = NameResolutionSketch.labelBindings := rfl
theorem valueBindings_exact : Old.valueBindings = NameResolutionSketch.valueBindings := rfl
theorem resolveFunction_exact : Old.resolveFunction = NameResolutionSketch.resolveFunction := rfl
theorem resolveModule_exact : Old.resolveModule = NameResolutionSketch.resolveModule := rfl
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

#print axioms signedPhiNormalize_exact
#print axioms resolveModule_exact
#print axioms checkFunction_exact
#print axioms checkModule_exact

end Veir.CanonicalMigration.ExtractionAudit
