import Audit.CanonicalOrder.Checker

namespace Veir.FullCanonicalAudit.Extraction

theorem bindings_exact : Frozen.bindings = NameResolutionSketch.bindings := rfl
theorem resolveValue_exact : Frozen.resolveValue = NameResolutionSketch.resolveValue := rfl
theorem resolveBinInst_exact : Frozen.resolveBinInst = NameResolutionSketch.resolveBinInst := rfl
theorem resolveIncoming_exact : Frozen.resolveIncoming = NameResolutionSketch.resolveIncoming := rfl
theorem resolveInst_exact : Frozen.resolveInst = NameResolutionSketch.resolveInst := rfl
theorem resolveTerminator_exact : Frozen.resolveTerminator = NameResolutionSketch.resolveTerminator := rfl
theorem resolveBlock_exact : Frozen.resolveBlock = NameResolutionSketch.resolveBlock := rfl
theorem labelBindings_exact : Frozen.labelBindings = NameResolutionSketch.labelBindings := rfl
theorem valueBindings_exact : Frozen.valueBindings = NameResolutionSketch.valueBindings := rfl
theorem resolveFunction_exact : Frozen.resolveFunction = NameResolutionSketch.resolveFunction := rfl
theorem resolveModule_exact : Frozen.resolveModule = NameResolutionSketch.resolveModule := rfl
theorem checkPhis_exact : Frozen.checkPhis = LLVMFrontend.checkPhis := by
  funext site preds insts next
  induction insts generalizing next with
  | nil => rfl
  | cons inst rest ih => cases inst <;> simp only [Frozen.checkPhis, LLVMFrontend.checkPhis, ih]
theorem predecessors_exact : Frozen.predecessors = LLVMFrontend.predecessors := rfl
theorem checkCFG_exact : Frozen.checkCFG = LLVMFrontend.checkCFG := by
  funext fi f
  simp only [Frozen.checkCFG, LLVMFrontend.checkCFG, predecessors_exact, checkPhis_exact]
  rfl
theorem checkReferences_exact : Frozen.checkReferences = LLVMFrontend.checkReferences := rfl
theorem checkPhiTypes_exact : Frozen.checkPhiTypes = LLVMFrontend.checkPhiTypes := rfl
theorem checkConditionTypes_exact : Frozen.checkConditionTypes = LLVMFrontend.checkConditionTypes := rfl
theorem checkFunction_exact : Frozen.checkFunction = LLVMFrontend.checkFunction := by
  funext fi f
  simp only [Frozen.checkFunction, LLVMFrontend.checkFunction, checkCFG_exact,
    checkReferences_exact, checkPhiTypes_exact, checkConditionTypes_exact]
theorem checkModule_exact : Frozen.checkModule = LLVMFrontend.checkModule := by
  funext m
  simp only [Frozen.checkModule, LLVMFrontend.checkModule, checkFunction_exact]

#print axioms resolveModule_exact
#print axioms checkModule_exact

end Veir.FullCanonicalAudit.Extraction
