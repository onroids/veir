import RefactorAudit.NormalizedPhi.Transport
import RefactorAudit.NormalizedPhi.Resolution

namespace Veir.LLVMSource.NormalizedPhi.Examples
open LLVMParserProp NameResolutionSketch

def repeatedEdgeFunction (second : Int) : ResolvedFunction :=
  ⟨⟨.int 8, "f", []⟩, #[⟨[], .condBr (.intConst 1) 1 1⟩,
    ⟨[.phi (.int 8) [(0, .intConst 0), (0, .intConst second)]], .ret (.ref (.inst 0))⟩]⟩

theorem equivalent : (repeatedEdgeFunction 256).Equiv (repeatedEdgeFunction 0) :=
  EqModuloRenaming.equiv (by cbv)

theorem accepted : FunctionDomain (repeatedEdgeFunction 0) := by
  apply functionDomain_iff.mpr
  refine ⟨by decide, ?_, ?_, ?_⟩
  · simp [checkBlocks, repeatedEdgeFunction, collectBlockPredecessors, addPredecessor,
      ResolvedTerminator.successors, checkPhi, PhiInputsAgree]; rfl
  · unfold PhiTypes; decide
  · unfold ConditionTypes; decide

theorem rejected : ¬ FunctionDomain (repeatedEdgeFunction 256) := by
  intro h
  have checks := h.checkBlocks
  simp [checkBlocks, repeatedEdgeFunction, collectBlockPredecessors, addPredecessor,
    ResolvedTerminator.successors, checkPhi, PhiInputsAgree] at checks
  cases checks

theorem accepted_normalized : NormalizedPhis (repeatedEdgeFunction 0) := by
  simp [NormalizedPhis, repeatedEdgeFunction, ResolvedValue.normalize]

theorem rejected_not_normalized : ¬ NormalizedPhis (repeatedEdgeFunction 256) := by
  intro hn
  exact rejected (functionDomain_transport accepted equivalent hn)

/-- Successful resolution may repair raw phi agreement; validation itself is unchanged. -/
theorem resolves_repeated_phi :
    resolveInst (fun _ => some 0) (fun _ => none)
      (.phi (.int 8) [⟨.intConst 0, "entry"⟩, ⟨.intConst 256, "entry"⟩]) =
    some (.phi (.int 8) [(0, .intConst 0), (0, .intConst 0)]) := by decide

theorem resolves_i1_signed :
    resolveIncoming (fun _ => some 0) (fun _ => none) (.int 1) ⟨.intConst 1, "entry"⟩ =
    some (0, .intConst (-1)) := by decide

theorem resolved_i1_fixed : (ResolvedValue.intConst (-1)).normalize (.int 1) = .intConst (-1) := by decide

theorem module_transport :
    ModuleDomain ⟨[repeatedEdgeFunction 0]⟩ :=
  moduleDomain_transport (by simpa [ModuleDomain] using accepted)
    (ResolvesList.refl (fun f => EqModuloRenaming.equiv rfl) _)
    (by simpa [NormalizedModulePhis] using accepted_normalized)

#print axioms rejected_not_normalized
#print axioms resolves_repeated_phi
#print axioms resolves_i1_signed
#print axioms module_transport

end Veir.LLVMSource.NormalizedPhi.Examples
