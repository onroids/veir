import Audit.CanonicalMigration.Frontend

namespace Veir.CanonicalMigration.RawBoundary
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend

/-- Two distinct CFG edges from entry to the same phi block. -/
def duplicateEdges (a b : Int) : ResolvedModule :=
  ⟨[⟨⟨.int 8, "dup", []⟩, #[
    ⟨[], .condBr (.intConst 1) 1 1⟩,
    ⟨[.phi (.int 8) [(0, .intConst a), (0, .intConst b)]], .ret (.ref (.inst 0))⟩]⟩]⟩

def disagreement : Diagnostic := ⟨.phiAgreement, 0, "dup", some 1, some 0⟩

theorem old_wrapping_rejected :
    Old.checkModule (duplicateEdges 0 256) = .error disagreement := by cbv

theorem new_wrapping_accepted :
    ∃ valid, validate (duplicateEdges 0 256) = .ok valid := by
  apply validate_accepts.mpr
  have normalized : (duplicateEdges 0 256).normalizeLiterals = duplicateEdges 0 0 := by cbv
  rw [normalized]
  constructor
  · cbv
  · intro f hf
    simp only [duplicateEdges, List.mem_singleton] at hf
    subst f
    apply functionDomain_iff.mpr
    refine ⟨by decide, ?_, ?_, ?_⟩
    · simp [LLVMSource.checkBlocks, LLVMSource.collectBlockPredecessors,
        LLVMSource.addPredecessor, LLVMSource.checkPhi, ResolvedTerminator.successors, PhiInputsAgree]
      rfl
    · unfold PhiTypes; decide
    · unfold ConditionTypes; decide

theorem new_distinct_rejected :
    (validate (duplicateEdges 0 1)).map (fun _ => ()) = .error disagreement := by
  rw [validate_check]
  cbv

theorem i1_conventions :
    Old.signedPhiNormalize (.int 1) (.intConst 1) = .intConst (-1) ∧
    (ResolvedValue.intConst (-1)).normalize (.int 1) = .intConst 1 := by cbv

theorem i8_wrapping :
    (ResolvedValue.intConst 300).normalize (.int 8) = .intConst 44 := by cbv

#print axioms old_wrapping_rejected
#print axioms new_wrapping_accepted
#print axioms new_distinct_rejected
#print axioms i1_conventions
#print axioms i8_wrapping

end Veir.CanonicalMigration.RawBoundary
