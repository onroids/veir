import Veir.Parser.LLVM.Validator
import Veir.Parser.LLVM.Closure

namespace Veir.LLVMFrontend

open NameResolutionSketch LLVMSource Skeleton

/-- Canonicalize and validate once, retaining its diagnostic or expanding the canonical source. -/
def validateAndExpand (m : ResolvedModule) : Except Diagnostic Op :=
  (validate m).map expand

theorem validateAndExpand_accepts :
    (∃ tree, validateAndExpand m = .ok tree) ↔ ModuleDomain m.normalizeLiterals := by
  rw [← validate_accepts]
  cases h : validate m <;> simp [validateAndExpand, h, Except.map]

theorem validateAndExpand_closed (h : validateAndExpand m = .ok tree) :
    ReferencesInBounds tree := by
  unfold validateAndExpand at h
  cases hv : validate m with
  | error => simp [hv, Except.map] at h
  | ok valid =>
    simp only [hv, Except.map, Except.ok.injEq] at h
    exact h ▸ expand_closed valid

#print axioms validateAndExpand_accepts
#print axioms validateAndExpand_closed

end Veir.LLVMFrontend
