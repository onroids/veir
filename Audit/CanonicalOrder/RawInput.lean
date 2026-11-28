import Audit.CanonicalOrder.Range

namespace Veir.FullCanonicalAudit
open NameResolutionSketch LLVMSource LLVMFrontend

/-- Every supported raw input has exactly the same expansion after either boundary normalizer.
No fixed-point premise is imposed on the raw input, and no graph allocation equality is asserted. -/
theorem raw_input_expansion (m : ResolvedModule)
    (h : ∀ f ∈ m.migrationNormalizeLiterals.funcs, FunctionDomain f) :
    rawExpansion m.migrationCanonicalize = rawExpansion m.migrationNormalizeLiterals := by
  have hc : ∀ f ∈ m.migrationCanonicalize.funcs, FunctionDomain f :=
    checkModule_ok.mp ((canonical_check m).trans (checkModule_ok.mpr h))
  exact rawExpansion_equiv hc h (canonical_module m)

#print axioms raw_input_expansion
end Veir.FullCanonicalAudit
