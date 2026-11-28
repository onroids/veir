import RefactorAudit.NormalizedPhi.Transport

namespace Veir.LLVMSource.NormalizedPhi
open LLVMParserProp NameResolutionSketch

/-- Existing name resolution normalizes only phi literals at this boundary. -/
theorem resolvesInst_normalized (h : ResolvesInst labels values i r) : r.normalizePhiLiterals = r := by
  cases h with
  | bin => rfl
  | phi incoming =>
    rename_i ty inputs outputs
    change ResolvedInst.phi ty (outputs.map _) = ResolvedInst.phi ty outputs
    apply congrArg (ResolvedInst.phi ty)
    conv => rhs; rw [← List.map_id outputs]
    apply List.map_congr_left
    intro p hp
    obtain ⟨input, _, hr⟩ := incoming.mem_right hp
    obtain ⟨v, _, hv⟩ := hr.2
    obtain ⟨src, value⟩ := p
    apply Prod.ext
    · rfl
    · change value.normalize ty = value
      change v.normalize ty = value at hv
      rw [← hv, ResolvedValue.normalize_idem]

theorem resolveFunction_normalized (h : resolveFunction input = some f) : NormalizedPhis f := by
  have resolved := (resolveFunction_iff _ _).mp h
  intro b hb ty incoming hi
  obtain ⟨sourceBlock, _, hblock⟩ := resolved.2.2.mem_right hb
  obtain ⟨sourceInst, _, hinst⟩ := hblock.1.mem_right hi
  exact (ResolvedInst.phi.inj (resolvesInst_normalized hinst)).2

theorem resolveModule_normalized (h : resolveModule input = some m) : NormalizedModulePhis m := by
  intro f hf
  obtain ⟨source, _, hresolved⟩ := ((resolveModule_iff _ _).mp h).mem_right hf
  exact resolveFunction_normalized ((resolveFunction_iff _ _).mpr hresolved)

theorem resolvedModule_domain (hm : ModuleDomain m) (hr : resolveModule ast = some g)
    (he : g.Equiv m) : ModuleDomain g :=
  moduleDomain_transport hm he (resolveModule_normalized hr)

#print axioms resolveFunction_normalized
#print axioms resolveModule_normalized
#print axioms resolvedModule_domain

end Veir.LLVMSource.NormalizedPhi
