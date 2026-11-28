import Audit.CanonicalOrder.Canonical
import Audit.CanonicalOrder.Passes

namespace Veir.FullCanonicalAudit
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend

private theorem paired_map (xs : List α) (F : α → β) (G : α → γ)
    (h : ∀ x, R (F x) (G x)) : ResolvesList R (xs.map F) (xs.map G) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (h x) ih

theorem canonical_inst (i : ResolvedInst) :
    i.migrationCanonicalize.migrationEquiv i.normalizeLiterals := by
  cases i with
  | bin => rfl
  | phi => exact ⟨rfl, MigrationPhiInputs.sort_perm _⟩

theorem canonical_block (b : ResolvedBlock) (ret : LLType) :
    (b.migrationCanonicalize ret).migrationEquiv (b.normalizeLiterals ret) :=
  ⟨paired_map _ _ _ canonical_inst, rfl⟩

theorem canonical_function (f : ResolvedFunction) :
    f.migrationCanonicalize.migrationEquiv f.migrationNormalizeLiterals := by
  constructor
  · simp [ResolvedFunction.migrationEraseLocalNames, ResolvedFunction.migrationCanonicalize,
      ResolvedFunction.migrationNormalizeLiterals, migrationCanonicalParams]
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp
  · simpa only [ResolvedFunction.migrationCanonicalize, ResolvedFunction.migrationNormalizeLiterals,
      Array.toList_map] using paired_map f.blocks.toList
      (fun b => b.migrationCanonicalize f.header.retType)
      (fun b => b.normalizeLiterals f.header.retType) (fun b => canonical_block b _)

theorem canonical_module (m : ResolvedModule) :
    m.migrationCanonicalize.migrationEquiv m.migrationNormalizeLiterals :=
  paired_map _ _ _ canonical_function

/-- Exact first located diagnostic, for every raw module, including invalid ones. -/
theorem canonical_check (m : ResolvedModule) :
    checkModule m.migrationCanonicalize = checkModule m.migrationNormalizeLiterals :=
  checkModule_equiv (canonical_module m)

@[simp] theorem literal_after_canonical_function (f : ResolvedFunction) :
    f.migrationCanonicalize.migrationNormalizeLiterals = f.migrationCanonicalize := by
  simp [ResolvedFunction.migrationNormalizeLiterals, ResolvedFunction.migrationCanonicalize,
    Array.map_map, Function.comp_def]

@[simp] theorem literal_after_canonical_module (m : ResolvedModule) :
    m.migrationCanonicalize.migrationNormalizeLiterals = m.migrationCanonicalize := by
  simp [ResolvedModule.migrationNormalizeLiterals, ResolvedModule.migrationCanonicalize,
    List.map_map, Function.comp_def]

#print axioms canonical_check
#print axioms literal_after_canonical_module
end Veir.FullCanonicalAudit
