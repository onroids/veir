import Audit.CanonicalOrder.RelationFacts
import Veir.Parser.LLVM.Validator

namespace Veir.FullCanonicalAudit
open LLVMParserProp NameResolutionSketch LLVMSource LLVMSource.MigrationEquivalence LLVMFrontend

theorem forM_zip_eq {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : ResolvesList R xs ys)
    (F : α × Nat → Except ε Unit) (G : β × Nat → Except ε Unit)
    (step : ∀ a b i, R a b → F (a, i) = G (b, i)) (offset : Nat := 0) :
    (xs.zipIdx offset).forM F = (ys.zipIdx offset).forM G := by
  induction h generalizing offset with
  | nil => rfl
  | @cons a b xs ys hab _ ih =>
    change (F (a, offset) >>= fun _ => (xs.zipIdx (offset + 1)).forM F) =
      (G (b, offset) >>= fun _ => (ys.zipIdx (offset + 1)).forM G)
    rw [step a b offset hab, ih]

theorem foldlM_zip_eq {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : ResolvesList R xs ys)
    (F : σ → α × Nat → Except ε σ) (G : σ → β × Nat → Except ε σ)
    (step : ∀ s a b i, R a b → F s (a, i) = G s (b, i)) (initial : σ) (offset : Nat := 0) :
    (xs.zipIdx offset).foldlM F initial = (ys.zipIdx offset).foldlM G initial := by
  induction h generalizing offset initial with
  | nil => rfl
  | @cons a b xs ys hab _ ih =>
    simp only [List.zipIdx_cons, List.foldlM_cons, step initial a b offset hab, ih]

theorem phiAgreement_perm (h : xs.Perm ys) : PhiInputsAgree xs ↔ PhiInputsAgree ys := by
  constructor
  · intro agree a ha b hb same
    exact agree a (h.mem_iff.mpr ha) b (h.mem_iff.mpr hb) same
  · intro agree a ha b hb same
    exact agree a (h.mem_iff.mp ha) b (h.mem_iff.mp hb) same

theorem inst_symm {a b : ResolvedInst} (h : a.migrationEquiv b) : b.migrationEquiv a := by
  cases a <;> cases b <;> simp_all [ResolvedInst.migrationEquiv, eq_comm, List.perm_comm]

theorem phi_any (h : ResolvesList ResolvedInst.migrationEquiv xs ys) :
    xs.any (·.phiType.isSome) = ys.any (·.phiType.isSome) := by
  have tags := h.map_eq (fun _ _ hi => inst_phiType hi)
  simpa only [List.any_map, Function.comp_def] using congrArg (fun zs => zs.any Option.isSome) tags

theorem phi_findIdx (h : ResolvesList ResolvedInst.migrationEquiv xs ys) :
    xs.findIdx (·.phiType.isSome) = ys.findIdx (·.phiType.isSome) := by
  have tags := h.map_eq (fun _ _ hi => inst_phiType hi)
  simpa only [List.findIdx_map, Function.comp_def] using congrArg (List.findIdx Option.isSome) tags

theorem checkPhis_equiv (h : ResolvesList ResolvedInst.migrationEquiv xs ys) :
    checkPhis site preds xs next = checkPhis site preds ys next := by
  induction h generalizing next with
  | nil => rfl
  | @cons a b xs ys hab ht ih =>
    cases a <;> cases b <;> simp only [ResolvedInst.migrationEquiv] at hab
    · simp only [checkPhis, phi_any ht, phi_findIdx ht]
    · cases hab
    · cases hab
    · obtain ⟨rfl, hp⟩ := hab
      have sorted := mergeSort_nat_eq_iff_perm.mpr (hp.map Prod.fst)
      simp only [checkPhis, sorted, phiAgreement_perm hp, ih]

#print axioms checkPhis_equiv
end Veir.FullCanonicalAudit
