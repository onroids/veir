import Veir.Parser.LLVM.Source.Domain
import Audit.CanonicalOrder.RelationFacts

/-! Source-only helpers for exact values and phi-input permutations. -/
namespace Veir.LLVMFrontend.MigrationEquivalence

open LLVMParserProp NameResolutionSketch LLVMSource LLVMSource.MigrationEquivalence

variable {f g : ResolvedFunction}

theorem map_indexed_eq {R : α → γ → Prop} {xs : List α} {ys : List γ}
    (h : ResolvesList R xs ys) (F : α → Nat → β) (G : γ → Nat → β)
    (step : ∀ a b i, R a b → F a i = G b i) (offset : Nat := 0) :
    (xs.zipIdx offset).map (fun (a, i) => F a i) = (ys.zipIdx offset).map (fun (b, i) => G b i) := by
  induction h generalizing offset with
  | nil => rfl
  | cons hr _ ih => simp only [List.zipIdx_cons, List.map_cons, step _ _ _ hr, ih]

theorem lookup_agrees (h : PhiInputsAgree xs) : xs.lookup src = some value ↔ (src, value) ∈ xs := by
  have member : ∀ {v}, xs.lookup src = some v → (src, v) ∈ xs := by
    intro v hv; obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp hv; simp
  refine ⟨member, fun hv => ?_⟩
  cases hl : xs.lookup src with
  | none => simpa using (List.lookup_eq_none_iff.mp hl) (src, value) hv
  | some found => exact congrArg some (h (src, found) (member hl) (src, value) hv rfl)

theorem lookup_equiv (ha : PhiInputsAgree xs) (hb : PhiInputsAgree ys)
    (hp : xs.Perm ys) : xs.lookup src = ys.lookup src := by
  apply Option.ext
  intro value
  rw [lookup_agrees ha, lookup_agrees hb]
  exact hp.mem_iff

theorem domain_phi_agrees (h : FunctionDomain f) (hb : b ∈ f.blocks.toList)
    (hi : ResolvedInst.phi ty incoming ∈ b.insts) : PhiInputsAgree incoming := by
  obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hb
  exact ((h.phis _ i (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi'))).2 _ _ hi).1

end Veir.LLVMFrontend.MigrationEquivalence
