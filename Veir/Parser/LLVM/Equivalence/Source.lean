import Veir.Parser.LLVM.Source.Domain
import Veir.Parser.LLVM.Source.Equivalence

/-! Source-only equivalence helpers. Normalization here is a proof observation;
validation continues to check raw phi inputs before expansion. -/
namespace Veir.LLVMFrontend.Equivalence

open LLVMParserProp NameResolutionSketch LLVMSource LLVMSource.Equivalence

abbrev InstEq (a b : ResolvedInst) : Prop := a.normalizeLiterals.Equiv b.normalizeLiterals
abbrev BlockEq (ret : LLType) (a b : ResolvedBlock) : Prop :=
  ResolvesList InstEq a.insts b.insts ∧ a.terminator.normalizeLiterals ret = b.terminator.normalizeLiterals ret
def normInput (input : LLType × ResolvedValue) := (input.1, input.2.normalize input.1)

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

theorem lookup_map (xs : List (BlockId × ResolvedValue)) (F : ResolvedValue → ResolvedValue) :
    (xs.map fun p => (p.1, F p.2)).lookup src = (xs.lookup src).map F := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨key, value⟩ := p
    cases he : src == key <;> simp [List.lookup_cons, he, ih]

theorem lookup_equiv (ha : PhiInputsAgree xs) (hb : PhiInputsAgree ys)
    (hp : (xs.map fun p => (p.1, p.2.normalize ty)).Perm (ys.map fun p => (p.1, p.2.normalize ty))) :
    (xs.lookup src).map (·.normalize ty) = (ys.lookup src).map (·.normalize ty) := by
  rw [← lookup_map, ← lookup_map]
  apply Option.ext
  intro value
  rw [lookup_agrees (phi_agree_map ha _), lookup_agrees (phi_agree_map hb _)]
  exact hp.mem_iff

theorem domain_phi_agrees (h : FunctionDomain f) (hb : b ∈ f.blocks.toList)
    (hi : ResolvedInst.phi ty incoming ∈ b.insts) : PhiInputsAgree incoming := by
  obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hb
  exact ((h.phis _ i (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi'))).2 _ _ hi).1

end Veir.LLVMFrontend.Equivalence
