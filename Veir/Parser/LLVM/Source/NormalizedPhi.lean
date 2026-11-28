import Veir.Parser.LLVM.Source.Domain
import Veir.Parser.LLVM.Source.Equivalence

/-! Exact source-domain transport for normalized phi inputs. Normalization is a
proof observation; validation still checks the original source. -/

namespace Veir.LLVMSource.NormalizedPhi
open LLVMParserProp NameResolutionSketch LLVMSource.Equivalence
section Transport
variable {f g : ResolvedFunction}

def NormalizedPhis (f : ResolvedFunction) : Prop :=
  ∀ b ∈ f.blocks.toList, ∀ ty incoming, .phi ty incoming ∈ b.insts →
    incoming.map (fun p => (p.1, p.2.normalize ty)) = incoming

def NormalizedModulePhis (m : ResolvedModule) : Prop := ∀ f ∈ m.funcs, NormalizedPhis f

theorem phi_agree_target (h : PhiInputsAgree ys)
    (hp : (xs.map fun p => (p.1, p.2.normalize ty)).Perm (ys.map fun p => (p.1, p.2.normalize ty)))
    (hn : xs.map (fun p => (p.1, p.2.normalize ty)) = xs) : PhiInputsAgree xs := by
  rw [← hn]
  intro x hx y hy he
  exact phi_agree_map h (·.normalize ty) x (hp.mem_iff.mp hx) y (hp.mem_iff.mp hy) he

theorem predEdges_transport (h : f.Equiv g) (hp : xs.Perm ys) (hg : HasPredEdges g dst ys) : HasPredEdges f dst xs := by
  intro src
  rw [hp.count_eq, hg src]
  cases hf : f.blocks[src]? with
  | none =>
    have hn : g.blocks[src]? = none := Array.getElem?_eq_none_iff.mpr (by
      rw [← function_size h]; exact Array.getElem?_eq_none_iff.mp hf)
    simp [hn]
  | some b =>
    obtain ⟨c, hc, hbc⟩ := function_get h hf
    simp [hc, successors_eq hbc.2]

theorem phiTypes_transport (h : f.Equiv g) (hg : PhiTypes g) : PhiTypes f := by
  intro b hb i hi
  obtain ⟨c, hc, hbc⟩ := (function_blocks h).mem_left hb
  obtain ⟨j, hj, hij⟩ := hbc.1.mem_left hi
  cases i with
  | bin => trivial
  | phi ty xs =>
    cases j with
    | bin => simp [InstEq, ResolvedInst.normalizeLiterals, ResolvedInst.Equiv] at hij
    | phi ty' ys =>
      obtain ⟨rfl, hp⟩ := hij
      intro edge he
      obtain ⟨p, hpin, heq⟩ := List.mem_map.mp (hp.mem_iff.mp (List.mem_map.mpr ⟨edge, he, rfl⟩))
      exact (hasType_eq h (congrArg Prod.snd heq).symm).mpr (hg c hc _ hj p hpin)

theorem conditionTypes_transport (h : f.Equiv g) (hg : ConditionTypes g) : ConditionTypes f := by
  intro b hb
  obtain ⟨c, hc, hbc⟩ := (function_blocks h).mem_left hb
  have typed := hg c hc
  have terms := hbc.2
  cases hbterm : b.terminator <;> cases hcterm : c.terminator <;>
    simp only [hbterm, hcterm, ResolvedTerminator.normalizeLiterals, ResolvedTerminator.condBr.injEq,
      reduceCtorEq] at terms
  all_goals simp only [ConditionTyped]
  all_goals first | trivial | exact (hasType_eq h terms.1).mpr (by simpa only [hcterm, ConditionTyped] using typed)

/-- Equivalence transfers the exact domain when the target phis are normalized.
The hypothesis does not normalize or replace either executable input. -/
theorem functionDomain_transport (hf : FunctionDomain f) (he : g.Equiv f) (hn : NormalizedPhis g) : FunctionDomain g := by
  refine ⟨function_valid he hf.references, ?_, ?_, ?_,
    phiTypes_iff.mp (phiTypes_transport he (phiTypes_iff.mpr hf.phiTypes)),
    conditionTypes_iff.mp (conditionTypes_transport he (conditionTypes_iff.mpr hf.conditionTypes))⟩
  · obtain ⟨entry, hent, hno⟩ := hf.entry
    have bound : 0 < g.blocks.size := by rw [function_size he]; exact (Array.getElem?_eq_some_iff.mp hent).1
    have hget : g.blocks[0]? = some g.blocks[0] := Array.getElem?_eq_getElem bound
    have paired : BlockEq g.header.retType g.blocks[0] entry :=
      (function_blocks he).getElem? (i := 0) (by simp) (by simpa using hent)
    refine ⟨_, hget, fun i hi => ?_⟩
    obtain ⟨j, hj, hij⟩ := paired.1.mem_left hi
    exact (inst_phiType hij).trans (hno j hj)
  · intro b hb dst hd
    obtain ⟨c, hc, hbc⟩ := (function_blocks he).mem_left hb
    rw [successors_eq hbc.2] at hd
    simpa only [function_size he] using hf.successors c hc dst hd
  · intro b id hb
    have hget : g.blocks[id]? = some b := by simpa using List.mk_mem_zipIdx_iff_getElem?.mp hb
    obtain ⟨c, hc, hbc⟩ := function_get he hget
    obtain ⟨ordered, phis⟩ := hf.phis c id (List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using hc))
    have tags := hbc.1.map_eq (fun _ _ hi => inst_phiType hi)
    refine ⟨?_, fun ty xs hi => ?_⟩
    · have mapped : (c.insts.map ResolvedInst.phiType).Pairwise (fun a b => b ≠ none → a ≠ none) := by simpa only [List.pairwise_map] using ordered
      rw [← tags] at mapped
      simpa only [List.pairwise_map] using mapped
    · obtain ⟨j, hj, hij⟩ := hbc.1.mem_left hi
      cases j with
      | bin => simp [InstEq, ResolvedInst.normalizeLiterals, ResolvedInst.Equiv] at hij
      | phi ty' ys =>
        obtain ⟨rfl, hp⟩ := hij
        obtain ⟨agree, edges⟩ := phis _ _ hj
        refine ⟨phi_agree_target agree hp (hn b (mem_of_get hget) _ _ hi), ?_⟩
        exact predEdges_transport he (by simpa only [List.map_map, Function.comp_def] using hp.map Prod.fst) edges

theorem moduleDomain_transport (hm : ModuleDomain m) (he : n.Equiv m) (hn : NormalizedModulePhis n) : ModuleDomain n := by
  intro g hg
  obtain ⟨f, hf, hgf⟩ := he.mem_left hg
  exact functionDomain_transport (hm f hf) hgf (hn g hg)


end Transport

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


end Veir.LLVMSource.NormalizedPhi
