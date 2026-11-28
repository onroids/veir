import Veir.Parser.LLVM.Readback.Runtime
import Veir.Parser.LLVM.Source.Domain
import Veir.Parser.LLVM.Source.Attributes

namespace Veir.LLVMReadback
open LLVMParserProp NameResolutionSketch LLVMSource

theorem fromUTF8?_toByteArray (s : String) : String.fromUTF8? s.toByteArray = some s := by
  simp [String.fromUTF8?, String.fromUTF8, s.isValidUTF8]

theorem reverseIntType_lowerType (ty : LLType) : reverseIntType (lowerType ty).val = .ok ty := by
  cases ty; rfl

theorem ok_bind {ε α β : Type _} (a : α) (g : α → Except ε β) : (Except.ok a >>= g) = g a := rfl

theorem map_ok {ε α β : Type _} (g : α → β) (a : α) : (g <$> Except.ok a : Except ε β) = .ok (g a) := rfl

theorem pure_eq_ok {ε α : Type _} (a : α) : (pure a : Except ε α) = .ok a := rfl

attribute [local simp] ok_bind map_ok pure_eq_ok

def Decodes (ty : LLType) (decoded source : ResolvedValue) : Prop := decoded = source.normalize ty

theorem reverseInst_const (h : c.getOpType! raw = .llvm .mlir__constant) :
    reverseInst raw val c = .ok none := by
  simp [reverseInst, h, reverseBinOp]

def InstDecodes (decoded source : ResolvedInst) : Prop := decoded = source.canonicalize

abbrev NumInsts (f : ResolvedFunction) : Nat := (f.blocks.toList.flatMap (·.insts)).length

def phis (b : ResolvedBlock) : List ResolvedInst := b.insts.filter fun i => decide (i.phiType ≠ none)

/-- A decoded phi input from `src` is one of the phi's incoming values from `src`. -/
def PhiArg (src : BlockId) : ResolvedInst → ResolvedValue → Prop
  | .phi ty incoming, v => ∃ input, (src, input) ∈ incoming ∧ Decodes ty v input
  | .bin _, _ => False

/-- A decoded edge from `src` targets a block of `f` and passes one input per phi. -/
def EdgeArgs (f : ResolvedFunction) (src : BlockId) (e : ReverseEdge) : Prop :=
  ∃ target, f.blocks[e.1]? = some target ∧ ResolvesList (PhiArg src) (phis target) e.2.toList


def TermDecodes (f : ResolvedFunction) (src : BlockId) (t : ResolvedTerminator) :
    ResolvedTerminator × List ReverseEdge → Prop
  | (t', edges) => t' = t.normalizeLiterals f.header.retType ∧
      edges.map Prod.fst = t.successors ∧ ∀ e ∈ edges, EdgeArgs f src e

def BlockDecodes (f : ResolvedFunction) (i : BlockId) (src : ResolvedBlock) :
    List ResolvedInst × ResolvedTerminator × List ReverseEdge → Prop
  | (insts, d) => ResolvesList InstDecodes insts (src.insts.filter (·.phiType.isNone)) ∧ TermDecodes f i src.terminator d

theorem mem_incomingEdges {E : List (List ReverseEdge)} :
    (s, vals) ∈ incomingEdges E dst ↔ ∃ es, E[s]? = some es ∧ (dst, vals) ∈ es := by
  simp only [incomingEdges, List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq, Prod.mk.injEq,
    List.mk_mem_zipIdx_iff_getElem?, Prod.exists]
  grind

/-- The decoder enumerates predecessors in block order, retaining repeated edges. -/
theorem incomingEdges_sorted (E : List (List ReverseEdge)) (dst : BlockId) :
    (incomingEdges E dst).Pairwise (fun a b => a.1 ≤ b.1) := by
  rw [incomingEdges, List.pairwise_flatMap]
  constructor
  · intro row _
    rw [List.pairwise_map]
    exact List.pairwise_of_forall fun _ _ => Nat.le_refl _
  · have ordered : E.zipIdx.Pairwise (fun a b => a.2 ≤ b.2) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simpa using Nat.le_of_lt hij
    apply ordered.imp
    intro a b hab x hx y hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact hab

theorem countP_incomingEdges_aux (E : List (List ReverseEdge)) (n : Nat) :
    ((E.zipIdx n).flatMap fun (es, src) => (es.filter (·.1 == dst)).map fun (_, values) => (src, values)).countP
      (·.1 = s) = if n ≤ s then (E[s - n]?.map fun es => (es.map Prod.fst).count dst).getD 0 else 0 := by
  induction E generalizing n with
  | nil => simp
  | cons e E ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, List.countP_append, ih]
    simp only [List.countP_map, Function.comp_def]
    by_cases hn : n = s
    · subst hn; simp [List.count_eq_countP, List.countP_filter, Function.comp_def, Nat.not_succ_le_self]
    · by_cases hs : n ≤ s
      · have : s - n = (s - (n + 1)) + 1 := by omega
        simp [hn, hs, show n + 1 ≤ s by omega, this]
      · simp [hn, hs, show ¬ n + 1 ≤ s by omega]

theorem countP_incomingEdges (E : List (List ReverseEdge)) :
    (incomingEdges E dst).countP (·.1 = s) = (E[s]?.map fun es => (es.map Prod.fst).count dst).getD 0 := by
  simpa [incomingEdges] using countP_incomingEdges_aux (dst := dst) (s := s) E 0

theorem perm_of_agree {l₁ l₂ : List (Nat × α)} [DecidableEq α] (hsub : ∀ x ∈ l₁, x ∈ l₂)
    (hag : ∀ x ∈ l₂, ∀ y ∈ l₂, x.1 = y.1 → x.2 = y.2)
    (hc : ∀ s, l₁.countP (·.1 = s) = l₂.countP (·.1 = s)) : l₁.Perm l₂ := by
  refine List.perm_iff_count.mpr fun a => ?_
  by_cases ha : a ∈ l₂
  · have key {l : List (Nat × α)} (hl : ∀ x ∈ l, x ∈ l₂) : l.count a = l.countP (·.1 = a.1) := by
      rw [List.count_eq_countP]
      exact List.countP_congr fun x hx => by
        simpa [Prod.ext_iff] using fun h => hag x (hl x hx) a ha h
    rw [key hsub, key fun _ h => h, hc]
  · rw [List.count_eq_zero.mpr ha, List.count_eq_zero.mpr fun h => ha (hsub a h)]

/-- The decoded edges of each block agree with its terminator. -/
def EdgesAgree (f : ResolvedFunction) (E : List (List ReverseEdge)) : Prop :=
  E.length = f.blocks.size ∧ ∀ (s : Nat) es sb, E[s]? = some es → f.blocks[s]? = some sb →
    es.map Prod.fst = sb.terminator.successors ∧ ∀ e ∈ es, EdgeArgs f s e

/-- The normalized incoming pairs of a phi of type `ty`. -/
def normIncoming (ty : LLType) (xs : List (BlockId × ResolvedValue)) : List (BlockId × ResolvedValue) :=
  xs.map fun (src, v) => (src, v.normalize ty)

theorem count_edges (hE : EdgesAgree f E) (s : Nat) :
    (E[s]?.map fun es => (es.map Prod.fst).count dst).getD 0 =
      ((f.blocks[s]?.map (·.terminator.successors)).getD []).count dst := by
  cases he : E[s]? with
  | none =>
    have : f.blocks.size ≤ s := hE.1 ▸ List.getElem?_eq_none_iff.mp he
    simp [Array.getElem?_eq_none this]
  | some es =>
    obtain ⟨sb, hs⟩ : ∃ sb, f.blocks[s]? = some sb :=
      Option.isSome_iff_exists.mp (by simp [← hE.1, (List.getElem?_eq_some_iff.mp he).1])
    simp [hs, (hE.2 s es sb he hs).1]

theorem reversePhi_ok {E : List (List ReverseEdge)} {i : Nat} (hE : EdgesAgree f E)
    (ht : f.blocks[dst]? = some target) (hp : (phis target)[i]? = some (ResolvedInst.phi ty incoming))
    (hag : PhiInputsAgree incoming)
    (hc : ∀ s, incoming.countP (·.1 = s) = ((f.blocks[s]?.map (·.terminator.successors)).getD []).count dst) :
    ∃ inputs, (incomingEdges E dst).mapM (reversePhiInput i) = Except.ok inputs ∧
      inputs = PhiInputs.sort (normIncoming ty incoming) := by
  obtain ⟨inputs, hok, hr⟩ := ResolvesList.mapM_ok (P := fun (x : BlockId × Array ResolvedValue) (y : BlockId × ResolvedValue) =>
      y.1 = x.1 ∧ ∃ input, (x.1, input) ∈ incoming ∧ Decodes ty y.2 input) (xs := incomingEdges E dst)
    (g := reversePhiInput i) fun ⟨s, vals⟩ hm => by
    obtain ⟨es, hes, hd⟩ := mem_incomingEdges.mp hm
    obtain ⟨sb, hsb⟩ : ∃ sb, f.blocks[s]? = some sb := Option.isSome_iff_exists.mp
      (by simp [← hE.1, (List.getElem?_eq_some_iff.mp hes).1])
    obtain ⟨target', ht', hr⟩ := (hE.2 s es sb hes hsb).2 _ hd
    cases ht.symm.trans ht'
    have hi : i < (phis target).length := (List.getElem?_eq_some_iff.mp hp).1
    have hv := ResolvesList.getElem hr i hi
    simp only [List.getElem?_eq_some_iff.mp hp |>.2] at hv
    obtain ⟨input, hin, hdec⟩ := hv
    have hl : i < vals.size := by have := ResolvesList.length_eq hr; simp at this; omega
    exact ⟨(s, vals[i]), by simp [reversePhiInput, hl], rfl, input, hin, by simpa using hdec⟩
  have agree : PhiInputsAgree (normIncoming ty incoming) := by
    simp only [PhiInputsAgree, normIncoming, List.mem_map]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    simp [hag x hx y hy h]
  have keys := (hr.map_eq (f := Prod.fst) (g := Prod.fst) fun _ _ h => h.1.symm).symm
  have permutation : inputs.Perm (normIncoming ty incoming) := by
    refine perm_of_agree ?_ agree ?_
    · intro y hy
      obtain ⟨x, _, head, input, hin, hdec⟩ := hr.mem_right hy
      exact List.mem_map.mpr ⟨(x.1, input), hin, Prod.ext head.symm hdec.symm⟩
    · intro s
      have e1 (l : List (BlockId × ResolvedValue)) :
          (normIncoming ty l).countP (·.1 = s) = l.countP (·.1 = s) := by
        simp [normIncoming, List.countP_map, Function.comp_def]
      rw [e1, hc, ← count_edges hE, ← countP_incomingEdges]
      simpa [Function.comp_def, List.countP_map] using congrArg (List.countP (· = s)) keys
  have orderedKeys : ((incomingEdges E dst).map Prod.fst).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (incomingEdges_sorted E dst)
  rw [← keys] at orderedKeys
  refine ⟨inputs, hok, PhiInputs.sorted_agree_unique
    (permutation.trans (PhiInputs.sort_perm _).symm) ?_
    (List.pairwise_map.mp orderedKeys) (PhiInputs.sort_sorted _)⟩
  intro x hx y hy hxy
  exact agree x ((PhiInputs.sort_perm _).mem_iff.mp hx) y ((PhiInputs.sort_perm _).mem_iff.mp hy) hxy

theorem reversePhis_ok {E : List (List ReverseEdge)} (hE : EdgesAgree f E)
    (ht : f.blocks[dst]? = some target)
    (htypes : (b.getArgumentTypes! raw).toList = (phis target).filterMap (·.phiType.map lowerType))
    (hphi : ∀ ty incoming, .phi ty incoming ∈ phis target → PhiInputsAgree incoming ∧
      ∀ s, incoming.countP (·.1 = s) = ((f.blocks[s]?.map (·.terminator.successors)).getD []).count dst) :
    ∃ ps, reversePhis raw b (incomingEdges E dst) = .ok ps ∧
      ps = (phis target).map ResolvedInst.canonicalize := by
  suffices h : ∀ (ps : List ResolvedInst) k, (∀ j p, ps[j]? = some p → (phis target)[k + j]? = some p) →
      ∃ out, ((ps.filterMap (·.phiType.map lowerType)).zipIdx k).mapM (fun (ty, i) => do
        let inputs ← (incomingEdges E dst).mapM (reversePhiInput i)
        return ResolvedInst.phi (← reverseIntType ty.val) inputs) = .ok out ∧
        out = ps.map ResolvedInst.canonicalize by
    simpa [reversePhis, htypes] using h (phis target) 0 (by simp)
  intro ps
  induction ps with
  | nil => exact fun _ _ => ⟨[], rfl, rfl⟩
  | cons p ps ih =>
    intro k hk
    have hp : (phis target)[k]? = some p := by simpa using hk 0 p rfl
    obtain ⟨out, hout, hr⟩ := ih (k + 1) fun j q hq => by simpa [Nat.add_assoc, Nat.add_comm 1] using hk (j + 1) q hq
    have hmem := List.mem_of_getElem? hp
    cases p with
    | bin => simp [phis, ResolvedInst.phiType] at hmem
    | phi ty incoming =>
      obtain ⟨inputs, hin, same⟩ := reversePhi_ok hE ht hp (hphi _ _ hmem).1 (hphi _ _ hmem).2
      refine ⟨.phi ty inputs :: out, ?_, ?_⟩
      · have hfm : (ResolvedInst.phi ty incoming :: ps).filterMap (·.phiType.map lowerType) =
            lowerType ty :: ps.filterMap (·.phiType.map lowerType) := rfl
        rw [hfm, List.zipIdx_cons, List.mapM_cons, hout]
        simp [hin, reverseIntType_lowerType]
      · change .phi ty inputs :: out = .phi ty (normIncoming ty incoming |> PhiInputs.sort) :: _
        rw [same, hr]


theorem phis_append {insts : List ResolvedInst}
    (h : insts.Pairwise fun earlier later => later.phiType ≠ none → earlier.phiType ≠ none) :
    insts = insts.filter (fun i => decide (i.phiType ≠ none)) ++ insts.filter (·.phiType.isNone) := by
  induction insts with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, h⟩ := List.pairwise_cons.mp h
    by_cases hp : x.phiType = none
    · have hn : ∀ y ∈ xs, y.phiType = none := fun y hy => Classical.byContradiction fun h => hx y hy h hp
      have h₁ : xs.filter (fun i => decide (i.phiType ≠ none)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by simp [hn y hy]
      have h₂ : xs.filter (·.phiType.isNone) = xs := List.filter_eq_self.mpr fun y hy => by simp [hn y hy]
      simp only [List.filter_cons, hp, h₁, h₂]; simp
    · simpa [hp] using ih h

theorem block_eq {src : ResolvedBlock}
    (hp : src.insts.Pairwise fun earlier later => later.phiType ≠ none → earlier.phiType ≠ none)
    (hphis : ps = (phis src).map ResolvedInst.canonicalize)
    (hd : BlockDecodes f i src (insts, t, edges)) :
    ResolvedBlock.mk (ps ++ insts) t = src.canonicalize f.header.retType := by
  have binaries : insts = (src.insts.filter (·.phiType.isNone)).map ResolvedInst.canonicalize := by
    simpa using hd.1.map_eq (f := id) (g := ResolvedInst.canonicalize) fun _ _ h => h
  simp only [ResolvedBlock.canonicalize, ResolvedBlock.mk.injEq]
  refine ⟨?_, hd.2.1⟩
  rw [phis_append hp, List.map_append, hphis, binaries]
  rfl

theorem filterMap_phis (b : ResolvedBlock) :
    (phis b).filterMap (·.phiType.map lowerType) = b.insts.filterMap (·.phiType.map lowerType) := by
  rw [phis]
  induction b.insts with
  | nil => rfl
  | cons x xs ih => cases hx : x.phiType <;> simp_all

theorem params_canonical (ps : List Param) :
    (ps.map (·.ty)).zipIdx.map (fun x => Param.mk x.1 (ValueId.param x.2).sourceName) = canonicalParams ps := by
  simp [canonicalParams, List.mapIdx_eq_zipIdx_map, List.zipIdx_map, List.map_map, Function.comp_def]

theorem map_val_lowerType (ps : List Param) :
    (ps.map fun p => lowerType p.ty).map Subtype.val = ps.map fun p => (lowerType p.ty).val := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (List.cons _) ih

theorem mapM_reverseIntType (ps : List Param) :
    (ps.map fun p => (lowerType p.ty).val).mapM reverseIntType = .ok (ps.map (·.ty)) := by
  induction ps <;> simp_all [reverseIntType_lowerType, List.mapM_cons]

end Veir.LLVMReadback
