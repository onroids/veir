import Veir.Parser.NameResolutionSketch
import Veir.Parser.LLVM.Source.Failure

/-! Source-only control-flow checks and their full correctness proofs.
The checks operate on resolved IDs and literal values; the module validator
supplies canonical literals before invoking them. -/

namespace Veir.LLVMSource

open LLVMParserProp NameResolutionSketch

/-! Raw phi agreement and predecessor checks. Duplicate edges retain multiplicity. -/

/-- Check phi placement, edge multiplicity and direct value agreement. `next`
tracks the instruction position when checking a suffix of the block. -/
def checkPhi (preds : List BlockId) (insts : List ResolvedInst) (next : Nat := 0) :
    Except Failure Unit :=
  match insts with
  | [] => .ok ()
  | .bin .. :: rest =>
    if rest.any (·.phiType.isSome) then
      .error ⟨.phiOrder, none, some (next + 1 + rest.findIdx (·.phiType.isSome))⟩
    else .ok ()
  | .phi _ incoming :: rest =>
    if (incoming.map Prod.fst).mergeSort = preds.mergeSort then
      if PhiInputsAgree incoming then checkPhi preds rest (next + 1)
      else .error ⟨.phiAgreement, none, some next⟩
    else .error ⟨.phiPredecessors, none, some next⟩

theorem mapError_ok (x : Except ε α) (f : ε → δ) :
    x.mapError f = .ok y ↔ x = .ok y := by cases x <;> simp [Except.mapError]

theorem mergeSort_nat_eq_iff_perm {a b : List BlockId} : a.mergeSort = b.mergeSort ↔ a.Perm b := by
  have ha := List.mergeSort_perm a (· ≤ ·)
  have hb := List.mergeSort_perm b (· ≤ ·)
  refine ⟨fun h => ha.symm.trans (h ▸ hb), fun h => ?_⟩
  have sorted (xs : List Nat) : xs.mergeSort.Pairwise (· ≤ ·) := by
    simpa using List.pairwise_mergeSort (le := fun x y : Nat => decide (x ≤ y))
      (by simpa using fun _ _ _ => Nat.le_trans) (by simpa using Nat.le_total) xs
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm)
    (sorted a) (sorted b) (ha.trans (h.trans hb.symm))

theorem checkPhi_iff (preds : List BlockId) (insts : List ResolvedInst) (next : Nat := 0) :
    checkPhi preds insts next = .ok () ↔
      insts.Pairwise (fun earlier later => later.phiType ≠ none → earlier.phiType ≠ none) ∧
      ∀ ty incoming, ResolvedInst.phi ty incoming ∈ insts →
        PhiInputsAgree incoming ∧ (incoming.map Prod.fst).Perm preds := by
  induction insts generalizing next with
  | nil => simp [checkPhi]
  | cons inst rest ih =>
    cases inst with
    | bin =>
      have hn : rest.any (·.phiType.isSome) = false ↔ ∀ i ∈ rest, i.phiType = none := by
        simp [List.any_eq_false]
      simp only [checkPhi]
      split <;> grind [ResolvedInst.phiType, List.pairwise_cons, List.pairwise_iff_getElem]
    | phi ty incoming =>
      simp only [checkPhi, mergeSort_nat_eq_iff_perm]
      by_cases hp : (incoming.map Prod.fst).Perm preds <;> by_cases ha : PhiInputsAgree incoming <;>
        simp [hp, ha, ih, List.pairwise_cons, ResolvedInst.phiType, or_imp, forall_and, and_assoc, and_comm]

def addPredecessor (src dst : BlockId) (preds : Array (List BlockId)) :
    Except Failure (Array (List BlockId)) := do
  if dst == 0 then throw ⟨.entrySuccessor, none, none⟩
  let some prev := preds[dst]? | throw ⟨.successorBounds, none, none⟩
  return preds.set! dst (src :: prev)

/-- Traverse every successor before checking phis. A failed destination is
reported at its source block's terminator, including repeated edges. -/
def collectBlockPredecessors (blocks : List (ResolvedBlock × BlockId)) (initial : Array (List BlockId)) :
    Except Failure (Array (List BlockId)) :=
  blocks.foldlM (fun preds (block, src) =>
    (block.terminator.successors.foldlM (fun p dst => addPredecessor src dst p) preds).mapError
      fun failure => { failure with block := some src, instruction := some block.insts.length }) initial

/-- Priority: missing entry, first entry phi, all successor errors, then phis in
block/instruction order. Predecessor mismatch precedes value disagreement. -/
def checkBlocks (f : ResolvedFunction) : Except Failure Unit := do
  let some entry := f.blocks[0]? | throw ⟨.missingEntry, none, none⟩
  if entry.insts.any (·.phiType.isSome) then
    throw ⟨.entryPhi, some 0, some (entry.insts.findIdx (·.phiType.isSome))⟩
  let preds ← collectBlockPredecessors f.blocks.toList.zipIdx (f.blocks.map fun _ => [])
  f.blocks.toList.zipIdx.forM fun (block, id) =>
    (checkPhi preds[id]! block.insts).mapError fun failure => { failure with block := some id }

/-! Complete source-level characterization of the control-flow checks. -/

theorem addPredecessor_ok {src dst : BlockId} {p q : Array (List BlockId)} :
    addPredecessor src dst p = .ok q ↔
      dst ≠ 0 ∧ dst < p.size ∧ q = p.set! dst (src :: p[dst]!) := by
  by_cases hd : dst = 0 <;> by_cases hi : dst < p.size <;>
    simp [addPredecessor, hd, hi, throw, throwThe, MonadExceptOf.throw,
      Except.pure, Except.bind, pure, bind] <;> grind

theorem addPredecessor_count {src dst : BlockId} {p q : Array (List BlockId)}
    (h : addPredecessor src dst p = .ok q) (i s : BlockId) :
    q[i]!.count s = p[i]!.count s + if dst = i ∧ src = s then 1 else 0 := by
  obtain ⟨_, hi, rfl⟩ := addPredecessor_ok.mp h
  by_cases hd : dst = i
  · subst i
    rw [Array.getElem!_set!_self _ _ _ hi]
    by_cases hs : src = s <;> simp [hs]
  · rw [Array.getElem!_set!_ne _ _ _ _ hd]
    simp [hd]

theorem addPredecessor_size {src dst : BlockId} {p q : Array (List BlockId)}
    (h : addPredecessor src dst p = .ok q) : q.size = p.size :=
  (addPredecessor_ok.mp h).2.2 ▸ Array.size_set! _ _ _

theorem foldSuccessors_ok (ds : List BlockId) (p : Array (List BlockId)) (src : BlockId) :
    (∃ q, ds.foldlM (fun q dst => addPredecessor src dst q) p = .ok q) ↔
    ∀ dst ∈ ds, dst ≠ 0 ∧ dst < p.size := by
  induction ds generalizing p with
  | nil => simp [List.foldlM, Except.pure, pure]
  | cons dst ds ih =>
    simp only [List.foldlM_cons, Except.bind_eq_ok, List.forall_mem_cons]
    constructor
    · rintro ⟨q, r, hr, hq⟩
      exact ⟨⟨(addPredecessor_ok.mp hr).1, (addPredecessor_ok.mp hr).2.1⟩,
        addPredecessor_size hr ▸ (ih r).mp ⟨q, hq⟩⟩
    · rintro ⟨⟨hn, hi⟩, ht⟩
      have hr := (addPredecessor_ok (src := src)).mpr ⟨hn, hi, rfl⟩
      obtain ⟨q, hq⟩ := (ih (p.set! dst (src :: p[dst]!))).mpr (by simpa using ht)
      exact ⟨q, _, hr, hq⟩

theorem foldSuccessors_shape {ds : List BlockId} {p q : Array (List BlockId)} {src : BlockId}
    (h : ds.foldlM (fun r dst => addPredecessor src dst r) p = .ok q) (i s : BlockId) :
    q.size = p.size ∧ q[i]!.count s = p[i]!.count s + if src = s then ds.count i else 0 := by
  induction ds generalizing p with
  | nil => simp_all [List.foldlM, Except.pure, pure]
  | cons dst ds ih =>
    obtain ⟨r, hr, hq⟩ := Except.bind_eq_ok.mp h
    obtain ⟨hs, hc⟩ := ih hq
    refine ⟨hs.trans (addPredecessor_size hr), ?_⟩
    rw [hc, addPredecessor_count hr]
    by_cases ht : src = s <;> by_cases hd : dst = i <;>
      simp [ht, hd, Nat.add_assoc, Nat.add_comm]

theorem collectBlockPredecessors_shape {xs : List (ResolvedBlock × BlockId)}
    {p q : Array (List BlockId)} (h : collectBlockPredecessors xs p = .ok q) (i s : BlockId) :
    q.size = p.size ∧ q[i]!.count s = p[i]!.count s +
      (xs.map fun (block, src) => if src = s then block.terminator.successors.count i else 0).sum := by
  induction xs generalizing p with
  | nil => simp_all [collectBlockPredecessors, Except.pure, pure]
  | cons x xs ih =>
    obtain ⟨r, hr, hq⟩ := Except.bind_eq_ok.mp h
    obtain ⟨hs, hc⟩ := ih hq
    obtain ⟨hs', hc'⟩ := foldSuccessors_shape (src := x.2) ((mapError_ok _ _).mp hr) i s
    exact ⟨hs.trans hs', by simp [hc, hc', Nat.add_assoc]⟩

theorem collectBlockPredecessors_ok (xs : List (ResolvedBlock × BlockId)) (p : Array (List BlockId)) :
    (∃ q, collectBlockPredecessors xs p = .ok q) ↔
      ∀ x ∈ xs, ∀ dst ∈ x.1.terminator.successors, dst ≠ 0 ∧ dst < p.size := by
  induction xs generalizing p with
  | nil => simp [collectBlockPredecessors, Except.pure, pure]
  | cons x xs ih =>
    simp only [collectBlockPredecessors, List.foldlM_cons, Except.bind_eq_ok, mapError_ok, List.forall_mem_cons]
    constructor
    · rintro ⟨q, r, hr, hq⟩
      exact ⟨(foldSuccessors_ok _ _ _).mp ⟨r, hr⟩,
        (foldSuccessors_shape hr 0 0).1 ▸ (ih r).mp ⟨q, hq⟩⟩
    · rintro ⟨hh, ht⟩
      obtain ⟨r, hr⟩ := (foldSuccessors_ok _ _ _).mpr hh
      obtain ⟨q, hq⟩ := (ih r).mpr (by rw [(foldSuccessors_shape hr 0 0).1]; exact ht)
      exact ⟨q, r, hr, hq⟩

theorem sum_zipIdx_eq_getElem {xs : List α} (g : α → Nat) (k s : Nat) :
    (xs.zipIdx k |>.map fun (a, idx) => if idx = s then g a else 0).sum =
      if k ≤ s then (xs[s - k]?.map g).getD 0 else 0 := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih]
    rcases Nat.lt_trichotomy s k with h | rfl | h
    · simp [Nat.not_le_of_gt h, show ¬ k + 1 ≤ s by omega, show k ≠ s by omega]
    · simp [show ¬ s + 1 ≤ s by omega]
    · obtain ⟨n, hn⟩ : ∃ n, s - k = n + 1 := ⟨s - (k + 1), by omega⟩
      simp [Nat.ne_of_lt h, show k + 1 ≤ s by omega, show k ≤ s by omega, hn,
        show s - (k + 1) = n by omega]

theorem collectBlockPredecessors_count {f : ResolvedFunction} {p : Array (List BlockId)}
    (h : collectBlockPredecessors f.blocks.toList.zipIdx (f.blocks.map fun _ => []) = .ok p)
    (i s : BlockId) :
    p[i]!.count s = ((f.blocks[s]?.map (·.terminator.successors)).getD []).count i := by
  have hc := (collectBlockPredecessors_shape h i s).2
  rw [sum_zipIdx_eq_getElem (xs := f.blocks.toList) (fun b => b.terminator.successors.count i) 0 s] at hc
  have hz : (f.blocks.map fun _ => ([] : List BlockId))[i]! = [] := by
    by_cases hi : i < f.blocks.size <;> simp [hi] <;> rfl
  cases hs : f.blocks[s]? <;> simpa [hz, hs] using hc

theorem forM_except_ok (xs : List α) (k : α → Except ε Unit) :
    xs.forM k = .ok () ↔ ∀ x ∈ xs, k x = .ok () := by
  induction xs with
  | nil => simp [List.forM, Except.pure, pure]
  | cons x xs ih => cases h : k x <;> simp [List.forM, h, Except.bind, bind] <;> exact ih

theorem checkBlocks_accepts {f : ResolvedFunction} {entry : ResolvedBlock}
    (he : f.blocks[0]? = some entry) (hentry : ∀ i ∈ entry.insts, i.phiType = none)
    (hd : ∀ b ∈ f.blocks.toList, ∀ dst ∈ b.terminator.successors, dst ≠ 0 ∧ dst < f.blocks.size)
    (hp : ∀ b id, (b, id) ∈ f.blocks.toList.zipIdx →
      b.insts.Pairwise (fun earlier later => later.phiType ≠ none → earlier.phiType ≠ none) ∧
      ∀ ty incoming, ResolvedInst.phi ty incoming ∈ b.insts →
        PhiInputsAgree incoming ∧ HasPredEdges f id (incoming.map Prod.fst)) :
    checkBlocks f = .ok () := by
  have hno : entry.insts.any (·.phiType.isSome) = false := by simpa [List.any_eq_false] using hentry
  have hdst x (hx : x ∈ f.blocks.toList.zipIdx) := hd _ (List.fst_mem_of_mem_zipIdx hx)
  obtain ⟨p, hq⟩ := (collectBlockPredecessors_ok f.blocks.toList.zipIdx (f.blocks.map fun _ => [])).mpr (by simpa using hdst)
  simp [checkBlocks, he, hno, hq, Except.bind, bind]
  apply (forM_except_ok _ _).mpr
  rintro ⟨b, id⟩ hb
  obtain ⟨ho, hp⟩ := hp b id hb
  apply (mapError_ok _ _).mpr
  refine (checkPhi_iff _ _).mpr ⟨ho, fun ty incoming hi => ?_⟩
  obtain ⟨ha, hc⟩ := hp ty incoming hi
  exact ⟨ha, List.perm_iff_count.mpr fun src => (hc src).trans (by cases hs : f.blocks[src]? <;> simp [hs, collectBlockPredecessors_count hq id src])⟩

theorem checkBlocks_accepts_iff {f : ResolvedFunction} :
    checkBlocks f = .ok () ↔
    (∃ entry, f.blocks[0]? = some entry ∧ ∀ i ∈ entry.insts, i.phiType = none) ∧
    (∀ b ∈ f.blocks.toList, ∀ dst ∈ b.terminator.successors, dst ≠ 0 ∧ dst < f.blocks.size) ∧
    ∀ b id, (b, id) ∈ f.blocks.toList.zipIdx →
      b.insts.Pairwise (fun earlier later => later.phiType ≠ none → earlier.phiType ≠ none) ∧
      ∀ ty incoming, ResolvedInst.phi ty incoming ∈ b.insts →
        PhiInputsAgree incoming ∧ HasPredEdges f id (incoming.map Prod.fst) := by
  refine ⟨?_, fun ⟨⟨entry, he, hn⟩, hd, hp⟩ => checkBlocks_accepts he hn hd hp⟩
  unfold checkBlocks
  cases he : f.blocks[0]? with
  | none => simp [throw, throwThe, MonadExceptOf.throw]
  | some e =>
    by_cases hn : e.insts.any (·.phiType.isSome)
    · simp [hn, throw, throwThe, MonadExceptOf.throw, Except.bind, bind]
    simp only [hn, Bool.false_eq_true, ite_false, Except.bind_eq_ok]
    rintro ⟨p, hq, hf⟩
    have hdst := (collectBlockPredecessors_ok _ _).mp ⟨p, hq⟩
    refine ⟨⟨e, rfl, by simpa [List.any_eq_false] using hn⟩, ?_, ?_⟩
    · intro b hb
      obtain ⟨⟨b', id⟩, hm, hr⟩ := List.mem_map.mp (by simpa using hb : b ∈ f.blocks.toList.zipIdx.map Prod.fst)
      change b' = b at hr; subst b'
      simpa using hdst (b, id) hm
    · intro b id hb
      have checked := (mapError_ok _ _).mp ((forM_except_ok _ _).mp hf (b, id) hb)
      obtain ⟨ho, hp⟩ := (checkPhi_iff _ _).mp checked
      refine ⟨ho, fun ty incoming hi => ?_⟩
      obtain ⟨ha, hc⟩ := hp ty incoming hi
      exact ⟨ha, fun src => (List.perm_iff_count.mp hc src).trans (by cases hs : f.blocks[src]? <;> simp [hs, collectBlockPredecessors_count hq id src])⟩

/-! Select one input per destination phi, in instruction order. -/

def selectPhiInputs (src : BlockId) : List ResolvedInst → Option (List (LLType × ResolvedValue))
  | [] => some []
  | .bin .. :: rest => selectPhiInputs src rest
  | .phi ty incoming :: rest => do
    let value ← incoming.lookup src
    return (ty, value) :: (← selectPhiInputs src rest)

theorem selectPhiInputs_exists {insts : List ResolvedInst}
    (h : ∀ ty incoming, ResolvedInst.phi ty incoming ∈ insts → ∃ v, (src, v) ∈ incoming) :
    ∃ inputs, selectPhiInputs src insts = some inputs := by
  induction insts with
  | nil => exact ⟨[], rfl⟩
  | cons inst rest ih =>
    obtain ⟨inputs, hi⟩ := ih (fun ty incoming hm => h ty incoming (List.mem_cons_of_mem _ hm))
    cases inst with
    | bin => exact ⟨inputs, hi⟩
    | phi ty incoming =>
      obtain ⟨v, hv⟩ := h ty incoming List.mem_cons_self
      cases hl : incoming.lookup src with
      | none => simpa using (List.lookup_eq_none_iff.mp hl) (src, v) hv
      | some arg => exact ⟨(ty, arg) :: inputs, by simp [selectPhiInputs, hl, hi]⟩

theorem HasPredEdges.phiInput {f : ResolvedFunction} {target : ResolvedBlock}
    {src dst : BlockId} {incoming : List (BlockId × ResolvedValue)}
    (h : HasPredEdges f dst (incoming.map Prod.fst))
    (hb : f.blocks[src]? = some target) (hd : dst ∈ target.terminator.successors) :
    ∃ v, (src, v) ∈ incoming := by
  have hc := h src
  rw [hb] at hc
  change (incoming.map Prod.fst).count src = target.terminator.successors.count dst at hc
  have hm := List.count_pos_iff.mpr hd
  rw [← hc] at hm
  obtain ⟨⟨s, v⟩, hv, rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp hm)
  exact ⟨v, hv⟩

theorem selectPhiInputs_mem (h : selectPhiInputs src insts = some inputs) (hm : (ty, v) ∈ inputs) :
    ∃ incoming, .phi ty incoming ∈ insts ∧ (src, v) ∈ incoming := by
  induction insts generalizing inputs with
  | nil => cases h; simp at hm
  | cons inst rest ih =>
    cases inst with
    | bin => obtain ⟨incoming, hi, he⟩ := ih h hm; exact ⟨incoming, List.mem_cons_of_mem _ hi, he⟩
    | phi ty' incoming =>
      obtain ⟨w, hw, tail, ht, rfl⟩ := by simpa [selectPhiInputs, Option.bind_eq_some_iff] using h
      rcases List.mem_cons.mp hm with he | hm
      · cases he; obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp hw
        exact ⟨_, List.mem_cons_self, by simp⟩
      · obtain ⟨incoming, hi, he⟩ := ih ht hm; exact ⟨incoming, List.mem_cons_of_mem _ hi, he⟩

#print axioms checkBlocks_accepts_iff
#print axioms selectPhiInputs_exists
#print axioms selectPhiInputs_mem

end Veir.LLVMSource
