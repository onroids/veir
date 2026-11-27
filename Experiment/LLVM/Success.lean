import Experiment.LLVM.Domain

/-! Totality is proved from the source domain, independently of target-path/type
correspondence. The internal `Total` helper is just a compositional proof rule;
it is not the public source domain. -/

namespace Veir.SkeletonPrototype.LLVMExpansion

open LLVMParserProp NameResolutionSketch
open LLVMLowering (selectPhiInputs checkBlocks)

theorem blockDefinitions_length (block : BlockPath) (insts : List ResolvedInst) (arg next : Nat) :
    (blockDefinitions block insts arg next).length = insts.length := by
  induction insts generalizing arg next with
  | nil => rfl
  | cons inst rest ih => cases inst with
    | bin bin => cases bin; simp [blockDefinitions, ih]
    | phi => simp [blockDefinitions, ih]

theorem definitionLocations_size (path : OpPath) (f : ResolvedFunction) :
    (definitionLocations path f).size = (f.blocks.toList.flatMap (·.insts)).length := by
  simp only [definitionLocations, List.size_toArray, List.length_flatMap,
    blockDefinitions_length]
  change (List.map ((fun b : ResolvedBlock => b.insts.length) ∘ Prod.fst)
    f.blocks.toList.zipIdx).sum = _
  rw [← List.map_map (f := Prod.fst) (g := fun b : ResolvedBlock => b.insts.length)]
  simp

theorem lookup_total (path : OpPath) (f : ResolvedFunction) (id : ValueId)
    (h : ValidResolvedValue f.header.params.length
      (f.blocks.toList.flatMap (·.insts)).length (.ref id)) :
    ∃ ref, lookup path f (definitionLocations path f) id = .ok ref := by
  cases id with
  | param i => exact ⟨.argument (bodyBlock path 0) i,
      by simp [lookup, show i < f.header.params.length from h]⟩
  | inst i =>
    have hi : i < (definitionLocations path f).size := by
      simpa only [definitionLocations_size] using (show i < _ from h)
    exact ⟨(definitionLocations path f)[i], by
      simp only [lookup, Array.getElem?_eq_getElem hi]; rfl⟩

private def Total (m : EmitM α) : Prop := ∀ s, ∃ a t, m.run s = .ok (a, t)

private theorem Total.pure (a : α) : Total (pure a) := fun s => ⟨a, s, rfl⟩

private theorem Total.bind {m : EmitM α} {k : α → EmitM β}
    (hm : Total m) (hk : ∀ a, Total (k a)) : Total (m >>= k) := by
  intro s
  obtain ⟨a, t, hm⟩ := hm s
  obtain ⟨b, u, hk⟩ := hk a t
  refine ⟨b, u, ?_⟩
  change Except.bind (m s) (fun p => k p.1 p.2) = _
  change m s = _ at hm
  change k a t = _ at hk
  simp [hm, hk, Except.bind]

private theorem Total.forM {xs : List α} {k : α → EmitM Unit}
    (h : ∀ x ∈ xs, Total (k x)) : Total (xs.forM k) := by
  induction xs with
  | nil => exact Total.pure ()
  | cons x xs ih =>
    rw [List.forM_eq_forM, List.forM_cons]
    exact (h x (by simp)).bind (fun _ => ih (by intro y hy; exact h y (by simp [hy])))

private theorem Total.mapM {xs : List α} {k : α → EmitM β}
    (h : ∀ x ∈ xs, Total (k x)) : Total (xs.mapM k) := by
  induction xs with
  | nil => exact Total.pure []
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact (h x (by simp)).bind (fun y =>
      (ih (by intro z hz; exact h z (by simp [hz]))).bind (fun ys => Total.pure (y :: ys)))

private theorem operand_total (path : OpPath) (f : ResolvedFunction) (block : BlockPath)
    (ty : LLType) (value : ResolvedValue)
    (h : ValidResolvedValue f.header.params.length
      (f.blocks.toList.flatMap (·.insts)).length value) :
    Total (operand path f (definitionLocations path f) block ty value) := by
  intro s
  cases value with
  | ref id =>
    obtain ⟨ref, hr⟩ := lookup_total path f id h
    exact ⟨ref, s, by simp only [operand, literalOps, Array.append_empty, hr]; rfl⟩
  | intConst n =>
    exact ⟨.result (block.child s.size) 0, s ++ literalOps ty (.intConst n), rfl⟩

private theorem typedOperand_total (path : OpPath) (f : ResolvedFunction) (block : BlockPath)
    (err : String) (ty : LLType) (value : ResolvedValue)
    (h : ValidResolvedValue f.header.params.length
      (f.blocks.toList.flatMap (·.insts)).length value) (ht : f.HasType ty value) :
    Total (typedOperand path f (definitionLocations path f) block err ty value) := by
  unfold typedOperand
  apply (operand_total path f block ty value h).bind
  intro ref
  cases value with
  | ref id =>
    change f.valueType id = some ty at ht
    simpa [ht] using Total.pure ref
  | intConst n => exact Total.pure ref

private theorem appendOp_total (op : Op) : Total (appendOp op) :=
  fun s => ⟨(), s.push op, rfl⟩

private theorem instruction_total (path : OpPath) (f : ResolvedFunction) (block : BlockPath)
    (inst : ResolvedInst) (h : ValidResolvedInst f.header.params.length
      (f.blocks.toList.flatMap (·.insts)).length f.blocks.size inst) :
    Total (instruction path f (definitionLocations path f) block inst) := by
  cases inst with
  | phi => exact Total.pure ()
  | bin bin =>
    cases bin with
    | bin code ty lhs rhs =>
      exact (operand_total path f block ty lhs h.1).bind (fun l =>
        (operand_total path f block ty rhs h.2).bind (fun r => appendOp_total _))

private theorem edge_inputs_ready (h : FunctionDomain f) (hb : f.blocks[src]? = some source)
    (hd : dst ∈ source.terminator.successors) :
    ∃ target inputs, f.blocks[dst]? = some target ∧
      selectPhiInputs src target.insts = some inputs ∧
      ∀ input ∈ inputs, ValidResolvedValue f.header.params.length
        (f.blocks.toList.flatMap (·.insts)).length input.2 ∧ f.HasType input.1 input.2 := by
  have hsrc : source ∈ f.blocks.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)
  have hdst := (h.successors source hsrc dst hd).2
  let target := f.blocks[dst]
  have ht : f.blocks[dst]? = some target := Array.getElem?_eq_getElem hdst
  have hz : (target, dst) ∈ f.blocks.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using ht)
  have hp := (h.phis target dst hz).2
  obtain ⟨inputs, hi⟩ := LLVMLowering.selectPhiInputs_exists (src := src) (insts := target.insts)
    (fun ty incoming hm => LLVMLowering.HasPredEdges.phiInput (hp ty incoming hm).2 hb hd)
  refine ⟨target, inputs, ht, hi, ?_⟩
  intro input hm
  obtain ⟨inst, hin, hr⟩ := (LLVMLowering.selectPhiInputs_sound hi).mem_right hm
  have hin := (List.mem_filter.mp hin).1
  cases inst with
  | bin => cases hr
  | phi ty incoming =>
    obtain ⟨rfl, hv⟩ := hr
    have hvalid := ((h.references target (Array.mem_toList_iff.mpr (Array.mem_of_getElem? ht))).1
      _ hin) _ hv
    refine ⟨hvalid.2, ?_⟩
    cases he : input.2 with
    | intConst => trivial
    | ref id => exact h.phiTypes dst target input.1 incoming src id ht hin (he ▸ hv)

private theorem edge_total (path : OpPath) (f : ResolvedFunction) (h : FunctionDomain f)
    (block : BlockPath) (hb : f.blocks[src]? = some source)
    (hd : dst ∈ source.terminator.successors) :
    Total (edge path f (definitionLocations path f) block src dst) := by
  obtain ⟨target, inputs, ht, hi, hv⟩ := edge_inputs_ready h hb hd
  simp only [edge, ht, hi]
  apply Total.bind (Total.mapM (fun input hm =>
    typedOperand_total path f block _ input.1 input.2 (hv input hm).1 (hv input hm).2))
  intro args
  exact Total.pure (bodyBlock path dst, args.toArray)

private theorem terminator_total (path : OpPath) (f : ResolvedFunction) (h : FunctionDomain f)
    (block : BlockPath) (hb : f.blocks[src]? = some source) :
    Total (terminator path f (definitionLocations path f) block src source.terminator) := by
  have hv := (h.references source (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb))).2
  cases ht : source.terminator with
  | ret v =>
    rw [ht] at hv
    exact (operand_total path f block f.header.retType v hv).bind (fun v => appendOp_total _)
  | br dst =>
    have hd : dst ∈ source.terminator.successors := by simp [ht, ResolvedTerminator.successors]
    exact (edge_total path f h block hb hd).bind (fun _ => appendOp_total _)
  | condBr c yes no =>
    rw [ht] at hv
    have hc : f.HasType (.int 1) c := by
      cases c with
      | intConst => trivial
      | ref id => exact h.conditionTypes src source id yes no hb ht
    have hy : yes ∈ source.terminator.successors := by simp [ht, ResolvedTerminator.successors]
    have hn : no ∈ source.terminator.successors := by simp [ht, ResolvedTerminator.successors]
    exact (typedOperand_total path f block _ (.int 1) c hv.1 hc).bind (fun _ =>
      (edge_total path f h block hb hy).bind (fun _ =>
        (edge_total path f h block hb hn).bind (fun _ => appendOp_total _)))

theorem expandBlock_total (path : OpPath) (h : FunctionDomain f)
    (hb : f.blocks[i]? = some b) :
    ∃ block, expandBlock path f (definitionLocations path f) b i = .ok block := by
  have hv := (h.references b (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb))).1
  have hi := Total.forM (fun inst hm => instruction_total path f (bodyBlock path i) inst (hv inst hm))
  have ht := hi.bind (fun _ => terminator_total path f h (bodyBlock path i) hb)
  obtain ⟨done, ops, hop⟩ := ht #[]
  cases done
  simp only [expandBlock, hop]
  exact ⟨_, rfl⟩

private theorem except_mapM_total {xs : List α} {k : α → Except String β}
    (h : ∀ x ∈ xs, ∃ y, k x = .ok y) : ∃ ys, xs.mapM k = .ok ys := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨y, hy⟩ := h x (by simp)
    obtain ⟨ys, hys⟩ := ih (by intro z hz; exact h z (by simp [hz]))
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys, bind, Except.bind, pure, Except.pure]⟩

/-- Totality uses the explicit source domain, with no successful-run premise. -/
theorem expandFunction_total (path : OpPath) (h : FunctionDomain f) :
    ∃ tree, expandFunction path f = .ok tree := by
  obtain ⟨blocks, hb⟩ := except_mapM_total (xs := f.blocks.toList.zipIdx)
    (k := fun (b, i) => expandBlock path f (definitionLocations path f) b i) (by
      rintro ⟨b, i⟩ hi
      exact expandBlock_total path h (by simpa using List.mk_mem_zipIdx_iff_getElem?.mp hi))
  refine ⟨functionOp f.header blocks, ?_⟩
  simp [expandFunction, h.checkBlocks, hb, bind, Except.bind, pure, Except.pure]

theorem expandModule_total (h : ModuleDomain m) : ∃ tree, expandModule m = .ok tree := by
  obtain ⟨functions, hf⟩ := except_mapM_total (xs := m.funcs.zipIdx)
    (k := fun (f, i) => expandFunction [⟨0, 0, i⟩] f) (by
      rintro ⟨f, i⟩ hi
      exact expandFunction_total _ (h f (List.fst_mem_of_mem_zipIdx hi)))
  exact ⟨moduleOp functions, by simp [expandModule, hf, bind, Except.bind, pure, Except.pure]⟩

#print axioms expandFunction_total
#print axioms expandModule_total

end Veir.SkeletonPrototype.LLVMExpansion
