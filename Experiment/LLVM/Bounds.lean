import Experiment.LLVM.Correspondence
import Experiment.LLVM.Checked

namespace Veir.SkeletonPrototype.LLVMExpansion

open LLVMParserProp NameResolutionSketch
open LLVMLowering (lowerType instructionType)

def BoundValue (tree : Op) (path : OpPath) (ref : ValueRef) : Prop :=
  ∃ localRef, ref = localRef.prefixed path ∧ (tree.valueType localRef).isSome

def BoundBlock (tree : Op) (path : OpPath) (ref : BlockPath) : Prop :=
  ∃ localRef, ref = localRef.prefixed path ∧ (tree.blockAt localRef).isSome

def SafeLeaf (tree : Op) (path : OpPath) (op : Op) : Prop :=
  op.regions = [] ∧ (∀ ref ∈ op.label.operands, BoundValue tree path ref) ∧
    ∀ ref ∈ op.label.successors, BoundBlock tree path ref

theorem leaf_safe (hv : ∀ ref ∈ operands, BoundValue tree path ref)
    (hb : ∀ ref ∈ successors, BoundBlock tree path ref) :
    SafeLeaf tree path (leaf code props results operands successors) := ⟨rfl, hv, hb⟩

theorem constant_safe : SafeLeaf tree path (constant ty n) := by
  cases ty
  exact leaf_safe (by simp) (by simp)

theorem lookup_source_type {id : ValueId}
    (h : lookup path f (definitionLocations path f) id = .ok ref) :
    ∃ ty, f.valueType id = some ty := by
  cases id with
  | param i =>
    by_cases hi : i < f.header.params.length
    · exact ⟨f.header.params[i].ty, by simp [ResolvedFunction.valueType, hi]⟩
    · simp [lookup, hi] at h
  | inst i =>
    cases hx : (definitionLocations path f)[i]? with
    | none => simp [lookup, hx, throw, throwThe, MonadExceptOf.throw] at h
    | some v =>
      have hi : i < (f.blocks.toList.flatMap (·.insts)).length := by
        simpa only [definitionLocations_size] using (Array.getElem?_eq_some_iff.mp hx).1
      exact ⟨instructionType ((f.blocks.toList.flatMap (·.insts))[i]), by
        simp only [ResolvedFunction.valueType, List.getElem?_eq_getElem hi, Option.map_some]
        rfl⟩

theorem lookup_bound (hd : FunctionDomain f) (he : expandFunction path f = .ok tree)
    {id : ValueId} (h : lookup path f (definitionLocations path f) id = .ok ref) :
    BoundValue tree path ref := by
  obtain ⟨ty, ht⟩ := lookup_source_type h
  obtain ⟨localRef, hl, hv⟩ := lookup_type hd he ht
  exact ⟨localRef, Except.ok.inj (h.symm.trans hl), by simp [hv]⟩

theorem source_block_bound (he : expandFunction path f = .ok tree)
    (hb : f.blocks[i]? = some source) : BoundBlock tree path (bodyBlock path i) := by
  obtain ⟨blocks, rfl, hblocks⟩ := expandFunction_blocks he
  obtain ⟨target, ht, _⟩ := expanded_block_at hblocks hb
  refine ⟨bodyBlock [] i, ?_, ?_⟩
  · simp [BlockPath.prefixed, bodyBlock]
  · simp [functionOp_blockAt, ht]

theorem operand_checked (hd : FunctionDomain f)
    (he : expandFunction path f = .ok (functionOp f.header blocks))
    (hb : blocks[i]? = some target) :
    Checked target.operations.toArray (SafeLeaf (functionOp f.header blocks) path)
      (BoundValue (functionOp f.header blocks) path)
      (operand path f (definitionLocations path f) (bodyBlock path i) ty value) := by
  intro s v t hr ⟨tail, hfinal⟩ hs
  obtain ⟨hstate, hvalue⟩ := operand_shape hr
  cases value with
  | ref id =>
    refine ⟨lookup_bound hd he hvalue, ?_⟩
    simpa [hstate, literalOps] using hs
  | intConst n =>
    have localDef : BlockDefines (bodyBlock path i) target.arguments t v (lowerType ty) := by
      refine .inr ⟨s.size, 0, constant ty n, hvalue, ?_, ?_⟩
      · rw [hstate]
        simp [literalOps]
      · cases ty; rfl
    have fullDef : BlockDefines (bodyBlock path i) target.arguments target.operations.toArray
        v (lowerType ty) := by rw [hfinal]; exact localDef.append tail
    obtain ⟨localRef, hv, ht⟩ := fullDef.in_function hb (header := f.header)
    refine ⟨⟨localRef, hv, by simp [ht]⟩, ?_⟩
    rw [hstate]
    intro op hop
    rcases Array.mem_append.mp hop with hop | hop
    · exact hs op hop
    · simp only [literalOps, Array.mem_singleton] at hop
      subst op
      exact constant_safe

theorem typedOperand_underlying
    (h : (typedOperand path f defs block err ty value).run s = .ok (v, t)) :
    (operand path f defs block ty value).run s = .ok (v, t) := by
  obtain ⟨ref, mid, ho, ht⟩ := emit_bind_ok.mp h
  cases value with
  | intConst => cases ht; exact ho
  | ref id =>
    by_cases hc : f.valueType id == some ty
    · have hp : (pure ref : EmitM ValueRef).run mid = .ok (v, t) := by simpa [hc] using ht
      cases hp
      exact ho
    · simp [hc, StateT.run, StateT.bind, StateT.lift, bind, throw, throwThe,
        MonadExceptOf.throw, Except.bind] at ht

theorem typedOperand_checked (hd : FunctionDomain f)
    (he : expandFunction path f = .ok (functionOp f.header blocks))
    (hb : blocks[i]? = some target) :
    Checked target.operations.toArray (SafeLeaf (functionOp f.header blocks) path)
      (BoundValue (functionOp f.header blocks) path)
      (typedOperand path f (definitionLocations path f) (bodyBlock path i) err ty value) :=
  fun s v t h => operand_checked hd he hb s v t (typedOperand_underlying h)

theorem instruction_checked (hd : FunctionDomain f)
    (he : expandFunction path f = .ok (functionOp f.header blocks))
    (hb : blocks[i]? = some target) :
    Checked target.operations.toArray (SafeLeaf (functionOp f.header blocks) path)
      (fun _ => True) (instruction path f (definitionLocations path f) (bodyBlock path i) inst) := by
  cases inst with
  | phi => exact Checked.pure trivial
  | bin bin =>
    cases bin with
    | bin code ty lhs rhs =>
      apply (operand_checked hd he hb).bind
      · intro l hl
        apply (operand_checked hd he hb).bind
        · intro r hr
          apply Checked.appendOp
          cases code <;> exact leaf_safe (by simp_all) (by simp)
        · intro r; exact appendOp_grows
      · intro l
        exact operand_grows.bind (fun _ => appendOp_grows)

theorem edge_checked (hd : FunctionDomain f)
    (he : expandFunction path f = .ok (functionOp f.header blocks))
    (hb : blocks[i]? = some target) :
    Checked target.operations.toArray (SafeLeaf (functionOp f.header blocks) path)
      (fun pair => BoundBlock (functionOp f.header blocks) path pair.1 ∧
        ∀ ref ∈ pair.2, BoundValue (functionOp f.header blocks) path ref)
      (edge path f (definitionLocations path f) (bodyBlock path i) src dst) := by
  cases ht : f.blocks[dst]? with
  | none => simpa only [edge, ht] using Checked.throw
  | some dest =>
    cases hi : LLVMLowering.selectPhiInputs src dest.insts with
    | none => simpa only [edge, ht, hi] using Checked.throw
    | some inputs =>
      simp only [edge, ht, hi]
      apply (Checked.mapM (fun _ _ => typedOperand_checked hd he hb)
        (fun _ _ => typedOperand_grows)).bind
      · intro args ha
        exact Checked.pure ⟨source_block_bound he ht, by simpa using ha⟩
      · intro args; exact Grows.pure (bodyBlock path dst, args.toArray)

theorem terminator_checked (hd : FunctionDomain f)
    (he : expandFunction path f = .ok (functionOp f.header blocks))
    (hb : blocks[i]? = some target) :
    Checked target.operations.toArray (SafeLeaf (functionOp f.header blocks) path)
      (fun _ => True) (terminator path f (definitionLocations path f) (bodyBlock path i) src term) := by
  cases term with
  | ret v =>
    apply (operand_checked hd he hb).bind
    · intro ref href
      exact Checked.appendOp (leaf_safe (by simpa using href) (by simp))
    · intro ref; exact appendOp_grows
  | br dst =>
    apply (edge_checked hd he hb).bind
    · rintro ⟨dest, args⟩ ⟨hdest, hargs⟩
      exact Checked.appendOp (leaf_safe hargs (by simpa using hdest))
    · intro pair; exact appendOp_grows
  | condBr c yes no =>
    apply (typedOperand_checked hd he hb).bind
    · intro cond hcond
      apply (edge_checked hd he hb).bind
      · rintro ⟨y, ys⟩ ⟨hy, hys⟩
        apply (edge_checked hd he hb).bind
        · rintro ⟨n, ns⟩ ⟨hn, hns⟩
          apply Checked.appendOp
          apply leaf_safe
          · intro ref hr
            simp only [Array.mem_append, Array.mem_singleton] at hr
            rcases hr with (rfl | hr) | hr
            · exact hcond
            · exact hys _ hr
            · exact hns _ hr
          · simpa using And.intro hy hn
        · intro pair; exact appendOp_grows
      · intro pair; exact edge_grows.bind (fun _ => appendOp_grows)
    · intro cond
      exact edge_grows.bind (fun _ => edge_grows.bind (fun _ => appendOp_grows))

theorem expanded_block_safe (hd : FunctionDomain f)
    (he : expandFunction path f = .ok (functionOp f.header blocks))
    (hb : blocks[i]? = some target)
    (hx : expandBlock path f (definitionLocations path f) source i = .ok target) :
    ∀ op ∈ target.operations, SafeLeaf (functionOp f.header blocks) path op := by
  have hc := (Checked.forM (xs := source.insts)
    (fun inst _ => instruction_checked (inst := inst) hd he hb)
    (fun inst _ => instruction_grows (inst := inst))).bind
      (fun _ _ => terminator_checked (src := i) (term := source.terminator) hd he hb)
      (fun _ => terminator_grows)
  unfold expandBlock at hx
  obtain ⟨⟨done, ops⟩, hrun, ht⟩ := Except.bind_eq_ok.mp hx
  cases done
  cases ht
  have hs := (hc #[] () ops hrun ⟨#[], by simp⟩ (by simp)).2
  simpa using hs

end Veir.SkeletonPrototype.LLVMExpansion
