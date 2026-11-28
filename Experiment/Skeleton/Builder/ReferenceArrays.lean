import Experiment.Skeleton.Builder.ReferenceBounds

namespace Veir.SkeletonPrototype.RecursiveMaterializer

variable {Code : Type} [HasOpInfo Code]

/-- Proof bridge from the executable array loop to structural list induction. -/
theorem array_forM_list {m : Type → Type} [Monad m] (xs : Array α) (f : α → m Unit) :
    forM xs f = forM xs.toList f := by
  change xs.foldlM (fun _ a => f a) () = _
  rw [← Array.foldlM_toList]
  induction xs.toList with
  | nil => rfl
  | cons x xs ih => simpa [List.foldlM, List.forM] using congrArg (fun action => f x >>= fun _ => action) ih

attribute [local simp] StateT.run StateT.bind StateT.get StateT.set StateT.pure StateT.lift
  bind pure get getThe MonadState.get MonadStateOf.get set MonadStateOf.set
  Except.pure Except.bind throw throwThe MonadExceptOf.throw

theorem pushValue_run {ctx : WfIRContext Code} {layout : OperationLayout} {op : OperationPtr}
    (lookup : layout.value ref = some value) (ho : op.InBounds ctx.raw) (hv : value.InBounds ctx.raw) :
    (pushValue layout op ref).run ctx = .ok ((), WfRewriter.pushOperand ctx op value ho hv) := by
  simp [pushValue, require, lookup, ho, hv]

theorem pushSuccessor_run {ctx : WfIRContext Code} {layout : OperationLayout} {op : OperationPtr}
    (lookup : layout.blockAt ref = some block) (ho : op.InBounds ctx.raw) (hb : block.pointer.InBounds ctx.raw) :
    (pushSuccessor layout op ref).run ctx = .ok ((), WfRewriter.pushBlockOperand ctx op block.pointer ho hb) := by
  simp [pushSuccessor, require, lookup, ho, hb]

theorem wire_values_spec (refs : List ValueRef) (layout : OperationLayout) (p : Placement)
    (lookup : ∀ ref ∈ refs, layout.value ref = some (p.value ref))
    (ctx : WfIRContext Code) (op : OperationPtr) (ho : op.InBounds ctx.raw)
    (bounds : ∀ ref ∈ refs, (p.value ref).InBounds ctx.raw) :
    ∃ out, (refs.forM (pushValue layout op)).run ctx = .ok ((), out) ∧ StaticFrame ctx out ∧
      op.getOperands! out.raw = op.getOperands! ctx.raw ++ (refs.map p.value).toArray ∧
      (∀ other : OperationPtr, other.getSuccessors! out.raw = other.getSuccessors! ctx.raw) ∧
      (∀ other : OperationPtr, other ≠ op → other.getOperands! out.raw = other.getOperands! ctx.raw) := by
  induction refs generalizing ctx with
  | nil => exact ⟨ctx, by simp, .refl _, by simp, fun _ => rfl, fun _ _ => rfl⟩
  | cons ref rest ih =>
    let next := WfRewriter.pushOperand ctx op (p.value ref) ho (bounds ref (by simp))
    have frame : StaticFrame ctx next := .pushValue ho _
    have headRun := pushValue_run (lookup ref (by simp)) ho (bounds ref (by simp))
    obtain ⟨out, tailRun, tailFrame, operands, successors, others⟩ := ih
      (fun value hm => lookup value (by simp [hm])) next (frame.bounds (.operation op) ho)
      (fun value hm => frame.bounds (.value _) (bounds value (by simp [hm])))
    refine ⟨out, ?_, frame.trans tailFrame, ?_, ?_, ?_⟩
    · simp only [StateT.run] at headRun tailRun
      simp [List.forM, headRun, tailRun, next] at *
    · dsimp [next] at operands
      rw [WfRewriter.pushOperand, OperationPtr.getOperands!_pushOperand, ite_eq_left rfl] at operands
      have mapped : ((ref :: rest).map p.value).toArray = #[p.value ref] ++ (rest.map p.value).toArray :=
        List.toArray_cons _ _
      rw [operands, mapped, Array.push_eq_append, Array.append_assoc]
    · intro other
      exact (successors other).trans (by simp [next, WfRewriter.pushOperand])
    · intro other hn
      exact (others other hn).trans (by simp [next, WfRewriter.pushOperand, hn])

theorem wire_successors_spec (refs : List BlockPath) (layout : OperationLayout) (p : Placement)
    (lookup : ∀ ref ∈ refs, ∃ block, layout.blockAt ref = some block ∧ block.pointer = p.block ref)
    (ctx : WfIRContext Code) (op : OperationPtr) (ho : op.InBounds ctx.raw)
    (bounds : ∀ ref ∈ refs, (p.block ref).InBounds ctx.raw) :
    ∃ out, (refs.forM (pushSuccessor layout op)).run ctx = .ok ((), out) ∧ StaticFrame ctx out ∧
      op.getSuccessors! out.raw = op.getSuccessors! ctx.raw ++ (refs.map p.block).toArray ∧
      (∀ other : OperationPtr, other.getOperands! out.raw = other.getOperands! ctx.raw) ∧
      (∀ other : OperationPtr, other ≠ op → other.getSuccessors! out.raw = other.getSuccessors! ctx.raw) := by
  induction refs generalizing ctx with
  | nil => exact ⟨ctx, by simp, .refl _, by simp, fun _ => rfl, fun _ _ => rfl⟩
  | cons ref rest ih =>
    obtain ⟨block, blockLookup, ptr⟩ := lookup ref (by simp)
    have hb : block.pointer.InBounds ctx.raw := ptr ▸ bounds ref (by simp)
    let next := WfRewriter.pushBlockOperand ctx op block.pointer ho hb
    have frame : StaticFrame ctx next := .pushSuccessor ho hb
    have headRun := pushSuccessor_run blockLookup ho hb
    obtain ⟨out, tailRun, tailFrame, successors, operands, others⟩ := ih
      (fun value hm => lookup value (by simp [hm])) next (frame.bounds (.operation op) ho)
      (fun value hm => frame.bounds (.block _) (bounds value (by simp [hm])))
    refine ⟨out, ?_, frame.trans tailFrame, ?_, ?_, ?_⟩
    · simp only [StateT.run] at headRun tailRun
      simp [List.forM, headRun, tailRun, next] at *
    · dsimp [next] at successors
      rw [WfRewriter.pushBlockOperand, OperationPtr.getSuccessors!_pushBlockOperand, ite_eq_left rfl] at successors
      have mapped : ((ref :: rest).map p.block).toArray = #[p.block ref] ++ (rest.map p.block).toArray :=
        List.toArray_cons _ _
      rw [successors, mapped, Array.push_eq_append, ptr, Array.append_assoc]
    · intro other
      exact (operands other).trans (by simp [next, WfRewriter.pushBlockOperand])
    · intro other hn
      exact (others other hn).trans (by simp [next, WfRewriter.pushBlockOperand, OperationPtr.getSuccessors!_pushBlockOperand, hn])

end Veir.SkeletonPrototype.RecursiveMaterializer
