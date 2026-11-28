import Experiment.Skeleton.Builder.Children
import Experiment.Skeleton.Builder.Containers

namespace Veir.SkeletonPrototype.RecursiveMaterializer

variable {Code : Type} [HasOpInfo Code]

theorem ChildrenPlaced.before {entry before : IRContext Code} {ctx : WfIRContext Code}
    {sources layouts} (h : ChildrenPlaced before ctx sources layouts)
    (frame : ArenaExtends entry before) : ChildrenPlaced entry ctx sources layouts := by
  induction h with
  | nil => exact .nil
  | cons fresh domain shape _ ih => exact .cons (fresh.before frame) domain shape ih

theorem ChildrenPlaced.appendBlock {entry : IRContext Code} {before after : WfIRContext Code}
    {sources layouts} (h : ChildrenPlaced entry before sources layouts)
    {block : BlockPtr} {region : RegionPtr}
    {hb : block.InBounds before.raw} {hi : (BlockInsertPoint.atEnd region).InBounds before.raw}
    (blockDetached : block.getParent! before.raw = none)
    (regionDetached : region.getParent! before.raw = none)
    (run : WfRewriter.insertBlock before block (.atEnd region) hb hi = some after) :
    ChildrenPlaced entry after sources layouts := by
  induction h with
  | nil => exact .nil
  | cons fresh domain shape _ ih =>
    exact .cons fresh domain (shape.appendBlock blockDetached regionDetached run) ih

theorem BlockPlaced.before {entry before : IRContext Code} {ctx : WfIRContext Code}
    {block args sources layouts} (h : BlockPlaced before ctx block args sources layouts)
    (frame : ArenaExtends entry before) : BlockPlaced entry ctx block args sources layouts :=
  ⟨fun hp => h.freshBlock (frame.blocks _ hp).1, h.placed.before frame, h.arguments, h.operations⟩

theorem BlockPlaced.arenaExtends {entry : IRContext Code} {before after : WfIRContext Code}
    {block args sources layouts} (h : BlockPlaced entry before block args sources layouts)
    (frame : ArenaExtends before.raw after.raw) : BlockPlaced entry after block args sources layouts :=
  ⟨h.freshBlock, h.placed.arenaExtends frame,
    (frame.block_arguments h.operations.blockInBounds).trans h.arguments,
    frame.opChain after.wellFormed h.operations⟩

theorem BlockPlaced.appendBlock {entry : IRContext Code} {before after : WfIRContext Code}
    {body args sources layouts} (h : BlockPlaced entry before body args sources layouts)
    {block : BlockPtr} {region : RegionPtr}
    {hb : block.InBounds before.raw} {hi : (BlockInsertPoint.atEnd region).InBounds before.raw}
    (blockDetached : block.getParent! before.raw = none)
    (regionDetached : region.getParent! before.raw = none)
    (run : WfRewriter.insertBlock before block (.atEnd region) hb hi = some after) :
    BlockPlaced entry after body args sources layouts := by
  have raw := wfInsertBlock_raw run
  refine ⟨h.freshBlock, h.placed.appendBlock blockDetached regionDetached run, ?_, ?_⟩
  · have same : body.getArgumentTypes! after.raw = body.getArgumentTypes! before.raw := by
      apply Array.ext <;> grind
    exact same.trans h.arguments
  · have chain := h.operations
    apply BlockPtr.OpChain_unchanged chain <;> grind

/-- The detached block subexpression of `allocationAlgebra`. -/
def blockAction (source : Block (Operation Code)) : BuildM Code (BlockLayout OperationLayout) := do
  let ptr ← createBlock source.arguments
  let operations ← childrenAction ptr source.operations
  return ⟨ptr, operations⟩

attribute [local simp] StateT.run StateT.bind StateT.get StateT.set StateT.pure StateT.lift
  bind pure get getThe MonadState.get MonadStateOf.get set MonadStateOf.set
  Except.pure Except.bind throw throwThe MonadExceptOf.throw

/-- Arbitrarily many children, including the empty list. The only recursive
premise is the ordinary allocation induction hypothesis for those children. -/
theorem allocate_block_spec (source : Block (Operation Code))
    (childSpec : ∀ child ∈ source.operations, ∀ before : WfIRContext Code, Veir.AllocationSafe before.raw →
      ∃ out layout, (allocate child).run before = .ok (layout, out) ∧
        ShapeAllocated before.raw out child layout)
    (ctx : WfIRContext Code) (safe : Veir.AllocationSafe ctx.raw) :
    ∃ out layout, (blockAction source).run ctx = .ok (layout, out) ∧
      ChildListState ctx.raw out layout.pointer source.arguments source.operations layout.operations := by
  obtain ⟨allocated, ptr, run, nextSafe⟩ := wfCreateDetachedBlock_total safe source.arguments
  obtain ⟨fresh, empty, args, detached⟩ := wfCreateDetachedBlock_spec run
  have state : ChildListState ctx.raw allocated ptr source.arguments [] [] := {
    safe := nextSafe
    oldArena := (ArenaExtends.refl ctx.raw).createDetachedBlock (wfCreateBlock_raw run)
    freshBlock := fresh
    placed := .nil
    detached := detached
    arguments := args
    operations := empty }
  obtain ⟨out, layouts, childrenRun, result⟩ := allocate_children_spec source.operations childSpec state
  refine ⟨out, ⟨ptr, layouts⟩, ?_, by simpa using result⟩
  simp only [StateT.run] at childrenRun
  simp [blockAction, createBlock, require, run, childrenRun]

end Veir.SkeletonPrototype.RecursiveMaterializer
