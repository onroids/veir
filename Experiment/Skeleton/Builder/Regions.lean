import Experiment.Skeleton.Builder.Blocks

namespace Veir.SkeletonPrototype.RecursiveMaterializer

variable {Code : Type} [HasOpInfo Code]

inductive BlocksPlaced (entry : IRContext Code) (ctx : WfIRContext Code) :
    List (Block (Operation Code)) → List (BlockLayout OperationLayout) → Prop
  | nil : BlocksPlaced entry ctx [] []
  | cons {source layout sources layouts} :
      BlockPlaced entry ctx layout.pointer source.arguments source.operations layout.operations →
      BlocksPlaced entry ctx sources layouts →
      BlocksPlaced entry ctx (source :: sources) (layout :: layouts)

theorem BlocksPlaced.arenaExtends {entry : IRContext Code} {before after : WfIRContext Code}
    {sources layouts} (h : BlocksPlaced entry before sources layouts)
    (frame : ArenaExtends before.raw after.raw) : BlocksPlaced entry after sources layouts := by
  induction h with
  | nil => exact .nil
  | cons body _ ih => exact .cons (body.arenaExtends frame) ih

theorem BlocksPlaced.appendBlock {entry : IRContext Code} {before after : WfIRContext Code}
    {sources layouts} (h : BlocksPlaced entry before sources layouts)
    {block : BlockPtr} {region : RegionPtr}
    {hb : block.InBounds before.raw} {hi : (BlockInsertPoint.atEnd region).InBounds before.raw}
    (blockDetached : block.getParent! before.raw = none)
    (regionDetached : region.getParent! before.raw = none)
    (run : WfRewriter.insertBlock before block (.atEnd region) hb hi = some after) :
    BlocksPlaced entry after sources layouts := by
  induction h with
  | nil => exact .nil
  | cons body _ ih => exact .cons (body.appendBlock blockDetached regionDetached run) ih

theorem BlocksPlaced.append {entry : IRContext Code} {ctx : WfIRContext Code}
    {as al bs bl} (a : BlocksPlaced entry ctx as al) (b : BlocksPlaced entry ctx bs bl) :
    BlocksPlaced entry ctx (as ++ bs) (al ++ bl) := by
  induction a with
  | nil => exact b
  | cons body _ ih => exact .cons body ih

theorem BlocksPlaced.root_fresh {entry : IRContext Code} {ctx : WfIRContext Code}
    {sources layouts} (h : BlocksPlaced entry ctx sources layouts)
    (hp : ptr ∈ (layouts.map BlockLayout.pointer).toArray) : ¬ptr.InBounds entry := by
  induction h with
  | nil => simp at hp
  | cons body _ ih =>
    simp only [List.map_cons, List.mem_toArray, List.mem_cons] at hp
    rcases hp with rfl | hm
    · exact body.freshBlock
    · exact ih (by simpa using hm)

structure BlockListState (entry : IRContext Code) (ctx : WfIRContext Code)
    (region : RegionPtr) (sources : List (Block (Operation Code)))
    (layouts : List (BlockLayout OperationLayout)) : Prop where
  safe : Veir.AllocationSafe ctx.raw
  oldArena : ArenaExtends entry ctx.raw
  freshRegion : ¬region.InBounds entry
  placed : BlocksPlaced entry ctx sources layouts
  detached : region.getParent! ctx.raw = none
  blocks : region.BlockChain ctx.raw (layouts.map BlockLayout.pointer).toArray

theorem BlockListState.extend {entry : IRContext Code} {before allocated after : WfIRContext Code}
    {region : RegionPtr} {sources : List (Block (Operation Code))}
    {layouts : List (BlockLayout OperationLayout)}
    (state : BlockListState entry before region sources layouts)
    {source : Block (Operation Code)} {layout : BlockLayout OperationLayout}
    (blockProof : ChildListState before.raw allocated layout.pointer source.arguments source.operations layout.operations)
    {hb : layout.pointer.InBounds allocated.raw}
    {hi : (BlockInsertPoint.atEnd region).InBounds allocated.raw}
    (run : WfRewriter.insertBlock allocated layout.pointer (.atEnd region) hb hi = some after) :
    BlockListState entry after region (sources ++ [source]) (layouts ++ [layout]) := by
  have raw := wfInsertBlock_raw run
  have detached := (blockProof.oldArena.region_parent state.blocks.inBounds).trans state.detached
  have chain := blockProof.oldArena.blockChain allocated.wellFormed state.blocks
  have body := blockProof.toBlockPlaced.before state.oldArena
  have placedPrefix := (state.placed.arenaExtends blockProof.oldArena).appendBlock blockProof.detached detached run
  refine {
    safe := blockProof.safe.insertBlock raw
    oldArena := (state.oldArena.trans blockProof.oldArena).appendBlock body.freshBlock
      state.freshRegion (fun last hl => state.placed.root_fresh (by have := chain.last; grind)) raw
    freshRegion := state.freshRegion
    placed := placedPrefix.append (.cons (body.appendBlock blockProof.detached detached run) .nil)
    detached := by grind
    blocks := ?_ }
  simpa only [List.map_append, List.map_singleton, List.append_toArray, Array.push_eq_append]
    using wfAppendBlock_chain chain run

/-- The block-list subexpression of `allocationAlgebra`. -/
def blocksAction (region : RegionPtr) (sources : List (Block (Operation Code))) :
    BuildM Code (List (BlockLayout OperationLayout)) :=
  sources.mapM fun source => do
    let layout ← blockAction source
    attachBlock region layout.pointer
    return layout

attribute [local simp] StateT.run StateT.bind StateT.get StateT.set StateT.pure StateT.lift
  bind pure get getThe MonadState.get MonadStateOf.get set MonadStateOf.set
  Except.pure Except.bind throw throwThe MonadExceptOf.throw

theorem allocate_blocks_spec (sources : List (Block (Operation Code)))
    (childSpec : ∀ source ∈ sources, ∀ child ∈ source.operations,
      ∀ before : WfIRContext Code, Veir.AllocationSafe before.raw →
      ∃ out layout, (allocate child).run before = .ok (layout, out) ∧
        ShapeAllocated before.raw out child layout)
    {entry : IRContext Code} {ctx : WfIRContext Code} {region : RegionPtr}
    {prefixSources : List (Block (Operation Code))} {prefixLayouts : List (BlockLayout OperationLayout)}
    (state : BlockListState entry ctx region prefixSources prefixLayouts) :
    ∃ out layouts, (blocksAction region sources).run ctx = .ok (layouts, out) ∧
      BlockListState entry out region (prefixSources ++ sources) (prefixLayouts ++ layouts) := by
  cases sources with
  | nil => exact ⟨ctx, [], by simp [blocksAction], by simpa using state⟩
  | cons source rest =>
    obtain ⟨allocated, layout, blockRun, blockProof⟩ := allocate_block_spec source
      (childSpec source (by simp)) ctx state.safe
    have blockIn := blockProof.operations.blockInBounds
    have regionIn := (blockProof.oldArena.regions _ state.blocks.inBounds).1
    obtain ⟨attached, appendRun⟩ := wfAppendBlock_total blockIn regionIn blockProof.detached
    have next := state.extend blockProof appendRun
    obtain ⟨out, layouts, tailRun, tailState⟩ := allocate_blocks_spec rest
      (fun block hm child hc before safe => childSpec block (by simp [hm]) child hc before safe) next
    refine ⟨out, layout :: layouts, ?_, ?_⟩
    · simp [blocksAction, attachBlock, require, BlockInsertPoint.InBounds] at tailRun
      simp only [StateT.run] at blockRun
      simp [blocksAction, attachBlock, require, BlockInsertPoint.InBounds, blockIn, regionIn,
        blockRun, appendRun, tailRun]
    · simpa [List.append_assoc] using tailState
termination_by sources.length

/-- The region subexpression of `allocationAlgebra`. -/
def regionAction (source : Region (Operation Code)) : BuildM Code (RegionLayout OperationLayout) := do
  let ptr ← createRegion
  let blocks ← blocksAction ptr source.blocks
  return ⟨ptr, blocks⟩

theorem allocate_region_spec (source : Region (Operation Code))
    (childSpec : ∀ block ∈ source.blocks, ∀ child ∈ block.operations,
      ∀ before : WfIRContext Code, Veir.AllocationSafe before.raw →
      ∃ out layout, (allocate child).run before = .ok (layout, out) ∧
        ShapeAllocated before.raw out child layout)
    (ctx : WfIRContext Code) (safe : Veir.AllocationSafe ctx.raw) :
    ∃ out layout, (regionAction source).run ctx = .ok (layout, out) ∧
      BlockListState ctx.raw out layout.pointer source.blocks layout.blocks := by
  obtain ⟨allocated, ptr, run, nextSafe⟩ := wfCreateRegion_total safe
  have raw := wfCreateRegion_raw run
  have state : BlockListState ctx.raw allocated ptr [] [] := {
    safe := nextSafe
    oldArena := (ArenaExtends.refl ctx.raw).createRegion raw
    freshRegion := WfRewriter.createRegion_new_not_inBounds run
    placed := .nil
    detached := by grind
    blocks := by constructor <;> grind }
  obtain ⟨out, layouts, blocksRun, result⟩ := allocate_blocks_spec source.blocks childSpec state
  refine ⟨out, ⟨ptr, layouts⟩, ?_, by simpa using result⟩
  simp only [StateT.run] at blocksRun
  simp [regionAction, createRegion, require, run, blocksRun]

end Veir.SkeletonPrototype.RecursiveMaterializer
