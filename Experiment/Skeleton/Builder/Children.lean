import Experiment.Skeleton.Builder.Materializer
import Experiment.Skeleton.Builder.RepresentationFrame
import Experiment.Skeleton.Builder.LayoutLemmas

namespace Veir.SkeletonPrototype.RecursiveMaterializer

variable {Code : Type} [HasOpInfo Code]

/-- Internal ordered-prefix invariant. The lists are fixed inputs, and introduce
no existential layout choices into the public representation relation. -/
inductive ChildrenPlaced (entry : IRContext Code) (ctx : WfIRContext Code) :
    List (Operation Code) → List OperationLayout → Prop
  | nil : ChildrenPlaced entry ctx [] []
  | cons {source layout sources layouts} :
      FreshLayout entry layout → LayoutDomain source layout →
      (proofPlacement layout).Realizes ctx (eraseReferences source) →
      ChildrenPlaced entry ctx sources layouts →
      ChildrenPlaced entry ctx (source :: sources) (layout :: layouts)

theorem ChildrenPlaced.arenaExtends {entry : IRContext Code} {before after : WfIRContext Code}
    {sources layouts} (h : ChildrenPlaced entry before sources layouts)
    (frame : ArenaExtends before.raw after.raw) : ChildrenPlaced entry after sources layouts := by
  induction h with
  | nil => exact .nil
  | cons fresh domain shape _ ih => exact .cons fresh domain (shape.arenaExtends frame) ih

theorem ChildrenPlaced.append {entry : IRContext Code} {ctx : WfIRContext Code}
    {as al bs bl} (a : ChildrenPlaced entry ctx as al) (b : ChildrenPlaced entry ctx bs bl) :
    ChildrenPlaced entry ctx (as ++ bs) (al ++ bl) := by
  induction a with
  | nil => exact b
  | cons fresh domain shape _ ih => exact .cons fresh domain shape ih

theorem ChildrenPlaced.fresh {entry : IRContext Code} {ctx : WfIRContext Code}
    {sources layouts} (h : ChildrenPlaced entry ctx sources layouts) :
    ∀ layout ∈ layouts, FreshLayout entry layout := by
  induction h with
  | nil => simp
  | cons fresh _ _ _ ih => simpa using And.intro fresh ih

theorem ChildrenPlaced.root_fresh {entry : IRContext Code} {ctx : WfIRContext Code}
    {sources layouts} (h : ChildrenPlaced entry ctx sources layouts)
    (hp : ptr ∈ (layouts.map OperationLayout.pointer).toArray) : ¬ptr.InBounds entry := by
  simp only [List.mem_toArray, List.mem_map] at hp
  obtain ⟨layout, hl, rfl⟩ := hp
  exact (h.fresh layout hl).operations [] layout rfl

theorem ChildrenPlaced.length {entry : IRContext Code} {ctx : WfIRContext Code}
    {sources layouts} (h : ChildrenPlaced entry ctx sources layouts) : sources.length = layouts.length := by
  induction h <;> simp_all

theorem ChildrenPlaced.insert {entry : IRContext Code} {before after : WfIRContext Code}
    {sources layouts} (h : ChildrenPlaced entry before sources layouts)
    {target : BlockPtr} {root : OperationPtr}
    {ho : root.InBounds before.raw} {hi : (InsertPoint.atEnd target).InBounds before.raw}
    (detached : target.getParent! before.raw = none)
    (rootDetached : root.getParent! before.raw = none)
    (run : WfRewriter.insertOp before root (.atEnd target) ho hi = some after) :
    ChildrenPlaced entry after sources layouts := by
  induction h with
  | nil => exact .nil
  | cons fresh domain shape _ ih =>
    exact .cons fresh domain (shape.append run rootDetached
      (fun _ _ hp => shape.block_ne_detached detached hp)) ih

/-- Observations of a complete block, excluding its surrounding parent and
sibling links. The children already realize their complete erased shapes. -/
structure BlockPlaced (entry : IRContext Code) (ctx : WfIRContext Code)
    (block : BlockPtr) (args : Array TypeAttr)
    (sources : List (Operation Code)) (layouts : List OperationLayout) : Prop where
  freshBlock : ¬block.InBounds entry
  placed : ChildrenPlaced entry ctx sources layouts
  arguments : block.getArgumentTypes! ctx.raw = args
  operations : block.OpChain ctx.raw (layouts.map OperationLayout.pointer).toArray

/-- State carried while a detached block receives its children. The protected
entry arena predates this new block. -/
structure ChildListState (entry : IRContext Code) (ctx : WfIRContext Code)
    (block : BlockPtr) (args : Array TypeAttr)
    (sources : List (Operation Code)) (layouts : List OperationLayout) : Prop
    extends BlockPlaced entry ctx block args sources layouts where
  safe : Veir.AllocationSafe ctx.raw
  oldArena : ArenaExtends entry ctx.raw
  detached : block.getParent! ctx.raw = none

theorem ChildListState.extend {entry : IRContext Code} {before allocated after : WfIRContext Code}
    {block : BlockPtr} {args : Array TypeAttr}
    {sources : List (Operation Code)} {layouts : List OperationLayout}
    (state : ChildListState entry before block args sources layouts)
    {child : Operation Code} {layout : OperationLayout}
    (childProof : ShapeAllocated before.raw allocated child layout)
    {ho : layout.pointer.InBounds allocated.raw} {hi : (InsertPoint.atEnd block).InBounds allocated.raw}
    (run : WfRewriter.insertOp allocated layout.pointer (.atEnd block) ho hi = some after) :
    ChildListState entry after block args (sources ++ [child]) (layouts ++ [layout]) := by
  have raw := wfInsert_raw run
  have detached := (childProof.oldArena.block_parent state.operations.blockInBounds).trans state.detached
  have opChain := childProof.oldArena.opChain allocated.wellFormed state.operations
  have placedPrefix := (state.placed.arenaExtends childProof.oldArena).insert detached childProof.detached run
  have fresh := childProof.fresh.before state.oldArena
  have shape := childProof.shape.append run childProof.detached
    (fun _ _ hp => childProof.shape.block_ne_detached detached hp)
  refine {
    safe := childProof.safe.insertOp raw
    oldArena := (state.oldArena.trans childProof.oldArena).append (fresh.operations [] layout rfl)
      state.freshBlock (fun last hl => state.placed.root_fresh (by have := opChain.last; grind)) raw
    freshBlock := state.freshBlock
    placed := placedPrefix.append (.cons fresh childProof.domain shape .nil)
    detached := by grind
    arguments := ?_
    operations := ?_ }
  · have earlier := (childProof.oldArena.block_arguments state.operations.blockInBounds).trans state.arguments
    have unchanged : block.getArgumentTypes! after.raw = block.getArgumentTypes! allocated.raw := by
      apply Array.ext <;> grind
    exact unchanged.trans earlier
  · simpa only [List.map_append, List.map_singleton, List.append_toArray, Array.push_eq_append] using wfAppend_chain opChain run

/-- The operation-list expression already used by `allocationAlgebra`, named
only to state its proof. The executable materializer remains unchanged. -/
def childrenAction (block : BlockPtr) (sources : List (Operation Code)) : BuildM Code (List OperationLayout) :=
  (sources.map allocate).mapM fun action => do
    let layout ← action
    attach block layout.pointer
    return layout

attribute [local simp] StateT.run StateT.bind StateT.get StateT.set StateT.pure StateT.lift
  bind pure get getThe MonadState.get MonadStateOf.get set MonadStateOf.set
  Except.pure Except.bind throw throwThe MonadExceptOf.throw

theorem allocate_children_spec (sources : List (Operation Code))
    (childSpec : ∀ child ∈ sources, ∀ before : WfIRContext Code, Veir.AllocationSafe before.raw →
      ∃ out layout, (allocate child).run before = .ok (layout, out) ∧
        ShapeAllocated before.raw out child layout)
    {entry : IRContext Code} {ctx : WfIRContext Code} {block : BlockPtr}
    {args : Array TypeAttr}
    {prefixSources : List (Operation Code)} {prefixLayouts : List OperationLayout}
    (state : ChildListState entry ctx block args prefixSources prefixLayouts) :
    ∃ out layouts, (childrenAction block sources).run ctx = .ok (layouts, out) ∧
      ChildListState entry out block args
        (prefixSources ++ sources) (prefixLayouts ++ layouts) := by
  cases sources with
  | nil => exact ⟨ctx, [], by simp [childrenAction], by simpa using state⟩
  | cons child rest =>
    obtain ⟨allocated, layout, childRun, childProof⟩ := childSpec child (by simp) ctx state.safe
    have childIn := childProof.root_inBounds
    have blockIn := (childProof.oldArena.blocks _ state.operations.blockInBounds).1
    obtain ⟨attached, appendRun⟩ := wfAppend_total childIn blockIn childProof.detached
    have next := state.extend childProof appendRun
    obtain ⟨out, layouts, tailRun, tailState⟩ := allocate_children_spec rest
      (fun source hm before safe => childSpec source (by simp [hm]) before safe) next
    refine ⟨out, layout :: layouts, ?_, ?_⟩
    · simp [childrenAction, attach, require, InsertPoint.InBounds] at tailRun
      simp only [StateT.run] at childRun
      simp [childrenAction, attach, require, InsertPoint.InBounds, childIn, blockIn,
        childRun, appendRun, tailRun]
    · simpa [List.append_assoc] using tailState
termination_by sources.length

end Veir.SkeletonPrototype.RecursiveMaterializer
