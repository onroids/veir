import Experiment.Skeleton.Builder.Regions

namespace Veir.SkeletonPrototype.RecursiveMaterializer

variable {Code : Type} [HasOpInfo Code]

theorem BlocksPlaced.before {entry before : IRContext Code} {ctx : WfIRContext Code}
    {sources layouts} (h : BlocksPlaced before ctx sources layouts)
    (frame : ArenaExtends entry before) : BlocksPlaced entry ctx sources layouts := by
  induction h with
  | nil => exact .nil
  | cons body _ ih => exact .cons (body.before frame) ih

/-- Completed region contents; its surrounding owner is recorded separately. -/
structure RegionPlaced (entry : IRContext Code) (ctx : WfIRContext Code)
    (source : Region (Operation Code)) (layout : RegionLayout OperationLayout) : Prop where
  freshRegion : ¬layout.pointer.InBounds entry
  placed : BlocksPlaced entry ctx source.blocks layout.blocks
  blocks : layout.pointer.BlockChain ctx.raw (layout.blocks.map BlockLayout.pointer).toArray

theorem RegionPlaced.arenaExtends {entry : IRContext Code} {before after : WfIRContext Code}
    {source layout} (h : RegionPlaced entry before source layout)
    (frame : ArenaExtends before.raw after.raw) : RegionPlaced entry after source layout :=
  ⟨h.freshRegion, h.placed.arenaExtends frame, frame.blockChain after.wellFormed h.blocks⟩

inductive RegionsPlaced (entry : IRContext Code) (ctx : WfIRContext Code) :
    List (Region (Operation Code)) → List (RegionLayout OperationLayout) → Prop
  | nil : RegionsPlaced entry ctx [] []
  | cons {source layout sources layouts} :
      RegionPlaced entry ctx source layout → RegionsPlaced entry ctx sources layouts →
      RegionsPlaced entry ctx (source :: sources) (layout :: layouts)

theorem RegionsPlaced.arenaExtends {entry : IRContext Code} {before after : WfIRContext Code}
    {sources layouts} (h : RegionsPlaced entry before sources layouts)
    (frame : ArenaExtends before.raw after.raw) : RegionsPlaced entry after sources layouts := by
  induction h with
  | nil => exact .nil
  | cons body _ ih => exact .cons (body.arenaExtends frame) ih

theorem RegionsPlaced.append {entry : IRContext Code} {ctx : WfIRContext Code}
    {as al bs bl} (a : RegionsPlaced entry ctx as al) (b : RegionsPlaced entry ctx bs bl) :
    RegionsPlaced entry ctx (as ++ bs) (al ++ bl) := by
  induction a with
  | nil => exact b
  | cons body _ ih => exact .cons body ih

theorem RegionsPlaced.root_inBounds {entry : IRContext Code} {ctx : WfIRContext Code}
    {sources layouts} (h : RegionsPlaced entry ctx sources layouts)
    (hp : ptr ∈ layouts.map RegionLayout.pointer) : ptr.InBounds ctx.raw := by
  induction h with
  | nil => simp at hp
  | cons body _ ih =>
    simp only [List.map_cons, List.mem_cons] at hp
    rcases hp with rfl | hm
    · exact body.blocks.inBounds
    · exact ih hm

theorem RegionsPlaced.root_fresh {entry : IRContext Code} {ctx : WfIRContext Code}
    {sources layouts} (h : RegionsPlaced entry ctx sources layouts)
    (hp : ptr ∈ layouts.map RegionLayout.pointer) : ¬ptr.InBounds entry := by
  induction h with
  | nil => simp at hp
  | cons body _ ih =>
    simp only [List.map_cons, List.mem_cons] at hp
    rcases hp with rfl | hm
    · exact body.freshRegion
    · exact ih hm

structure RegionListState (entry : IRContext Code) (ctx : WfIRContext Code)
    (sources : List (Region (Operation Code))) (layouts : List (RegionLayout OperationLayout)) : Prop where
  safe : Veir.AllocationSafe ctx.raw
  oldArena : ArenaExtends entry ctx.raw
  placed : RegionsPlaced entry ctx sources layouts
  detached : ∀ ptr ∈ layouts.map RegionLayout.pointer, ptr.getParent! ctx.raw = none
  distinct : (layouts.map RegionLayout.pointer).Nodup

theorem RegionListState.extend {entry : IRContext Code} {before after : WfIRContext Code}
    {sources : List (Region (Operation Code))} {layouts : List (RegionLayout OperationLayout)}
    (state : RegionListState entry before sources layouts)
    {source : Region (Operation Code)} {layout : RegionLayout OperationLayout}
    (regionProof : BlockListState before.raw after layout.pointer source.blocks layout.blocks) :
    RegionListState entry after (sources ++ [source]) (layouts ++ [layout]) := by
  have body : RegionPlaced entry after source layout :=
    ⟨fun hp => regionProof.freshRegion (state.oldArena.regions _ hp).1,
      regionProof.placed.before state.oldArena, regionProof.blocks⟩
  refine {
    safe := regionProof.safe
    oldArena := state.oldArena.trans regionProof.oldArena
    placed := (state.placed.arenaExtends regionProof.oldArena).append (.cons body .nil)
    detached := ?_
    distinct := ?_ }
  · intro ptr hp
    simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact (regionProof.oldArena.region_parent (state.placed.root_inBounds hp)).trans (state.detached ptr hp)
    · exact regionProof.detached
  · simp only [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨state.distinct, by simp, ?_⟩
    intro ptr hp new hn
    simp only [List.mem_singleton] at hn
    subst new
    exact fun he => regionProof.freshRegion (he ▸ state.placed.root_inBounds hp)

def regionsAction (sources : List (Region (Operation Code))) : BuildM Code (List (RegionLayout OperationLayout)) :=
  sources.mapM regionAction

attribute [local simp] StateT.run StateT.bind StateT.get StateT.set StateT.pure StateT.lift
  bind pure get getThe MonadState.get MonadStateOf.get set MonadStateOf.set
  Except.pure Except.bind throw throwThe MonadExceptOf.throw

theorem allocate_regions_spec (sources : List (Region (Operation Code)))
    (childSpec : ∀ region ∈ sources, ∀ block ∈ region.blocks, ∀ child ∈ block.operations,
      ∀ before : WfIRContext Code, Veir.AllocationSafe before.raw →
      ∃ out layout, (allocate child).run before = .ok (layout, out) ∧
        ShapeAllocated before.raw out child layout)
    {entry : IRContext Code} {ctx : WfIRContext Code}
    {prefixSources : List (Region (Operation Code))} {prefixLayouts : List (RegionLayout OperationLayout)}
    (state : RegionListState entry ctx prefixSources prefixLayouts) :
    ∃ out layouts, (regionsAction sources).run ctx = .ok (layouts, out) ∧
      RegionListState entry out (prefixSources ++ sources) (prefixLayouts ++ layouts) := by
  cases sources with
  | nil => exact ⟨ctx, [], by simp [regionsAction], by simpa using state⟩
  | cons source rest =>
    obtain ⟨allocated, layout, regionRun, regionProof⟩ := allocate_region_spec source
      (childSpec source (by simp)) ctx state.safe
    have next := state.extend regionProof
    obtain ⟨out, layouts, tailRun, tailState⟩ := allocate_regions_spec rest
      (fun region hm block hb child hc before safe => childSpec region (by simp [hm]) block hb child hc before safe) next
    refine ⟨out, layout :: layouts, ?_, ?_⟩
    · simp [regionsAction] at tailRun
      simp only [StateT.run] at regionRun
      simp [regionsAction, regionRun, tailRun]
    · simpa [List.append_assoc] using tailState
termination_by sources.length

end Veir.SkeletonPrototype.RecursiveMaterializer
