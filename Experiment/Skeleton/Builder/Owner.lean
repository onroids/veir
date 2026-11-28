import Experiment.Skeleton.Builder.RegionLists

namespace Veir.SkeletonPrototype.RecursiveMaterializer

variable {Code : Type} [HasOpInfo Code]
variable {entry : IRContext Code} {before after : WfIRContext Code}
variable {label : Label Code} {regions : Array RegionPtr} {root : OperationPtr}
variable {hreg : ∀ r ∈ regions, r.InBounds before.raw}

/-- Reassociation of the executable traversal into the proved fragment actions. -/
theorem allocate_mk (label : Label Code) (regions : List (Region (Operation Code))) :
    allocate (.mk label regions) = (do
      let layouts ← regionsAction regions
      let ptr ← createOperation label (layouts.map RegionLayout.pointer).toArray
      return .mk ptr layouts) := by
  simp only [allocate, Operation.fold, foldRegions_eq_map, allocationAlgebra]
  unfold regionsAction regionAction blocksAction blockAction childrenAction
  simp [List.mapM_map, Function.comp_def, bind_assoc, allocate]

variable
  (run : WfRewriter.createOp before label.code label.results #[] #[] regions label.properties none
    (by simp) (by simp) hreg (by simp) = some (after, root))
  (detached : ∀ r ∈ regions, r.getParent! before.raw = none)
  (rootIn : root.InBounds after.raw)

local notation "finished" => WfRewriter.setAttributes after root label.attributes rootIn

include run detached

theorem ChildrenPlaced.finishOwner {sources layouts} (h : ChildrenPlaced entry before sources layouts) :
    ChildrenPlaced entry finished sources layouts := by
  induction h with
  | nil => exact .nil
  | cons fresh domain shape _ ih =>
    have middle := shape.createDetached run (by
      intro path region hp hm
      exact shape.region_ne_detached (detached _ hm) hp rfl)
    have finalShape := middle.setAttributesOutside rootIn label.attributes (by
      intro path op hp he
      exact WfRewriter.createOp_new_not_inBounds root run (he ▸ (shape.operations path op hp).inBounds))
    exact .cons fresh domain finalShape ih

theorem BlockPlaced.finishOwner {block args sources layouts}
    (h : BlockPlaced entry before block args sources layouts) :
    BlockPlaced entry finished block args sources layouts := by
  have raw := wfCreateDetachedOp_raw run
  have chain := h.operations
  refine ⟨h.freshBlock, h.placed.finishOwner run detached rootIn, ?_, ?_⟩
  · have same : block.getArgumentTypes! (finished).raw = block.getArgumentTypes! before.raw := by
      apply Array.ext
      · grind [WfRewriter.setAttributes]
      · intro i hi hj
        have hv := ValuePtr.getType!_WfRewriter_createOp run
          (value := .blockArgument (block.getArgument i))
        grind [WfRewriter.setAttributes]
    exact same.trans h.arguments
  · apply BlockPtr.OpChain_unchanged chain <;> grind [WfRewriter.setAttributes]

theorem BlocksPlaced.finishOwner {sources layouts} (h : BlocksPlaced entry before sources layouts) :
    BlocksPlaced entry finished sources layouts := by
  induction h with
  | nil => exact .nil
  | cons body _ ih => exact .cons (body.finishOwner run detached rootIn) ih

theorem RegionPlaced.finishOwner {source layout} (h : RegionPlaced entry before source layout) :
    RegionPlaced entry finished source layout := by
  have raw := wfCreateDetachedOp_raw run
  have chain := h.blocks
  refine ⟨h.freshRegion, h.placed.finishOwner run detached rootIn, ?_⟩
  apply RegionPtr.blockChain_unchanged chain <;> grind [WfRewriter.setAttributes]

theorem RegionsPlaced.finishOwner {sources layouts} (h : RegionsPlaced entry before sources layouts) :
    RegionsPlaced entry finished sources layouts := by
  induction h with
  | nil => exact .nil
  | cons body _ ih => exact .cons (body.finishOwner run detached rootIn) ih

end Veir.SkeletonPrototype.RecursiveMaterializer
