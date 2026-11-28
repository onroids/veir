import Experiment.Skeleton.Builder.Skeleton
import Experiment.Skeleton.Builder.ArenaProof

namespace Veir.SkeletonPrototype.RecursiveMaterializer

variable {Code : Type} [HasOpInfo Code]

/-- Exact path domains, including empty regions and empty blocks. -/
structure LayoutDomain (skeleton : Operation Code) (layout : OperationLayout) : Prop where
  operations : ∀ path, (skeleton.at path).isSome = (layout.at path).isSome
  regions : ∀ path, (skeleton.regionAt path).isSome = (layout.regionAt path).isSome
  blocks : ∀ path, (skeleton.blockAt path).isSome = (layout.blockAt path).isSome

structure FreshLayout (before : IRContext Code) (layout : OperationLayout) : Prop where
  operations : ∀ path node, layout.at path = some node → ¬node.pointer.InBounds before
  regions : ∀ path node, layout.regionAt path = some node → ¬node.pointer.InBounds before
  blocks : ∀ path node, layout.blockAt path = some node → ¬node.pointer.InBounds before

theorem FreshLayout.before {before after : IRContext Code} {layout : OperationLayout}
    (fresh : FreshLayout after layout) (h : ArenaExtends before after) : FreshLayout before layout := by
  constructor
  · intro path node hp hb; exact fresh.operations path node hp (h.operations _ hb).1
  · intro path node hp hb; exact fresh.regions path node hp (h.regions _ hb).1
  · intro path node hp hb; exact fresh.blocks path node hp (h.blocks _ hb).1

/-- Only proofs use this total map. Every executable reference lookup remains Option-valued.
Values at invalid paths are irrelevant, and require LayoutDomain to be ruled out at uses. -/
noncomputable def proofPlacement (layout : OperationLayout) : Placement where
  operation path := ((layout.at path).map OperationLayout.pointer).getD default
  region path := ((layout.regionAt path).map RegionLayout.pointer).getD default
  block path := ((layout.blockAt path).map BlockLayout.pointer).getD default

theorem proofPlacement_operation (h : layout.at path = some node) :
    (proofPlacement layout).operation path = node.pointer := by simp [proofPlacement, h]

theorem proofPlacement_region (h : layout.regionAt path = some node) :
    (proofPlacement layout).region path = node.pointer := by simp [proofPlacement, h]

theorem proofPlacement_block (h : layout.blockAt path = some node) :
    (proofPlacement layout).block path = node.pointer := by simp [proofPlacement, h]

/-- The allocation pass's compositional postcondition. No full-run success,
frame, freshness, or injectivity is assumed by this record's future producer. -/
structure ShapeAllocated (before : IRContext Code) (after : WfIRContext Code)
    (skeleton : Operation Code) (layout : OperationLayout) : Prop where
  safe : Veir.AllocationSafe after.raw
  oldArena : ArenaExtends before after.raw
  fresh : FreshLayout before layout
  domain : LayoutDomain skeleton layout
  shape : (proofPlacement layout).Realizes after (eraseReferences skeleton)
  detached : layout.pointer.getParent! after.raw = none

end Veir.SkeletonPrototype.RecursiveMaterializer
