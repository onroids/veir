import Experiment.Skeleton.Builder.AllocationSpec
import Experiment.Skeleton.Builder.ArenaRead
import Experiment.Skeleton.Builder.Insertion
import Experiment.Skeleton.Builder.Containers
import Experiment.Skeleton.Builder.Assembly

namespace Veir.SkeletonPrototype

open RecursiveMaterializer

variable {Code : Type} [HasOpInfo Code]
variable {before after : WfIRContext Code} {p : Placement} {s : Operation Code}

/-- Exact arena extension preserves even the complete ordered child chains;
destination well-formedness rules out additional unlinked children. -/
theorem Placement.Realizes.arenaExtends (hr : p.Realizes before s)
    (h : ArenaExtends before.raw after.raw) : p.Realizes after s := by
  refine ⟨hr.injective, ?_, ?_, ?_⟩
  · intro path op hp
    have ho := hr.operations path op hp
    exact ⟨(h.operations _ ho.inBounds).1,
      (h.operation_code ho.inBounds).trans ho.code,
      (h.operation_properties ho.inBounds _).trans ho.properties,
      (h.operation_attributes ho.inBounds).trans ho.attributes,
      (h.operation_results ho.inBounds).trans ho.results,
      (h.operation_operands ho.inBounds).trans ho.operands,
      (h.operation_successors ho.inBounds).trans ho.successors,
      (h.operation_regions ho.inBounds).trans ho.regions⟩
  · intro path region hp
    have hr := hr.regions path region hp
    exact ⟨(h.regions _ hr.inBounds).1,
      (h.region_parent hr.inBounds).trans hr.parent,
      h.blockChain after.wellFormed hr.blocks⟩
  · intro path block hp
    have hb := hr.blocks path block hp
    exact ⟨(h.blocks _ hb.inBounds).1,
      (h.block_parent hb.inBounds).trans hb.parent,
      (h.block_arguments hb.inBounds).trans hb.arguments,
      h.opChain after.wellFormed hb.operations⟩

/-- Inserting a detached root into an external block preserves a completed
subtree. Its root's parent and sibling links are intentionally unobserved. -/
theorem Placement.Realizes.append (hr : p.Realizes before s)
    {root : OperationPtr} {target : BlockPtr}
    {ho : root.InBounds before.raw} {hi : (InsertPoint.atEnd target).InBounds before.raw}
    (hc : WfRewriter.insertOp before root (.atEnd target) ho hi = some after)
    (detached : root.getParent! before.raw = none)
    (outside : ∀ path block, s.blockAt path = some block → p.block path ≠ target) :
    p.Realizes after s := by
  have hraw := wfInsert_raw hc
  refine ⟨hr.injective, ?_, ?_, ?_⟩
  · intro path op hp
    have hm := hr.operations path op hp
    have hreg : (p.operation path).getRegions! after.raw =
        (p.operation path).getRegions! before.raw := by apply Array.ext <;> grind
    constructor <;> (try simp_getset) <;> grind [OperationRealizes]
  · intro path region hp
    have hm := hr.regions path region hp
    refine ⟨by grind [RegionRealizes], ?_, ?_⟩
    · exact (RegionPtr.getParent!_wfRewriter_insertOp hc).trans hm.parent
    · apply RegionPtr.blockChain_unchanged hm.blocks <;> grind [RegionRealizes]
  · intro path block hp
    have hm := hr.blocks path block hp
    have hne := outside path block hp
    refine ⟨by grind [BlockRealizes], ?_, ?_, ?_⟩
    · grind [BlockRealizes]
    · grind [BlockRealizes]
    · apply BlockPtr.OpChain_unchanged hm.operations <;> grind [BlockRealizes]

/-- Attaching a complete detached block to a still-detached region preserves
all already-completed operation subtrees, including those inside that block. -/
theorem Placement.Realizes.appendBlock (hr : p.Realizes before s)
    {block : BlockPtr} {region : RegionPtr}
    {hb : block.InBounds before.raw} {hi : (BlockInsertPoint.atEnd region).InBounds before.raw}
    (blockDetached : block.getParent! before.raw = none)
    (regionDetached : region.getParent! before.raw = none)
    (run : WfRewriter.insertBlock before block (.atEnd region) hb hi = some after) :
    p.Realizes after s := by
  have raw := wfInsertBlock_raw run
  refine ⟨hr.injective, ?_, ?_, ?_⟩
  · intro path op hp
    have hm := hr.operations path op hp
    have hreg : (p.operation path).getRegions! after.raw =
        (p.operation path).getRegions! before.raw := by apply Array.ext <;> grind
    constructor <;> (try simp_getset) <;> grind [OperationRealizes, OperationPtr.getProperties!]
  · intro path childRegion hp
    have hm := hr.regions path childRegion hp
    have different := hr.region_ne_detached regionDetached hp
    refine ⟨by grind [RegionRealizes], ?_, ?_⟩
    · grind [RegionRealizes]
    · exact wfAppendBlock_otherChain hm.blocks (Ne.symm different) run
  · intro path childBlock hp
    have hm := hr.blocks path childBlock hp
    have different := hr.block_ne_detached blockDetached hp
    refine ⟨by grind [BlockRealizes], ?_, ?_, ?_⟩
    · grind [BlockRealizes]
    · grind [BlockRealizes]
    · apply BlockPtr.OpChain_unchanged hm.operations <;> grind [BlockRealizes]

/-- Creating an owner with external regions preserves an existing subtree;
the owned regions may surround that subtree, but may not be its own regions. -/
theorem Placement.Realizes.createDetached (hr : p.Realizes before s)
    {code : Code} {props : propertiesOf code} {types : Array TypeAttr}
    {regions : Array RegionPtr} {root : OperationPtr}
    {hreg : ∀ r ∈ regions, r.InBounds before.raw}
    (hc : WfRewriter.createOp before code types #[] #[] regions props none
      (by simp) (by simp) hreg (by simp) = some (after, root))
    (outside : ∀ path region, s.regionAt path = some region → p.region path ∉ regions) :
    p.Realizes after s := by
  have hraw := wfCreateDetachedOp_raw hc
  refine ⟨hr.injective, ?_, ?_, ?_⟩
  · intro path op hp
    have hm := hr.operations path op hp
    have hne : p.operation path ≠ root := by
      intro he
      exact WfRewriter.createOp_new_not_inBounds root hc (he ▸ hm.inBounds)
    have hregions : (p.operation path).getRegions! after.raw =
        (p.operation path).getRegions! before.raw := by apply Array.ext <;> grind
    constructor <;> (try simp_getset) <;> grind [OperationRealizes]
  · intro path region hp
    have hm := hr.regions path region hp
    have hout := outside path region hp
    refine ⟨by grind [RegionRealizes], ?_, ?_⟩
    · grind [RegionRealizes]
    · apply RegionPtr.blockChain_unchanged hm.blocks <;> grind [RegionRealizes]
  · intro path block hp
    have hm := hr.blocks path block hp
    refine ⟨by grind [BlockRealizes], ?_, ?_, ?_⟩
    · grind [BlockRealizes]
    · have ha : (p.block path).getArgumentTypes! after.raw =
          (p.block path).getArgumentTypes! before.raw := by
        apply Array.ext
        · grind
        · intro i hi hj
          have hv := ValuePtr.getType!_WfRewriter_createOp hc
            (value := .blockArgument ((p.block path).getArgument i))
          grind
      exact ha.trans hm.arguments
    · apply BlockPtr.OpChain_unchanged hm.operations <;> grind [BlockRealizes]

theorem Placement.Realizes.setAttributesOutside (hr : p.Realizes before s)
    {root : OperationPtr} (ho : root.InBounds before.raw) (attrs : DictionaryAttr)
    (outside : ∀ path op, s.at path = some op → p.operation path ≠ root) :
    p.Realizes (WfRewriter.setAttributes before root attrs ho) s := by
  refine ⟨hr.injective, ?_, ?_, ?_⟩
  · intro path op hp
    have hm := hr.operations path op hp
    have hne := outside path op hp
    constructor <;> simp only [WfRewriter.setAttributes] <;>
      (try simp_getset) <;> grind [OperationRealizes]
  · intro path region hp
    have hm := hr.regions path region hp
    refine ⟨by grind [RegionRealizes, WfRewriter.setAttributes], ?_, ?_⟩
    · simpa [WfRewriter.setAttributes] using hm.parent
    · apply RegionPtr.blockChain_unchanged hm.blocks <;> grind [RegionRealizes, WfRewriter.setAttributes]
  · intro path block hp
    have hm := hr.blocks path block hp
    refine ⟨by grind [BlockRealizes, WfRewriter.setAttributes], ?_, ?_, ?_⟩
    · simpa [WfRewriter.setAttributes] using hm.parent
    · have ha : (p.block path).getArgumentTypes! (WfRewriter.setAttributes before root attrs ho).raw =
          (p.block path).getArgumentTypes! before.raw := by
        apply Array.ext <;> grind [WfRewriter.setAttributes]
      exact ha.trans hm.arguments
    · apply BlockPtr.OpChain_unchanged hm.operations <;> grind [BlockRealizes, WfRewriter.setAttributes]

end Veir.SkeletonPrototype
