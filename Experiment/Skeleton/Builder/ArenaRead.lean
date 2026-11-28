module

public import Experiment.Skeleton.Builder.ArenaProof
import all Veir.IR.Basic
import Veir.IR.WellFormed

public section

namespace Veir.SkeletonPrototype.RecursiveMaterializer

variable {Code : Type} [HasOpInfo Code] {before after : IRContext Code}

theorem ArenaExtends.operation_get! (h : ArenaExtends before after)
    {ptr : OperationPtr} (hp : ptr.InBounds before) : after.operations[ptr]! = before.operations[ptr]! := by
  have he := (h.operations ptr hp).2
  simpa [OperationPtr.get!, Std.HashMap.getElem!_eq_getD_default,
    Std.HashMap.getD_eq_getD_getElem?] using congrArg (fun o => o.getD default) he

theorem ArenaExtends.region_get! (h : ArenaExtends before after)
    {ptr : RegionPtr} (hp : ptr.InBounds before) : after.regions[ptr]! = before.regions[ptr]! := by
  have he := (h.regions ptr hp).2
  simpa [RegionPtr.get!, Std.HashMap.getElem!_eq_getD_default,
    Std.HashMap.getD_eq_getD_getElem?] using congrArg (fun o => o.getD default) he

theorem ArenaExtends.block_get! (h : ArenaExtends before after)
    {ptr : BlockPtr} (hp : ptr.InBounds before) : after.blocks[ptr]! = before.blocks[ptr]! := by
  have he := (h.blocks ptr hp).2
  simpa [BlockPtr.get!, Std.HashMap.getElem!_eq_getD_default,
    Std.HashMap.getD_eq_getD_getElem?] using congrArg (fun o => o.getD default) he

/-- First/next observations determine the whole finite chain. Well-formedness
of the destination supplies completeness, including newly allocated pointers. -/
theorem ArenaExtends.opChain (h : ArenaExtends before after) (wf : after.WellFormed)
    {block : BlockPtr} {ops : Array OperationPtr} (hc : block.OpChain before ops) :
    block.OpChain after ops := by
  obtain ⟨ops', hc'⟩ := wf.opChain block (h.blocks block hc.blockInBounds).1
  suffices he : ops = ops' by simpa [he] using hc'
  have hf : block.getFirstOp! after = block.getFirstOp! before := by
    simp only [BlockPtr.getFirstOp!, BlockPtr.get!, h.block_get! hc.blockInBounds]
  have hn : ∀ op ∈ ops, op.getNextOp! after = op.getNextOp! before := by
    intro op hm
    simp only [OperationPtr.getNextOp!, OperationPtr.get!, h.operation_get! (hc.arrayInBounds hm)]
  apply Array.ext_getElem?
  intro i
  induction i <;> grind [BlockPtr.OpChain]

theorem ArenaExtends.blockChain (h : ArenaExtends before after) (wf : after.WellFormed)
    {region : RegionPtr} {blocks : Array BlockPtr} (hc : region.BlockChain before blocks) :
    region.BlockChain after blocks := by
  obtain ⟨blocks', hc'⟩ := wf.blockChain region (h.regions region hc.inBounds).1
  suffices he : blocks = blocks' by simpa [he] using hc'
  have hf : region.getFirstBlock! after = region.getFirstBlock! before := by
    simp only [RegionPtr.getFirstBlock!, RegionPtr.get!, h.region_get! hc.inBounds]
  have hn : ∀ block ∈ blocks, block.getNextBlock! after = block.getNextBlock! before := by
    intro block hm
    simp only [BlockPtr.getNextBlock!, BlockPtr.get!, h.block_get! (hc.arrayInBounds hm)]
  apply Array.ext_getElem?
  intro i
  induction i <;> grind [RegionPtr.BlockChain]

theorem ArenaExtends.operation_code (h : ArenaExtends before after)
    {ptr : OperationPtr} (hp : ptr.InBounds before) :
    ptr.getOpType! after = ptr.getOpType! before := by
  simp only [OperationPtr.getOpType!, OperationPtr.get!, h.operation_get! hp]

theorem ArenaExtends.operation_properties (h : ArenaExtends before after)
    {ptr : OperationPtr} (hp : ptr.InBounds before) (code : Code) :
    ptr.getProperties! after code = ptr.getProperties! before code := by
  apply OperationPtr.getProperties!_eq_of_OperationPtr_get!_eq
  exact h.operation_get! hp

theorem ArenaExtends.operation_attributes (h : ArenaExtends before after)
    {ptr : OperationPtr} (hp : ptr.InBounds before) :
    ptr.getAttributes! after = ptr.getAttributes! before := by
  simp only [OperationPtr.getAttributes!, OperationPtr.get!, h.operation_get! hp]

theorem ArenaExtends.operation_results (h : ArenaExtends before after)
    {ptr : OperationPtr} (hp : ptr.InBounds before) :
    ptr.getResultTypes! after = ptr.getResultTypes! before := by
  simp only [OperationPtr.getResultTypes!, OperationPtr.get!, h.operation_get! hp]

theorem ArenaExtends.operation_operands (h : ArenaExtends before after)
    {ptr : OperationPtr} (hp : ptr.InBounds before) :
    ptr.getOperands! after = ptr.getOperands! before := by
  simp only [OperationPtr.getOperands!, OperationPtr.get!, h.operation_get! hp]

theorem ArenaExtends.operation_successors (h : ArenaExtends before after)
    {ptr : OperationPtr} (hp : ptr.InBounds before) :
    ptr.getSuccessors! after = ptr.getSuccessors! before := by
  simp only [OperationPtr.getSuccessors!, OperationPtr.get!, h.operation_get! hp]

theorem ArenaExtends.operation_regions (h : ArenaExtends before after)
    {ptr : OperationPtr} (hp : ptr.InBounds before) :
    ptr.getRegions! after = ptr.getRegions! before := by
  simp only [OperationPtr.getRegions!, OperationPtr.get!, h.operation_get! hp]

theorem ArenaExtends.region_parent (h : ArenaExtends before after)
    {ptr : RegionPtr} (hp : ptr.InBounds before) :
    ptr.getParent! after = ptr.getParent! before := by
  simp only [RegionPtr.getParent!, RegionPtr.get!, h.region_get! hp]

theorem ArenaExtends.block_parent (h : ArenaExtends before after)
    {ptr : BlockPtr} (hp : ptr.InBounds before) :
    ptr.getParent! after = ptr.getParent! before := by
  simp only [BlockPtr.getParent!, BlockPtr.get!, h.block_get! hp]

theorem ArenaExtends.block_arguments (h : ArenaExtends before after)
    {ptr : BlockPtr} (hp : ptr.InBounds before) :
    ptr.getArgumentTypes! after = ptr.getArgumentTypes! before := by
  simp only [BlockPtr.getArgumentTypes!, BlockPtr.get!, h.block_get! hp]

end Veir.SkeletonPrototype.RecursiveMaterializer
