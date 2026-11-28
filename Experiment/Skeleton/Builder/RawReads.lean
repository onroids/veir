module
public import Veir.IR.Basic
import all Veir.IR.Basic
public section
namespace Veir.SkeletonPrototype.Builder
variable {Code : Type} [IsOpCode Code] (ctx : IRContext Code)
theorem numResults_raw (p : OperationPtr) : p.getNumResults! ctx = ctx.operations[p]!.results.size := by
  simp [OperationPtr.getNumResults!, OperationPtr.get!]
theorem numArguments_raw (p : BlockPtr) : p.getNumArguments! ctx = ctx.blocks[p]!.arguments.size := by
  simp [BlockPtr.getNumArguments!, BlockPtr.get!]
theorem operands_raw (p : OperationPtr) :
    p.getOperands! ctx = ctx.operations[p]!.operands.map (·.value) := by
  simp [OperationPtr.getOperands!, OperationPtr.get!]
theorem successors_raw (p : OperationPtr) :
    p.getSuccessors! ctx = ctx.operations[p]!.blockOperands.map (·.value) := by
  simp [OperationPtr.getSuccessors!, OperationPtr.get!]
theorem operation_links_raw (p : OperationPtr) :
    (p.getParent! ctx, p.getPrevOp! ctx, p.getNextOp! ctx) =
      (ctx.operations[p]!.parent, ctx.operations[p]!.prev, ctx.operations[p]!.next) := by
  simp [OperationPtr.getParent!, OperationPtr.getPrevOp!, OperationPtr.getNextOp!, OperationPtr.get!]
theorem block_links_raw (p : BlockPtr) :
    (p.getParent! ctx, p.getPrevBlock! ctx, p.getNextBlock! ctx, p.getFirstOp! ctx, p.getLastOp! ctx) =
      (ctx.blocks[p]!.parent, ctx.blocks[p]!.prev, ctx.blocks[p]!.next,
        ctx.blocks[p]!.firstOp, ctx.blocks[p]!.lastOp) := by
  simp [BlockPtr.getParent!, BlockPtr.getPrevBlock!, BlockPtr.getNextBlock!, BlockPtr.getFirstOp!,
    BlockPtr.getLastOp!, BlockPtr.get!]
theorem region_links_raw (p : RegionPtr) :
    (p.getParent! ctx, p.getFirstBlock! ctx, p.getLastBlock! ctx) =
      (ctx.regions[p]!.parent, ctx.regions[p]!.firstBlock, ctx.regions[p]!.lastBlock) := by
  simp [RegionPtr.getParent!, RegionPtr.getFirstBlock!, RegionPtr.getLastBlock!, RegionPtr.get!]
end Veir.SkeletonPrototype.Builder
