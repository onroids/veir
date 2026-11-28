module
public import Veir.IR.Basic
import all Veir.IR.Basic
public section
namespace Veir.SkeletonPrototype.Builder
variable {Code : Type} [IsOpCode Code] (ctx : IRContext Code)
theorem numOperands_raw (p : OperationPtr) : p.getNumOperands! ctx = ctx.operations[p]!.operands.size := by
  simp [OperationPtr.getNumOperands!, OperationPtr.get!]
theorem operand_fields_raw (u : OpOperandPtr) :
    (u.getValue! ctx, u.getNextUse! ctx, u.getBack! ctx) =
    (ctx.operations[u.op]!.operands[u.index]!.value,
      ctx.operations[u.op]!.operands[u.index]!.nextUse, ctx.operations[u.op]!.operands[u.index]!.back) := by
  simp [OpOperandPtr.getValue!, OpOperandPtr.getNextUse!, OpOperandPtr.getBack!,
    OpOperandPtr.get!, OperationPtr.get!]
theorem result_firstUse_raw (u : OpResultPtr) :
    u.getFirstUse! ctx = ctx.operations[u.op]!.results[u.index]!.firstUse := by
  simp [OpResultPtr.getFirstUse!, OpResultPtr.get!, OperationPtr.get!]
theorem argument_firstUse_raw (u : BlockArgumentPtr) :
    u.getFirstUse! ctx = ctx.blocks[u.block]!.arguments[u.index]!.firstUse := by
  simp [BlockArgumentPtr.getFirstUse!, BlockArgumentPtr.get!, BlockPtr.get!]
theorem numSuccessors_raw (p : OperationPtr) : p.getNumSuccessors! ctx = ctx.operations[p]!.blockOperands.size := by
  simp [OperationPtr.getNumSuccessors!, OperationPtr.get!]
theorem blockOperand_fields_raw (u : BlockOperandPtr) :
    (u.getValue! ctx, u.getNextUse! ctx, u.getBack! ctx) =
    (ctx.operations[u.op]!.blockOperands[u.index]!.value,
      ctx.operations[u.op]!.blockOperands[u.index]!.nextUse, ctx.operations[u.op]!.blockOperands[u.index]!.back) := by
  simp [BlockOperandPtr.getValue!, BlockOperandPtr.getNextUse!, BlockOperandPtr.getBack!,
    BlockOperandPtr.get!, OperationPtr.get!]
theorem block_firstUse_raw (b : BlockPtr) : b.getFirstUse! ctx = ctx.blocks[b]!.firstUse := by
  simp [BlockPtr.getFirstUse!, BlockPtr.get!]
end Veir.SkeletonPrototype.Builder
