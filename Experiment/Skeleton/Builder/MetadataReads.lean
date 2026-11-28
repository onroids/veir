module
public import Veir.IR.Basic
import all Veir.IR.Basic
import all Veir.IR.OpCode
public section
namespace Veir.SkeletonPrototype.Builder
variable {Code : Type} [IsOpCode Code] (ctx : IRContext Code)
theorem metadata_raw (p : OperationPtr) :
    (p.getOpType! ctx, p.getAttributes! ctx, p.getResultTypes! ctx, p.getRegions! ctx) =
    (ctx.operations[p]!.opType, ctx.operations[p]!.attrs,
      ctx.operations[p]!.results.map (·.type), ctx.operations[p]!.regions) := by
  simp [OperationPtr.getOpType!, OperationPtr.getAttributes!, OperationPtr.getResultTypes!,
    OperationPtr.getRegions!, OperationPtr.get!]
theorem properties_raw (p : OperationPtr) (code : Code) :
    p.getProperties! ctx code = if h : ctx.operations[p]!.opType = code then
      h ▸ ctx.operations[p]!.properties else default := by
  simp only [OperationPtr.getProperties!, OperationPtr.get!, ofDialect_hasDialectRefl]
  rfl
theorem result_metadata_raw (p : OpResultPtr) :
    (p.getOwner! ctx, p.getIndex! ctx) =
    (ctx.operations[p.op]!.results[p.index]!.owner, ctx.operations[p.op]!.results[p.index]!.index) := by
  simp [OpResultPtr.getOwner!, OpResultPtr.getIndex!, OpResultPtr.get!, OperationPtr.get!]
theorem argument_metadata_raw (p : BlockArgumentPtr) :
    (p.getOwner! ctx, p.getIndex! ctx) =
    (ctx.blocks[p.block]!.arguments[p.index]!.owner, ctx.blocks[p.block]!.arguments[p.index]!.index) := by
  simp [BlockArgumentPtr.getOwner!, BlockArgumentPtr.getIndex!, BlockArgumentPtr.get!, BlockPtr.get!]
theorem operand_owner_raw (p : OpOperandPtr) :
    p.getOwner! ctx = ctx.operations[p.op]!.operands[p.index]!.owner := by
  simp [OpOperandPtr.getOwner!, OpOperandPtr.get!, OperationPtr.get!]
theorem successor_owner_raw (p : BlockOperandPtr) :
    p.getOwner! ctx = ctx.operations[p.op]!.blockOperands[p.index]!.owner := by
  simp [BlockOperandPtr.getOwner!, BlockOperandPtr.get!, OperationPtr.get!]
theorem arguments_raw (p : BlockPtr) : p.getArgumentTypes! ctx = ctx.blocks[p]!.arguments.map (·.type) := by
  simp [BlockPtr.getArgumentTypes!, BlockPtr.get!]
end Veir.SkeletonPrototype.Builder
