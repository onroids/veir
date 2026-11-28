import Veir.Parser.NameResolutionSketch
import Veir.IR.WellFormed

namespace Veir.LLVMReadback
open LLVMParserProp NameResolutionSketch

abbrev LoweringError := String

/-- Follow a linked list with a bound from the owning context. -/
def collectLoweredChain (next : α → Option α) (fuel : Nat) (first : Option α) :
    Except LoweringError (List α) :=
  loop fuel first []
where
  loop : Nat → Option α → List α → Except LoweringError (List α)
    | _, none, acc => .ok acc.reverse
    | 0, some _, _ => .error "invalid lowered IR chain"
    | fuel + 1, some ptr, acc => loop fuel (next ptr) (ptr :: acc)

def reverseRegion (ctx : IRContext OpCode) (op : OperationPtr) : Except LoweringError (List BlockPtr) :=
  match (op.getRegions! ctx).toList with
  | [region] => collectLoweredChain (·.getNextBlock! ctx) ctx.blocks.size (region.getFirstBlock! ctx)
  | _ => .error "expected a single region"

def reverseBlockOps (ctx : IRContext OpCode) (block : BlockPtr) : Except LoweringError (List OperationPtr) :=
  collectLoweredChain (·.getNextOp! ctx) ctx.operations.size (block.getFirstOp! ctx)

def reverseIntType : Attribute → Except LoweringError LLType
  | .integerType ⟨width, .signless⟩ => .ok (.int width)
  | _ => .error "expected a signless integer type"

def reverseBinOp : OpCode → Option BinOp
  | .llvm .and => some .and
  | .llvm .or => some .or
  | .llvm .xor => some .xor
  | _ => none

/-- Assign IDs before decoding any operands, including references around loops. -/
def reverseValueIds (ctx : IRContext OpCode) (entry : BlockPtr)
    (blocks : List (BlockPtr × List OperationPtr)) : Std.HashMap ValuePtr ValueId :=
  let params := (entry.getArguments! ctx).toList.zipIdx
  let defs := blocks.flatMap fun (block, ops) =>
    (if block = entry then [] else (block.getArguments! ctx).toList) ++
      (ops.filterMap fun op => (reverseBinOp (op.getOpType! ctx)).map fun _ => .opResult (op.getResult 0))
  Std.HashMap.ofList (params.map (fun (ptr, i) => (ptr, .param i)) ++
    defs.zipIdx.map (fun (ptr, i) => (ptr, .inst i)))

def reverseOperand (ctx : IRContext OpCode) (ids : Std.HashMap ValuePtr ValueId)
    (ptr : ValuePtr) : Except LoweringError ResolvedValue := do
  if let some id := ids[ptr]? then return .ref id
  let .opResult result := ptr | throw "unknown lowered operand"
  unless result.index == 0 && result.op.getOpType! ctx == .llvm .mlir__constant do
    throw "unknown lowered result"
  let .integer attr := (result.op.getProperties! ctx Llvm.mlir__constant).value
    | throw "expected an integer constant"
  return .intConst attr.value

def reverseBinary (ctx : IRContext OpCode) (val : ValuePtr → Except LoweringError ResolvedValue)
    (op : OperationPtr) (bin : BinOp) : Except LoweringError ResolvedInst := do
  let [ty] := (op.getResultTypes! ctx).toList | throw "expected one binary result"
  let [lhs, rhs] := (op.getOperands! ctx).toList | throw "expected two binary operands"
  if bin == .or && (op.getProperties! ctx Llvm.or).disjoint then
    throw "unsupported disjoint flag"
  return .bin (.bin bin (← reverseIntType ty.val) (← val lhs) (← val rhs))

/-- A decoded edge carries the destination and one incoming value per destination phi. -/
abbrev ReverseEdge := BlockId × Array ResolvedValue

def reverseEdge (ctx : IRContext OpCode) (blockIds : Std.HashMap BlockPtr BlockId)
    (val : ValuePtr → Except LoweringError ResolvedValue) (dst : BlockPtr) (args : List ValuePtr) :
    Except LoweringError ReverseEdge := do
  let some id := blockIds[dst]? | throw "branch to a block outside the function"
  if id == 0 then throw "branch to the entry block"
  unless args.length == (dst.getArguments! ctx).size do throw "wrong number of phi inputs"
  return (id, (← args.mapM val).toArray)

def reverseTerminator (ctx : IRContext OpCode) (blockIds : Std.HashMap BlockPtr BlockId)
    (val : ValuePtr → Except LoweringError ResolvedValue) (op : OperationPtr) :
    Except LoweringError (ResolvedTerminator × List ReverseEdge) := do
  let operands := (op.getOperands! ctx).toList
  let successors := (op.getSuccessors! ctx).toList
  match op.getOpType! ctx, operands, successors with
  | .llvm .return, [v], [] => return (.ret (← val v), [])
  | .llvm .br, args, [dst] =>
    let e ← reverseEdge ctx blockIds val dst args
    return (.br e.1, [e])
  | .llvm .cond_br, cond :: args, [yes, no] =>
    let yesCount := (yes.getArguments! ctx).size
    let sizes := (op.getProperties! ctx Llvm.cond_br).operandSegmentSizes.values
    unless sizes == #[1, Int.ofNat yesCount, Int.ofNat ((no.getArguments! ctx).size)] do
      throw "invalid conditional branch operand segments"
    let yesEdge ← reverseEdge ctx blockIds val yes (args.take yesCount)
    let noEdge ← reverseEdge ctx blockIds val no (args.drop yesCount)
    return (.condBr (← val cond) yesEdge.1 noEdge.1, [yesEdge, noEdge])
  | _, _, _ => throw "unsupported or malformed terminator"

/-- Decode one non-terminator op: binary ops are instructions, constants live in their operands. -/
def reverseInst (ctx : IRContext OpCode) (val : ValuePtr → Except LoweringError ResolvedValue)
    (op : OperationPtr) : Except LoweringError (Option ResolvedInst) :=
  match reverseBinOp (op.getOpType! ctx) with
  | some bin => some <$> reverseBinary ctx val op bin
  | none => if op.getOpType! ctx == .llvm .mlir__constant then pure none
            else throw "unsupported instruction in lowered block"

def reverseBlock (ctx : IRContext OpCode) (blockIds : Std.HashMap BlockPtr BlockId)
    (val : ValuePtr → Except LoweringError ResolvedValue) (ops : List OperationPtr) :
    Except LoweringError (List ResolvedInst × ResolvedTerminator × List ReverseEdge) := do
  let term :: reversedInsts := ops.reverse | throw "block has no terminator"
  let insts ← reversedInsts.reverse.filterMapM (reverseInst ctx val)
  let (terminator, edges) ← reverseTerminator ctx blockIds val term
  return (insts, terminator, edges)

/-- The edges into `dst`, in source block order. -/
def incomingEdges (edges : List (List ReverseEdge)) (dst : BlockId) : List (BlockId × Array ResolvedValue) :=
  edges.zipIdx.flatMap fun (es, src) => (es.filter (·.1 == dst)).map fun (_, values) => (src, values)

/-- The input a decoded edge passes to the destination's `i`th phi. -/
def reversePhiInput (i : Nat) (edge : BlockId × Array ResolvedValue) :
    Except LoweringError (BlockId × ResolvedValue) := do
  let some v := edge.2[i]? | throw "missing phi input"
  return (edge.1, v)

/-- One phi per block argument, taking its input from each incoming edge. -/
def reversePhis (ctx : IRContext OpCode) (block : BlockPtr) (preds : List (BlockId × Array ResolvedValue)) :
    Except LoweringError (List ResolvedInst) :=
  (block.getArgumentTypes! ctx).toList.zipIdx.mapM fun (ty, i) => do
    let inputs ← preds.mapM (reversePhiInput i)
    return ResolvedInst.phi (← reverseIntType ty.val) inputs

def reverseFunction (ctx : IRContext OpCode) (op : OperationPtr) : Except LoweringError ResolvedFunction := do
  unless op.getOpType! ctx == .llvm .func do throw "expected an LLVM function"
  let props := op.getProperties! ctx Llvm.func
  let some name := String.fromUTF8? props.sym_name.value | throw "invalid LLVM function name"
  let [result] := props.function_type.outputs.toList | throw "expected one function result"
  let retType ← reverseIntType result
  let paramTypes ← props.function_type.inputs.toList.mapM reverseIntType
  let params := paramTypes.zipIdx.map fun (ty, i) => Param.mk ty (ValueId.sourceName (.param i))
  let blocks ← reverseRegion ctx op
  let entry :: _ := blocks | throw "function has no entry block"
  unless (entry.getArgumentTypes! ctx).toList.map Subtype.val == props.function_type.inputs.toList do
    throw "entry block arguments do not match the function type"
  let blockIds := Std.HashMap.ofList blocks.zipIdx
  let body ← blocks.mapM fun block => do return (block, ← reverseBlockOps ctx block)
  let val := reverseOperand ctx (reverseValueIds ctx entry body)
  let decoded ← body.mapM fun (_, ops) => reverseBlock ctx blockIds val ops
  let edges := decoded.map (·.2.2)
  let resultBlocks ← (blocks.zip decoded).zipIdx.mapM fun ((block, insts, terminator, _), dst) => do
    let phis ← if dst == 0 then pure [] else reversePhis ctx block (incomingEdges edges dst)
    return ResolvedBlock.mk (phis ++ insts) terminator
  return ⟨⟨retType, name, params⟩, resultBlocks.toArray⟩

/-- Recover the integer LLVM fragment, listing phi inputs in predecessor block and edge order. -/
def reverseModule (ctx : WfIRContext OpCode) (root : OperationPtr) : Except LoweringError ResolvedModule := do
  let raw := ctx.raw
  unless raw.operations.contains root do throw "invalid module root"
  unless root.getOpType! raw == .builtin .module do throw "expected a builtin module"
  let [body] ← reverseRegion raw root | throw "expected a single module body block"
  let funcs ← reverseBlockOps raw body
  return ⟨← funcs.mapM (reverseFunction raw)⟩

end Veir.LLVMReadback
