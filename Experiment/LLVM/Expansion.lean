import Experiment.Skeleton.Schema
import Veir.Parser.LLVMLowering

/-! Checked pure expansion of the existing integer LLVM fragment.
The output is the frozen generic skeleton, with all references expressed as paths.
There is one flat source-definition location table and no graph allocation.
Success on the explicit source domain is proved in Success.lean; definition types
and reference bounds are proved in Correspondence.lean and Closure.lean. These
preserve the existing lowering's permissive typing policy, not full LLVM legality.
Equivalence to LowersModule and generic builder correctness remain pending.

Reproduce after `lake build Veir.Parser.LoweringComplete`:
  mkdir -p .lake/build/lib/lean/Experiment/{Skeleton,LLVM}
  for module in Skeleton/Schema Skeleton/Paths LLVM/Expansion LLVM/ExpansionTests \
    LLVM/Domain LLVM/Success LLVM/Growth LLVM/Layout LLVM/Correspondence \
    LLVM/Checked LLVM/Bounds LLVM/Closure; do
    lake env lean -o ".lake/build/lib/lean/Experiment/$module.olean" "Experiment/$module.lean" || exit
  done
-/

namespace Veir.SkeletonPrototype.LLVMExpansion

open LLVMParserProp NameResolutionSketch
open LLVMLowering (lowerType defaultFuncExtra defaultModuleAttrs checkBlocks selectPhiInputs)

abbrev Op := SkeletonPrototype.Operation OpCode
abbrev EmitM := StateT (Array Op) (Except String)

def bodyBlock (function : OpPath) (index : Nat) : BlockPath := ⟨⟨function, 0⟩, index⟩

def leaf (code : Llvm) (props : propertiesOf code) (results : Array TypeAttr := #[])
    (operands : Array ValueRef := #[]) (successors : Array BlockPath := #[]) : Op :=
  .mk { code := ofDialect OpCode code
        properties := HasDialect.ofDialectProperties OpCode code props
        results, operands, successors } []

def constant (ty : LLType) (n : Int) : Op :=
  let .int w := ty
  leaf .mlir__constant { value := .integer (IntegerAttr.ofInt n (.signless w)) } #[lowerType ty]

/-- Shared by location scanning and emission: literals contribute exactly one at-use constant. -/
def literalOps (ty : LLType) : ResolvedValue → Array Op
  | .ref _ => #[]
  | .intConst n => #[constant ty n]

/-- Position scanning only inspects syntax; it never constructs or normalizes an attribute. -/
def literalOpCount : ResolvedValue → Nat
  | .ref _ => 0
  | .intConst _ => 1

theorem literalOps_size (ty : LLType) (v : ResolvedValue) :
    (literalOps ty v).size = literalOpCount v := by cases v <;> rfl

/-- One entry per source instruction. `next` is local to this target block. -/
def blockDefinitions (block : BlockPath) : List ResolvedInst → Nat → Nat → List ValueRef
  | [], _, _ => []
  | .phi _ _ :: rest, arg, next =>
    .argument block arg :: blockDefinitions block rest (arg + 1) next
  | .bin (.bin _ _ lhs rhs) :: rest, arg, next =>
    let result := next + literalOpCount lhs + literalOpCount rhs
    .result (block.child result) 0 :: blockDefinitions block rest arg (result + 1)

/-- Source instruction IDs index this concatenation directly, including phi definitions. -/
def definitionLocations (path : OpPath) (f : ResolvedFunction) : Array ValueRef :=
  (f.blocks.toList.zipIdx.flatMap fun (b, i) =>
    blockDefinitions (bodyBlock path i) b.insts 0 0).toArray

def lookup (path : OpPath) (f : ResolvedFunction) (defs : Array ValueRef) :
    ValueId → Except String ValueRef
  | .param i =>
    if i < f.header.params.length then .ok (.argument (bodyBlock path 0) i)
    else .error "undefined value"
  | .inst i => do
    let some ref := defs[i]? | throw "undefined value"
    return ref

def appendOp (op : Op) : EmitM Unit := modify (·.push op)

def operand (path : OpPath) (f : ResolvedFunction) (defs : Array ValueRef)
    (block : BlockPath) (ty : LLType) (value : ResolvedValue) : EmitM ValueRef := do
  let next := (← get).size
  modify (· ++ literalOps ty value)
  match value with
  | .ref id => StateT.lift (lookup path f defs id)
  | .intConst _ => return .result (block.child next) 0

/-- Only phi inputs and branch conditions have a type check in the current lowering.
Its equivalence to checking a materialized reference's type is still to be proved. -/
def typedOperand (path : OpPath) (f : ResolvedFunction) (defs : Array ValueRef)
    (block : BlockPath) (err : String) (ty : LLType) (value : ResolvedValue) : EmitM ValueRef := do
  let ref ← operand path f defs block ty value
  if let .ref id := value then
    unless f.valueType id == some ty do throw err
  return ref

def instruction (path : OpPath) (f : ResolvedFunction) (defs : Array ValueRef)
    (block : BlockPath) : ResolvedInst → EmitM Unit
  | .phi .. => pure ()
  | .bin (.bin opcode ty lhs rhs) => do
    let l ← operand path f defs block ty lhs
    let r ← operand path f defs block ty rhs
    appendOp (match opcode with
      | .and => leaf .and () #[lowerType ty] #[l, r]
      | .or => leaf .or { disjoint := false } #[lowerType ty] #[l, r]
      | .xor => leaf .xor () #[lowerType ty] #[l, r])

/-- Each edge expands separately, preserving duplicate successors and at-use constants. -/
def edge (path : OpPath) (f : ResolvedFunction) (defs : Array ValueRef)
    (block : BlockPath) (src dst : BlockId) : EmitM (BlockPath × Array ValueRef) := do
  let some target := f.blocks[dst]? | throw "invalid branch destination"
  let some inputs := selectPhiInputs src target.insts | throw "missing phi incoming value"
  let args ← inputs.mapM fun (ty, input) =>
    typedOperand path f defs block "phi incoming value has the wrong type" ty input
  return (bodyBlock path dst, args.toArray)

def terminator (path : OpPath) (f : ResolvedFunction) (defs : Array ValueRef)
    (block : BlockPath) (src : BlockId) : ResolvedTerminator → EmitM Unit
  | .ret value => do
    let v ← operand path f defs block f.header.retType value
    appendOp (leaf .return () #[] #[v])
  | .br dst => do
    let (b, args) ← edge path f defs block src dst
    appendOp (leaf .br { loop_annotation := none } #[] args #[b])
  | .condBr c yes no => do
    let x ← typedOperand path f defs block "branch condition must be i1" (.int 1) c
    let (y, ys) ← edge path f defs block src yes
    let (n, ns) ← edge path f defs block src no
    appendOp (leaf .cond_br
      { branch_weights := ⟨.signless 32, #[]⟩
        loop_annotation := none
        operandSegmentSizes := ⟨.signless 32, #[1, Int.ofNat ys.size, Int.ofNat ns.size]⟩ }
      #[] (#[x] ++ ys ++ ns) #[y, n])

def expandBlock (path : OpPath) (f : ResolvedFunction) (defs : Array ValueRef)
    (b : ResolvedBlock) (index : Nat) : Except String (Block Op) := do
  let block := bodyBlock path index
  let (_, operations) ← (do
    b.insts.forM (instruction path f defs block)
    terminator path f defs block index b.terminator).run #[]
  let arguments := if index == 0 then f.header.params.toArray.map (lowerType ·.ty)
    else (b.insts.filterMap fun i => i.phiType.map lowerType).toArray
  return ⟨arguments, operations.toList⟩

def functionOp (header : FuncHeader) (blocks : List (Block Op)) : Op :=
  .mk {
    code := ofDialect OpCode Llvm.func
    properties := HasDialect.ofDialectProperties OpCode Llvm.func {
      sym_name := ⟨header.name.toUTF8⟩
      function_type := {
        inputs := header.params.toArray.map (fun p => (lowerType p.ty).val)
        outputs := #[(lowerType header.retType).val] }
      extra := defaultFuncExtra } }
    [⟨blocks⟩]

/-- Validation precedes expansion; in particular, raw phi inputs are never normalized here. -/
def expandFunction (path : OpPath) (f : ResolvedFunction) : Except String Op := do
  checkBlocks f
  let defs := definitionLocations path f
  let blocks ← f.blocks.toList.zipIdx.mapM fun (b, i) => expandBlock path f defs b i
  return functionOp f.header blocks

def moduleOp (functions : List Op) : Op :=
  .mk {
    code := ofDialect OpCode Builtin.module
    properties := HasDialect.ofDialectProperties OpCode Builtin.module default
    attributes := defaultModuleAttrs }
    [⟨[⟨#[], functions⟩]⟩]

def expandModule (m : ResolvedModule) : Except String Op := do
  let functions ← m.funcs.zipIdx.mapM fun (f, i) => expandFunction [⟨0, 0, i⟩] f
  return moduleOp functions

end Veir.SkeletonPrototype.LLVMExpansion
