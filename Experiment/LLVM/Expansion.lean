import Experiment.LLVM.Source.Domain
import Experiment.LLVM.Atoms
import Experiment.Skeleton.Paths
import Experiment.Skeleton.Builder.ShapeLemmas

/-! Total, function-relative expansion after one domain decision. Internal helpers
are defined on all syntax: missing definitions use argument 0 of entry, and missing
edge inputs use []. These defaults are unreachable on the validated domain; see
LLVMFrontend.Closure. No operand, phi, or condition check runs during expansion. -/

namespace Veir.LLVMFrontend

open LLVMParserProp NameResolutionSketch LLVMSource SkeletonPrototype

/-- Reference-independent shape. Compute all definition positions before substituting references. -/
def tileSize : ResolvedInst → Nat
  | .phi .. => 0
  | .bin (.bin _ _ lhs rhs) => literalOpCount lhs + literalOpCount rhs + 1

def blockDefinitions (block : BlockPath) : List ResolvedInst → Nat → Nat → List ValueRef
  | [], _, _ => []
  | inst :: rest, arg, next =>
    match inst with
    | .phi .. => .argument block arg :: blockDefinitions block rest (arg + 1) next
    | .bin _ => .result (block.child (next + tileSize inst - 1)) 0 ::
        blockDefinitions block rest arg (next + tileSize inst)

/-- Source instruction IDs directly index this one table, concatenated in block order. -/
def definitionLocations (f : ResolvedFunction) : Array ValueRef :=
  (f.blocks.toList.zipIdx.flatMap fun (b, i) =>
    blockDefinitions (bodyBlock [] i) b.insts 0 0).toArray

def sourceReference (defs : Array ValueRef) : ValueId → ValueRef
  | .param i => .argument (bodyBlock [] 0) i
  | .inst i => defs[i]?.getD (.argument (bodyBlock [] 0) 0)

def operandReference (defs : Array ValueRef) (block : BlockPath) (next : Nat) :
    ResolvedValue → ValueRef
  | .ref id => sourceReference defs id
  | .intConst _ => .result (block.child next) 0

def instructionOps (defs : Array ValueRef) (block : BlockPath) (next : Nat) :
    ResolvedInst → List Op
  | .phi .. => []
  | .bin (.bin opcode ty lhs rhs) =>
    let l := operandReference defs block next lhs
    let r := operandReference defs block (next + literalOpCount lhs) rhs
    (literalOps ty lhs).toList ++ (literalOps ty rhs).toList ++ [match opcode with
      | .and => leaf .and () #[lowerType ty] #[l, r]
      | .or => leaf .or { disjoint := false } #[lowerType ty] #[l, r]
      | .xor => leaf .xor () #[lowerType ty] #[l, r]]

/-- The same static size drives both scanning and tile concatenation. -/
theorem instructionOps_length (defs : Array ValueRef) (block : BlockPath)
    (next : Nat) (inst : ResolvedInst) :
    (instructionOps defs block next inst).length = tileSize inst := by
  cases inst with
  | phi => rfl
  | bin inst => cases inst; simp [instructionOps, tileSize, literalOps_size, Nat.add_assoc]

def instructions (defs : Array ValueRef) (block : BlockPath) :
    List ResolvedInst → Nat → Nat × List Op
  | [], next => (next, [])
  | inst :: rest, next =>
    let (finish, ops) := instructions defs block rest (next + tileSize inst)
    (finish, instructionOps defs block next inst ++ ops)

/-- Each successor occurrence independently selects its inputs, retaining duplicate edges. -/
def edgeInputs (f : ResolvedFunction) (src dst : BlockId) : List (LLType × ResolvedValue) :=
  ((f.blocks[dst]?).bind fun target => selectPhiInputs src target.insts).getD []

def operands (defs : Array ValueRef) (block : BlockPath) :
    List (LLType × ResolvedValue) → Nat → Nat × List ValueRef × List Op
  | [], next => (next, [], [])
  | (ty, value) :: rest, next =>
    let (finish, refs, ops) := operands defs block rest (next + literalOpCount value)
    (finish, operandReference defs block next value :: refs, (literalOps ty value).toList ++ ops)

def terminatorOps (f : ResolvedFunction) (defs : Array ValueRef)
    (src next : Nat) : ResolvedTerminator → List Op
  | .ret value =>
    let block := bodyBlock [] src
    (literalOps f.header.retType value).toList ++
      [leaf .return () #[] #[operandReference defs block next value]]
  | .br dst =>
    let (_, refs, ops) := operands defs (bodyBlock [] src) (edgeInputs f src dst) next
    ops ++ [leaf .br { loop_annotation := none } #[] refs.toArray #[bodyBlock [] dst]]
  | .condBr condition yes no =>
    let block := bodyBlock [] src
    let x := operandReference defs block next condition
    let (afterYes, ys, yesOps) := operands defs block (edgeInputs f src yes)
      (next + literalOpCount condition)
    let (_, ns, noOps) := operands defs block (edgeInputs f src no) afterYes
    (literalOps (.int 1) condition).toList ++ yesOps ++ noOps ++
      [leaf .cond_br {
        branch_weights := ⟨.signless 32, #[]⟩
        loop_annotation := none
        operandSegmentSizes := ⟨.signless 32, #[1, Int.ofNat ys.length, Int.ofNat ns.length]⟩ }
        #[] (#[x] ++ ys.toArray ++ ns.toArray) #[bodyBlock [] yes, bodyBlock [] no]]

def block (f : ResolvedFunction) (defs : Array ValueRef) (b : ResolvedBlock)
    (index : Nat) : SkeletonPrototype.Block Op :=
  let (next, ops) := instructions defs (bodyBlock [] index) b.insts 0
  let arguments := if index == 0 then f.header.params.toArray.map (lowerType ·.ty)
    else (b.insts.filterMap fun i => i.phiType.map lowerType).toArray
  ⟨arguments, ops ++ terminatorOps f defs index next b.terminator⟩

/-- Internal total implementation; callers validate once at the module boundary. -/
def function (f : ResolvedFunction) : Op :=
  let defs := definitionLocations f
  functionOp f.header (f.blocks.toList.zipIdx.map fun (b, i) => block f defs b i)

/-- One tree traversal rebases the function-relative references for module embedding. -/
def rebase {Code : Type} [IsOpCode Code] (pre : OpPath) : SkeletonPrototype.Operation Code → SkeletonPrototype.Operation Code :=
  SkeletonPrototype.Operation.fold fun label regions => .mk { label with
    operands := label.operands.map (ValueRef.prefixed pre)
    successors := label.successors.map (BlockPath.prefixed pre) } regions

def expand (m : ValidatedModule) : Op :=
  moduleOp (m.val.funcs.zipIdx.map fun (f, i) => rebase [⟨0, 0, i⟩] (function f))

end Veir.LLVMFrontend
