import Veir.IR.WellFormed

/-! A closed-root, pointer-free ordered containment skeleton.

An absolute path can name any definition within the root, including an outer
region's definition captured by a nested operation. This schema imposes no
dominance or lexical-scope policy. External captures need an explicit future
environment; they are not represented by a fabricated in-root path.
-/

namespace Veir.SkeletonPrototype

structure Step where
  region : Nat
  block : Nat
  operation : Nat
  deriving DecidableEq, Repr

abbrev OpPath := List Step

structure RegionPath where
  owner : OpPath
  index : Nat
  deriving DecidableEq, Repr

structure BlockPath where
  region : RegionPath
  index : Nat
  deriving DecidableEq, Repr

def BlockPath.child (b : BlockPath) (index : Nat) : OpPath :=
  b.region.owner ++ [⟨b.region.index, b.index, index⟩]

inductive ValueRef where
  | argument (block : BlockPath) (index : Nat)
  | result (operation : OpPath) (index : Nat)
  deriving DecidableEq, Repr

structure Block (Child : Type) where
  arguments : Array TypeAttr
  operations : List Child

structure Region (Child : Type) where
  blocks : List (Block Child)

/-- All fields are semantic observations; allocation IDs and use-list links are absent. -/
structure Label (Code : Type) [IsOpCode Code] where
  code : Code
  properties : propertiesOf code
  attributes : DictionaryAttr := .empty
  results : Array TypeAttr := #[]
  operands : Array ValueRef := #[]
  successors : Array BlockPath := #[]

inductive Operation (Code : Type) [IsOpCode Code] where
  | mk (label : Label Code) (regions : List (Region (Operation Code)))

variable {Code : Type} [IsOpCode Code]

def Operation.label : Operation Code → Label Code
  | .mk label _ => label

def Operation.regions : Operation Code → List (Region (Operation Code))
  | .mk _ regions => regions

def Operation.at (root : Operation Code) : OpPath → Option (Operation Code)
  | [] => some root
  | step :: rest => do
      let region ← root.regions[step.region]?
      let block ← region.blocks[step.block]?
      let child ← block.operations[step.operation]?
      child.at rest

def Operation.regionAt (root : Operation Code) (p : RegionPath) :
    Option (Region (Operation Code)) := do
  let owner ← root.at p.owner
  owner.regions[p.index]?

def Operation.blockAt (root : Operation Code) (p : BlockPath) :
    Option (Block (Operation Code)) := do
  let region ← root.regionAt p.region
  region.blocks[p.index]?

def Operation.valueType (root : Operation Code) : ValueRef → Option TypeAttr
  | .argument p i => do let block ← root.blockAt p; block.arguments[i]?
  | .result p i => do let op ← root.at p; op.label.results[i]?

/-- Forward references and cycles in SSA/CFG references are permitted. -/
def ReferencesInBounds (root : Operation Code) : Prop :=
  ∀ path op, root.at path = some op →
    (∀ v ∈ op.label.operands, (root.valueType v).isSome) ∧
    (∀ b ∈ op.label.successors, (root.blockAt b).isSome)

/-- A candidate interpretation. Validity and injectivity are not hidden in this data. -/
structure Placement where
  operation : OpPath → OperationPtr
  region : RegionPath → RegionPtr
  block : BlockPath → BlockPtr

def Placement.value (p : Placement) : ValueRef → ValuePtr
  | .argument b i => .blockArgument ⟨p.block b, i⟩
  | .result o i => .opResult ⟨p.operation o, i⟩

/-- Injectivity is required only at positions actually present in the finite tree. -/
def Placement.InjectiveOn (p : Placement) (skeleton : Operation Code) : Prop :=
  (∀ a b, (skeleton.at a).isSome → (skeleton.at b).isSome →
    p.operation a = p.operation b → a = b) ∧
  (∀ a b, (skeleton.regionAt a).isSome → (skeleton.regionAt b).isSome →
    p.region a = p.region b → a = b) ∧
  (∀ a b, (skeleton.blockAt a).isSome → (skeleton.blockAt b).isSome →
    p.block a = p.block b → a = b)

/-- The generic observable fields of an operation at one structural position. -/
structure OperationRealizes (ctx : WfIRContext Code) (p : Placement)
    (path : OpPath) (op : Operation Code) : Prop where
  inBounds : (p.operation path).InBounds ctx.raw
  code : (p.operation path).getOpType! ctx.raw = op.label.code
  properties : (p.operation path).getProperties! ctx.raw op.label.code = op.label.properties
  attributes : (p.operation path).getAttributes! ctx.raw = op.label.attributes
  results : (p.operation path).getResultTypes! ctx.raw = op.label.results
  operands : (p.operation path).getOperands! ctx.raw = op.label.operands.map p.value
  successors : (p.operation path).getSuccessors! ctx.raw = op.label.successors.map p.block
  regions : (p.operation path).getRegions! ctx.raw =
    (List.range op.regions.length).toArray.map (fun i => p.region ⟨path, i⟩)

structure RegionRealizes (ctx : WfIRContext Code) (p : Placement)
    (path : RegionPath) (region : Region (Operation Code)) : Prop where
  inBounds : (p.region path).InBounds ctx.raw
  parent : (p.region path).getParent! ctx.raw = some (p.operation path.owner)
  blocks : (p.region path).BlockChain ctx.raw
    ((List.range region.blocks.length).toArray.map (fun i => p.block ⟨path, i⟩))

structure BlockRealizes (ctx : WfIRContext Code) (p : Placement)
    (path : BlockPath) (block : Block (Operation Code)) : Prop where
  inBounds : (p.block path).InBounds ctx.raw
  parent : (p.block path).getParent! ctx.raw = some (p.region path.region)
  arguments : (p.block path).getArgumentTypes! ctx.raw = block.arguments
  operations : (p.block path).OpChain ctx.raw
    ((List.range block.operations.length).toArray.map (fun i => p.operation (path.child i)))

/-- Exact ordered containment supplies non-root operation ownership through OpChain. -/
structure Placement.Realizes (p : Placement) (ctx : WfIRContext Code)
    (skeleton : Operation Code) : Prop where
  injective : p.InjectiveOn skeleton
  operations : ∀ path op, skeleton.at path = some op → OperationRealizes ctx p path op
  regions : ∀ path region, skeleton.regionAt path = some region → RegionRealizes ctx p path region
  blocks : ∀ path block, skeleton.blockAt path = some block → BlockRealizes ctx p path block

/-- Independent graph interpretation. The root's parent/siblings are outside it.
One existential record contains three path-to-pointer functions; there are no
per-instruction/operand layout witnesses. No materializer or decoder occurs here. -/
def Represents (ctx : WfIRContext Code) (root : OperationPtr)
    (skeleton : Operation Code) : Prop :=
  ReferencesInBounds skeleton ∧ ∃ p : Placement,
    p.operation [] = root ∧ p.Realizes ctx skeleton

end Veir.SkeletonPrototype
