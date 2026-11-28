import Experiment.Skeleton.Fold
import Std.Data.HashMap.Lemmas

/-! Preorder source paths give dense disjoint IDs. Occurrence rows retain each owner/local-index pair; references do not control traversal. -/

namespace Veir.SkeletonPrototype.Builder
variable {Code : Type} [IsOpCode Code]

/-- Preorder of operation paths. Reference edges do not affect enumeration. -/
def operationPaths (s : Operation Code) : List OpPath :=
  s.fold fun _ rs => [] :: rs.zipIdx.flatMap fun (r, ri) =>
    r.blocks.zipIdx.flatMap fun (b, bi) => b.operations.zipIdx.flatMap fun (ps, oi) =>
      ps.map (⟨ri, bi, oi⟩ :: ·)

structure Index where
  operations : List OpPath
  regions : List RegionPath
  blocks : List BlockPath

def index (s : Operation Code) : Index := Id.run do
  let ops := (operationPaths s).eraseDups
  let rs := (ops.flatMap fun p => (s.at p).toList.flatMap fun op =>
    (List.range op.regions.length).map (RegionPath.mk p)).eraseDups
  let bs := rs.flatMap fun p => (s.regionAt p).toList.flatMap fun r =>
    (List.range r.blocks.length).map (BlockPath.mk p)
  return ⟨ops, rs, bs.eraseDups⟩

def Index.placement (ix : Index) : Placement where
  operation p := ⟨ix.operations.idxOf p⟩
  region p := ⟨ix.operations.length + ix.regions.idxOf p⟩
  block p := ⟨ix.operations.length + ix.regions.length + ix.blocks.idxOf p⟩

def ownerBlock (p : OpPath) : Option BlockPath :=
  p.getLast?.map fun step => ⟨⟨p.dropLast, step.region⟩, step.block⟩

def children (s : Operation Code) (b : BlockPath) : List OpPath :=
  (List.range (((s.blockAt b).map (·.operations.length)).getD 0)).map b.child

def childBlocks (s : Operation Code) (r : RegionPath) : List BlockPath :=
  (List.range (((s.regionAt r).map (·.blocks.length)).getD 0)).map (BlockPath.mk r)

def before (xs : List α) (i : Nat) : Option α := if i = 0 then none else xs[i-1]?

/-- Each occurrence carries its own (operation,index), preserving duplicate uses. -/
def operandRows (s : Operation Code) (ix : Index) : List (OpOperandPtr × ValuePtr) :=
  ix.operations.flatMap fun p => ((s.at p).getD s).label.operands.toList.zipIdx.map
    fun (v, i) => (⟨ix.placement.operation p, i⟩, ix.placement.value v)

def successorRows (s : Operation Code) (ix : Index) : List (BlockOperandPtr × BlockPtr) :=
  ix.operations.flatMap fun p => ((s.at p).getD s).label.successors.toList.zipIdx.map
    fun (b, i) => (⟨ix.placement.operation p, i⟩, ix.placement.block b)

def uses [BEq β] (rows : List (α × β)) (v : β) : List α :=
  (rows.filter fun row => row.2 == v).map Prod.fst
def arena {Key : Type} [BEq Key] [Hashable Key] (key : Nat → Key) (rows : List α) :
    Std.HashMap Key α := .ofList (rows.zipIdx.map fun (row, i) => (key i, row))

end Veir.SkeletonPrototype.Builder
