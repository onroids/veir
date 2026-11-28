import Experiment.Skeleton.Builder.Source
import Experiment.Skeleton.Builder.UseIndex

/-! Fill all final records from the completed path and use indexes. References may point forward or form cycles. Sibling selection precedes pointer lookup. -/

namespace Veir.SkeletonPrototype.Builder
variable {Code : Type} [IsOpCode Code]

/-- Reuse the once-built indexes; occurrence keys are (operation,index). -/
def rawOperation (s : Operation Code) (ix : Index)
    (vs : UseIndex OpOperandPtr ValuePtr) (bs : UseIndex BlockOperandPtr BlockPtr)
    (path : OpPath) : Veir.Operation Code := Id.run do
  let op := (s.at path).getD s
  let p := ix.placement
  let ptr := p.operation path
  let siblings := (ownerBlock path).toList.flatMap (children s)
  let pos := (path.getLast?.map (·.operation)).getD 0
  return {
    opType := op.label.code, properties := op.label.properties, attrs := op.label.attributes
    parent := (ownerBlock path).map p.block
    prev := (before siblings pos).map p.operation, next := siblings[pos+1]?.map p.operation
    results := op.label.results.mapIdx fun i ty =>
      ⟨⟨ty, vs.first[ValuePtr.opResult ⟨ptr, i⟩]?⟩, i, ptr⟩
    regions := ((List.range op.regions.length).map fun i => p.region ⟨path, i⟩).toArray
    operands := op.label.operands.mapIdx fun i ref =>
      let v := p.value ref; let u : OpOperandPtr := ⟨ptr, i⟩
      ⟨vs.next[u]?.getD none, (vs.previous[u]?.getD none).map .operandNextUse |>.getD (.valueFirstUse v), ptr, v⟩
    blockOperands := op.label.successors.mapIdx fun i ref =>
      let v := p.block ref; let u : BlockOperandPtr := ⟨ptr, i⟩
      ⟨bs.next[u]?.getD none, (bs.previous[u]?.getD none).map .blockOperandNextUse |>.getD (.blockFirstUse v), ptr, v⟩ }

def rawBlock (s : Operation Code) (ix : Index)
    (vs : UseIndex OpOperandPtr ValuePtr) (bs : UseIndex BlockOperandPtr BlockPtr)
    (path : BlockPath) : Veir.Block := Id.run do
  let b := (s.blockAt path).getD ⟨#[], []⟩
  let p := ix.placement
  let ptr := p.block path
  let ops := children s path
  let siblings := childBlocks s path.region
  return {
    parent := some (p.region path.region), prev := (before siblings path.index).map p.block
    next := siblings[path.index+1]?.map p.block
    firstOp := ops[0]?.map p.operation, lastOp := ops[ops.length-1]?.map p.operation
    firstUse := bs.first[ptr]?
    arguments := b.arguments.mapIdx fun i ty =>
      ⟨⟨ty, vs.first[ValuePtr.blockArgument ⟨ptr, i⟩]?⟩, i, (), ptr⟩ }

def rawRegion (s : Operation Code) (ix : Index) (path : RegionPath) : Veir.Region :=
  let bs := childBlocks s path
  ⟨bs[0]?.map ix.placement.block, bs[bs.length-1]?.map ix.placement.block,
    some (ix.placement.operation path.owner)⟩

/-- One reusable SSA index and one CFG index; raw arenas retain their exact order. -/
def ofSkeleton (s : Operation Code) : IRContext Code :=
  let ix := index s
  let vs := indexUses (operandRows s ix)
  let bs := indexUses (successorRows s ix)
  { operations := arena OperationPtr.mk (ix.operations.map (rawOperation s ix vs bs))
    regions := arena (fun i => ⟨ix.operations.length + i⟩) (ix.regions.map (rawRegion s ix))
    blocks := arena (fun i => ⟨ix.operations.length + ix.regions.length + i⟩)
      (ix.blocks.map (rawBlock s ix vs bs))
    nextID := ix.operations.length + ix.regions.length + ix.blocks.length }

end Veir.SkeletonPrototype.Builder
