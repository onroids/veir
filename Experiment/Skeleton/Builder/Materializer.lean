import Experiment.Skeleton.Builder.Skeleton
import Veir.Rewriter.WfRewriter
import Veir.Parser.DecidableInBounds

namespace Veir.SkeletonPrototype.RecursiveMaterializer

variable {Code : Type} [HasOpInfo Code]

abbrev BuildM (Code : Type) [IsOpCode Code] := StateT (WfIRContext Code) (Except String)

def require {α : Type} (message : String) : Option α → BuildM Code α
  | some value => pure value
  | none => throw message

def createRegion : BuildM Code RegionPtr := do
  let (ctx, region) ← require "region allocation failed" (WfRewriter.createRegion (← get))
  set ctx
  return region

def createBlock (arguments : Array TypeAttr) : BuildM Code BlockPtr := do
  let (ctx, block) ← require "block allocation failed"
    (WfRewriter.createBlock (← get) arguments none (by simp))
  set ctx
  return block

def attachBlock (region : RegionPtr) (block : BlockPtr) : BuildM Code Unit := do
  let ctx ← get
  if hb : block.InBounds ctx.raw then
    if hr : (BlockInsertPoint.atEnd region).InBounds ctx.raw then
      let ctx ← require "block insertion failed"
        (WfRewriter.insertBlock ctx block (.atEnd region) hb hr)
      set ctx
    else throw "block insertion region is out of bounds"
  else throw "inserted block is out of bounds"

def attach (block : BlockPtr) (operation : OperationPtr) : BuildM Code Unit := do
  let ctx ← get
  if ho : operation.InBounds ctx.raw then
    if hb : (InsertPoint.atEnd block).InBounds ctx.raw then
      let ctx ← require "operation insertion failed"
        (WfRewriter.insertOp ctx operation (.atEnd block) ho hb)
      set ctx
    else throw "insertion block is out of bounds"
  else throw "inserted operation is out of bounds"

/-- Complete regions are attached once, when their owning operation is created. -/
def createOperation (label : Label Code) (regions : Array RegionPtr) : BuildM Code OperationPtr := do
  let ctx ← get
  if hr : ∀ r ∈ regions, r.InBounds ctx.raw then
    let (ctx, ptr) ← require "operation allocation failed"
      (WfRewriter.createOp ctx label.code label.results #[] #[] regions label.properties none
        (by simp) (by simp) hr (by simp))
    if ho : ptr.InBounds ctx.raw then
      set (WfRewriter.setAttributes ctx ptr label.attributes ho)
      return ptr
    else throw "allocated operation is out of bounds"
  else throw "operation region is out of bounds"

/-- Children are complete detached fragments before they are appended to their block. -/
def allocationAlgebra (label : Label Code) (regions : List (Region (BuildM Code OperationLayout))) :
    BuildM Code OperationLayout := do
  let regions ← regions.mapM fun region => do
    let ptr ← createRegion
    let blocks ← region.blocks.mapM fun block => do
      let blockPtr ← createBlock block.arguments
      let operations ← block.operations.mapM fun allocateChild => do
        let child ← allocateChild
        attach blockPtr child.pointer
        return child
      attachBlock ptr blockPtr
      return (⟨blockPtr, operations⟩ : BlockLayout OperationLayout)
    return (⟨ptr, blocks⟩ : RegionLayout OperationLayout)
  let ptr ← createOperation label (regions.map RegionLayout.pointer).toArray
  return .mk ptr regions

def allocate (skeleton : Operation Code) : BuildM Code OperationLayout :=
  skeleton.fold allocationAlgebra

def pushValue (layout : OperationLayout) (op : OperationPtr) (ref : ValueRef) : BuildM Code Unit := do
  let value ← require "missing value definition" (layout.value ref)
  let ctx ← get
  if ho : op.InBounds ctx.raw then
    if hv : value.InBounds ctx.raw then
      set (WfRewriter.pushOperand ctx op value ho hv)
    else throw "value reference is out of bounds"
  else throw "operand owner is out of bounds"

def pushSuccessor (layout : OperationLayout) (op : OperationPtr) (ref : BlockPath) : BuildM Code Unit := do
  let block ← require "missing successor block" (layout.blockAt ref)
  let ctx ← get
  if ho : op.InBounds ctx.raw then
    if hb : block.pointer.InBounds ctx.raw then
      set (WfRewriter.pushBlockOperand ctx op block.pointer ho hb)
    else throw "successor reference is out of bounds"
  else throw "successor owner is out of bounds"

/-- Wiring reads a fixed complete layout, including definitions not yet visited. -/
def wiringAlgebra (layout : OperationLayout) (label : Label Code)
    (regions : List (Region (OpPath → BuildM Code Unit))) (path : OpPath) : BuildM Code Unit := do
  let op ← require "missing operation" (layout.at path)
  label.operands.forM (pushValue layout op.pointer)
  label.successors.forM (pushSuccessor layout op.pointer)
  regions.zipIdx.forM fun (region, r) =>
    region.blocks.zipIdx.forM fun (block, b) =>
      block.operations.zipIdx.forM fun (wireChild, o) => wireChild (path ++ [⟨r, b, o⟩])

def wire (skeleton : Operation Code) (layout : OperationLayout) : BuildM Code Unit :=
  skeleton.fold (wiringAlgebra layout) []

def build (skeleton : Operation Code) : Except String (WfIRContext Code × OperationPtr) := do
  let action : BuildM Code OperationPtr := do
    let layout ← allocate skeleton
    wire skeleton layout
    return layout.pointer
  let (root, ctx) ← action.run ⟨IRContext.empty Code, IRContext.empty_wellFormed⟩
  return (ctx, root)

end Veir.SkeletonPrototype.RecursiveMaterializer
