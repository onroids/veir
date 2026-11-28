import Experiment.Skeleton.Builder.Materializer

namespace Veir.SkeletonPrototype.RecursiveMaterializer

variable {Code : Type} [HasOpInfo Code]

/-- Wiring preserves static observations and complete containment. References
and their def-use links are intentionally absent from this frame. -/
structure StaticFrame (before after : WfIRContext Code) : Prop where
  bounds : ∀ ptr : GenericPtr, ptr.InBounds before.raw → ptr.InBounds after.raw
  code : ∀ op : OperationPtr, op.InBounds before.raw → op.getOpType! after.raw = op.getOpType! before.raw
  properties : ∀ (op : OperationPtr) (code : Code), op.InBounds before.raw →
    op.getProperties! after.raw code = op.getProperties! before.raw code
  attributes : ∀ op : OperationPtr, op.InBounds before.raw → op.getAttributes! after.raw = op.getAttributes! before.raw
  results : ∀ op : OperationPtr, op.InBounds before.raw → op.getResultTypes! after.raw = op.getResultTypes! before.raw
  regions : ∀ op : OperationPtr, op.InBounds before.raw → op.getRegions! after.raw = op.getRegions! before.raw
  arguments : ∀ block : BlockPtr, block.InBounds before.raw →
    block.getArgumentTypes! after.raw = block.getArgumentTypes! before.raw
  regionParent : ∀ region : RegionPtr, region.InBounds before.raw → region.getParent! after.raw = region.getParent! before.raw
  blockParent : ∀ block : BlockPtr, block.InBounds before.raw → block.getParent! after.raw = block.getParent! before.raw
  opChains : ∀ {block : BlockPtr} {ops : Array OperationPtr}, block.OpChain before.raw ops → block.OpChain after.raw ops
  blockChains : ∀ {region : RegionPtr} {blocks : Array BlockPtr}, region.BlockChain before.raw blocks → region.BlockChain after.raw blocks

theorem StaticFrame.refl (ctx : WfIRContext Code) : StaticFrame ctx ctx :=
  ⟨fun _ hp => hp, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun h => h, fun h => h⟩

theorem StaticFrame.trans {a b c : WfIRContext Code} (ab : StaticFrame a b) (bc : StaticFrame b c) :
    StaticFrame a c := {
  bounds := fun ptr hp => bc.bounds ptr (ab.bounds ptr hp)
  code := fun op hp => (bc.code op (ab.bounds (.operation op) hp)).trans (ab.code op hp)
  properties := fun op code hp => (bc.properties op code (ab.bounds (.operation op) hp)).trans (ab.properties op code hp)
  attributes := fun op hp => (bc.attributes op (ab.bounds (.operation op) hp)).trans (ab.attributes op hp)
  results := fun op hp => (bc.results op (ab.bounds (.operation op) hp)).trans (ab.results op hp)
  regions := fun op hp => (bc.regions op (ab.bounds (.operation op) hp)).trans (ab.regions op hp)
  arguments := fun block hp => (bc.arguments block (ab.bounds (.block block) hp)).trans (ab.arguments block hp)
  regionParent := fun region hp => (bc.regionParent region (ab.bounds (.region region) hp)).trans (ab.regionParent region hp)
  blockParent := fun block hp => (bc.blockParent block (ab.bounds (.block block) hp)).trans (ab.blockParent block hp)
  opChains := fun h => bc.opChains (ab.opChains h)
  blockChains := fun h => bc.blockChains (ab.blockChains h) }

theorem StaticFrame.pushValue {ctx : WfIRContext Code} {op : OperationPtr} {value : ValuePtr}
    (ho : op.InBounds ctx.raw) (hv : value.InBounds ctx.raw) :
    StaticFrame ctx (WfRewriter.pushOperand ctx op value ho hv) := by
  constructor
  · intro ptr hp; grind [WfRewriter.pushOperand]
  · intro ptr hp; simp [WfRewriter.pushOperand]
  · intro ptr code hp; simp [WfRewriter.pushOperand]
  · intro ptr hp; simp [WfRewriter.pushOperand]
  · intro ptr hp; apply Array.ext <;> grind [WfRewriter.pushOperand]
  · intro ptr hp; apply Array.ext <;> grind [WfRewriter.pushOperand]
  · intro ptr hp; apply Array.ext <;> grind [WfRewriter.pushOperand]
  · intro ptr hp; simp [WfRewriter.pushOperand]
  · intro ptr hp; simp [WfRewriter.pushOperand]
  · intro block ops chain
    apply BlockPtr.OpChain_unchanged chain <;> grind [WfRewriter.pushOperand]
  · intro region blocks chain
    apply RegionPtr.blockChain_unchanged chain <;> grind [WfRewriter.pushOperand]

theorem StaticFrame.pushSuccessor {ctx : WfIRContext Code} {op : OperationPtr} {block : BlockPtr}
    (ho : op.InBounds ctx.raw) (hb : block.InBounds ctx.raw) :
    StaticFrame ctx (WfRewriter.pushBlockOperand ctx op block ho hb) := by
  constructor
  · intro ptr hp; grind [WfRewriter.pushBlockOperand]
  · intro ptr hp; simp [WfRewriter.pushBlockOperand]
  · intro ptr code hp; simp [WfRewriter.pushBlockOperand]
  · intro ptr hp; simp [WfRewriter.pushBlockOperand]
  · intro ptr hp; apply Array.ext <;> grind [WfRewriter.pushBlockOperand]
  · intro ptr hp; apply Array.ext <;> grind [WfRewriter.pushBlockOperand]
  · intro ptr hp; apply Array.ext <;> grind [WfRewriter.pushBlockOperand]
  · intro ptr hp; simp [WfRewriter.pushBlockOperand]
  · intro ptr hp; simp [WfRewriter.pushBlockOperand]
  · intro body ops chain
    apply BlockPtr.OpChain_unchanged chain <;> grind [WfRewriter.pushBlockOperand]
  · intro region blocks chain
    apply RegionPtr.blockChain_unchanged chain <;> grind [WfRewriter.pushBlockOperand]

end Veir.SkeletonPrototype.RecursiveMaterializer
