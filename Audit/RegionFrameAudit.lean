import Veir.Parser.LLVMParser
import Veir.Parser.LoweringReverse

/-! Audit of the region-attachment frame refactor.
The legacy frame and totality statement are copied from
parser/simplify@0cdfc4811c965325187711775a534d3770f6e6cd.
The revised implementation is parser/simplify@d8d20b29aa7ecce316f477ecc4fc8286da08e17e.
This audit is kept outside the maintained parser branch.

Run `lake build Veir.Parser.LLVMParser Veir.Parser.LoweringReverse`, then
`lake env lean Audit/RegionFrameAudit.lean` on this branch.

The new frame is the old frame plus a region-parent preservation field.
The internal `Grew` projection now observes allocated regions only; no
claim of equivalence to its former unbounded region-parent field is made.
The legacy block-totality statement below is recovered unchanged. -/
namespace Veir.LLVMLowering
open LLVMParserProp NameResolutionSketch
namespace LegacyFrame
structure LoweringFrame (ctx ctx' : WfIRContext OpCode)
    (writes : List OperationPtr) (inserts : List BlockPtr) (extended : List RegionPtr) : Prop where
  bounds : ∀ p : GenericPtr, p.InBounds ctx.raw → p.InBounds ctx'.raw
  valueTypes : ∀ v : ValuePtr, v.InBounds ctx.raw → v.getType! ctx'.raw = v.getType! ctx.raw
  arguments : ∀ b : BlockPtr, b.InBounds ctx.raw → b.getArgumentTypes! ctx'.raw = b.getArgumentTypes! ctx.raw
  fields : ∀ {D : Type} [HasOpInfo D] [HasDialect OpCode D] {code : D} {props : propertiesOf code}
    {op : OperationPtr} {ts : Array TypeAttr} {vs : Array ValuePtr} {rs : Array RegionPtr}
    {attrs : DictionaryAttr} {ss : Array BlockPtr},
    op ∉ writes → MatchesOp ctx op code ts vs rs props attrs ss → MatchesOp ctx' op code ts vs rs props attrs ss
  parents : ∀ o : OperationPtr, o.InBounds ctx.raw → o ∉ writes → o.getParent! ctx'.raw = o.getParent! ctx.raw
  opChains : ∀ {b : BlockPtr} {os : Array OperationPtr}, b ∉ inserts → b.OpChain ctx.raw os → b.OpChain ctx'.raw os
  blockChains : ∀ {r : RegionPtr} {bs : Array BlockPtr}, r ∉ extended → r.BlockChain ctx.raw bs → r.BlockChain ctx'.raw bs
end LegacyFrame
namespace FrameAudit

theorem frame_forget (h : LoweringFrame ctx ctx' writes inserts extended attached) :
    LegacyFrame.LoweringFrame ctx ctx' writes inserts extended :=
  ⟨h.bounds, h.valueTypes, h.arguments, h.fields, h.parents, h.opChains, h.blockChains⟩

theorem frame_iff : LoweringFrame ctx ctx' writes inserts extended attached ↔
    LegacyFrame.LoweringFrame ctx ctx' writes inserts extended ∧
      ∀ r : RegionPtr, r.InBounds ctx.raw → r ∉ attached →
        r.getParent! ctx'.raw = r.getParent! ctx.raw := by
  constructor
  · intro h; exact ⟨frame_forget h, h.regionParents⟩
  · rintro ⟨h, hp⟩
    exact ⟨h.bounds, h.valueTypes, h.arguments, h.fields, h.parents, h.opChains, h.blockChains, hp⟩

open Complete
theorem lowerBlocks_total_legacy {plans : List BlockLoweringPlan} {V : List (List ValuePtr) → ValueMap}
    {blocks : Array BlockPtr} (hs : AllocationSafe ctx.raw)
    (hready : ∀ groups c, LegacyFrame.LoweringFrame ctx c [] [] [] →
      ResolvesList (fun p defs => DefinitionsAllocated c p.block 0 p.source.insts defs) plans groups →
      (∀ id v, V groups id = some v → v.InBounds c.raw) ∧ ∀ p ∈ plans, p.block.InBounds c.raw ∧
        (∀ i ∈ p.insts, OperandsDefined (V groups) i) ∧
        TermReady c f blocks (V groups) p.index p.source.terminator) :
    ∃ ctx', (lowerBlocks plans (fun g => lookupValue (V g)) fun values p =>
      lowerTerminator f blocks values p.block p.index p.source.terminator).run ctx = .ok ((), ctx') ∧
        AllocationSafe ctx'.raw := by
  obtain ⟨c, h, hs, _⟩ := Complete.lowerBlocks_total hs
    (fun groups c hf => hready groups c (frame_forget hf))
  exact ⟨c, h, hs⟩

#print axioms frame_iff
#print axioms lowerBlocks_total_legacy
end FrameAudit
end Veir.LLVMLowering
