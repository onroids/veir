import Veir.Parser.LoweringSound

/-! The shared creation contracts recover the previous auxiliary guarantees.

Old: d8d20b29aa7ecce316f477ecc4fc8286da08e17e
New: 74b4502131ac0ebcb5a076784b2d62611f817f04

The theorem statements below are copied from the old LoweringComplete and
LoweringSound files. Their proofs use only the new shared creation contracts.
Executable definitions and the lowering relation are unchanged.

From a built checkout of the new revision:
  lake env lean /path/to/Audit/CreationContracts.lean
-/

namespace Veir.LLVMLowering.CreationAudit
open LLVMParserProp NameResolutionSketch Complete
variable {ctx ctx' : WfIRContext OpCode}

namespace OldComplete

theorem wfCreateBlock_spec
    (h : WfRewriter.createBlock ctx ts (some (.atEnd region)) hi = some (ctx', b)) :
    Grew ctx ctx' ∧ b.InBounds ctx'.raw ∧ b.getArgumentTypes! ctx'.raw = ts := by
  have spec := Creation.wfCreateBlock_spec h
  exact ⟨Complete.Grew.of spec.frame, spec.empty.blockInBounds, spec.arguments⟩

theorem createBlock_ok (h : (createBlock region ts).run ctx = .ok (b, ctx')) :
    Grew ctx ctx' ∧ b.InBounds ctx'.raw ∧ b.getArgumentTypes! ctx'.raw = ts := by
  have spec := Creation.createBlock_spec h
  exact ⟨Complete.Grew.of spec.frame, spec.empty.blockInBounds, spec.arguments⟩

theorem createBody_ok (h : (createBody ts).run ctx = .ok ((region, entry), ctx')) :
    (∀ p : GenericPtr, p.InBounds ctx.raw → p.InBounds ctx'.raw) ∧ region.InBounds ctx'.raw ∧
      region.getParent! ctx'.raw = none ∧ entry.InBounds ctx'.raw ∧ entry.getArgumentTypes! ctx'.raw = ts := by
  have spec := Creation.createBody_spec h
  exact ⟨spec.frame.bounds, spec.chain.inBounds, spec.detached,
    spec.empty.blockInBounds, spec.arguments⟩

theorem createBlocks_ok
    (h : (xs.mapM (createBlock region ∘ ts)).run ctx = .ok (blocks, ctx')) :
    Grew ctx ctx' ∧ ResolvesList (fun x b => b.InBounds ctx'.raw ∧ b.getArgumentTypes! ctx'.raw = ts x)
      xs blocks := by
  have spec := Creation.createBlocks_spec h
  exact ⟨Complete.Grew.of spec.frame, spec.signatures⟩

end OldComplete

namespace OldSound

theorem createRegion_raw (h : WfRewriter.createRegion ctx = some (ctx', region)) :
    Rewriter.createRegion ctx.raw = some (ctx'.raw, region) := by
  exact Creation.createRegion_raw h

theorem createRegion_frame (h : WfRewriter.createRegion ctx = some (ctx', region)) :
    LoweringFrame ctx ctx' [] [] [] := by
  exact Creation.createRegion_frame h

theorem createBlock_frame
    (h : WfRewriter.createBlock ctx ts (some (.atEnd r)) hi = some (ctx', b)) :
    LoweringFrame ctx ctx' [] [] [r] := by
  exact (Creation.wfCreateBlock_spec h).frame

theorem blockChain_createBlock_atEnd
    (hc : r.BlockChain ctx.raw bs)
    (h : WfRewriter.createBlock ctx ts (some (.atEnd r)) hi = some (ctx', b)) :
    r.BlockChain ctx'.raw (bs.push b) := by
  exact (Creation.wfCreateBlock_spec h).append hc

theorem wfCreateBlock_fresh
    (h : WfRewriter.createBlock ctx ts (some (.atEnd r)) hi = some (ctx', b)) :
    ¬b.InBounds ctx.raw := by
  exact (Creation.wfCreateBlock_spec h).fresh

theorem createBody_spec (h : (createBody ts).run ctx = .ok ((r, entry), ctx')) :
    LoweringFrame ctx ctx' [] [] [] ∧ r.BlockChain ctx'.raw #[entry] ∧ entry.OpChain ctx'.raw #[] ∧
      ¬r.InBounds ctx.raw ∧ ¬entry.InBounds ctx.raw := by
  have spec := Creation.createBody_spec h
  exact ⟨spec.frame, spec.chain, spec.empty, spec.freshRegion, spec.freshEntry⟩

theorem createBlock_step (h : (createBlock r ts).run ctx = .ok (b, ctx'))
    (hc : r.BlockChain ctx.raw bs) :
    LoweringFrame ctx ctx' [] [] [r] ∧ r.BlockChain ctx'.raw (bs.push b) ∧ b.OpChain ctx'.raw #[] ∧ ¬b.InBounds ctx.raw := by
  have spec := Creation.createBlock_spec h
  exact ⟨spec.frame, spec.append hc, spec.empty, spec.fresh⟩

theorem createBlocks_spec {xs : List α} (h : (xs.mapM (createBlock r ∘ types)).run ctx = .ok (blocks, ctx'))
    (hc : r.BlockChain ctx.raw bs) :
    LoweringFrame ctx ctx' [] [] [r] ∧ r.BlockChain ctx'.raw (bs ++ blocks.toArray) ∧
      ∀ block ∈ blocks, block.OpChain ctx'.raw #[] ∧ ¬block.InBounds ctx.raw := by
  have spec := Creation.createBlocks_spec h
  refine ⟨spec.frame, spec.append hc, fun b hb => ?_⟩
  obtain ⟨x, hx, he⟩ := spec.entries.mem_right hb
  exact ⟨he.1, he.2.1⟩

end OldSound

end Veir.LLVMLowering.CreationAudit

#print axioms Veir.LLVMLowering.CreationAudit.OldComplete.wfCreateBlock_spec
#print axioms Veir.LLVMLowering.CreationAudit.OldComplete.createBlock_ok
#print axioms Veir.LLVMLowering.CreationAudit.OldComplete.createBody_ok
#print axioms Veir.LLVMLowering.CreationAudit.OldComplete.createBlocks_ok
#print axioms Veir.LLVMLowering.CreationAudit.OldSound.createRegion_raw
#print axioms Veir.LLVMLowering.CreationAudit.OldSound.createRegion_frame
#print axioms Veir.LLVMLowering.CreationAudit.OldSound.createBlock_frame
#print axioms Veir.LLVMLowering.CreationAudit.OldSound.blockChain_createBlock_atEnd
#print axioms Veir.LLVMLowering.CreationAudit.OldSound.wfCreateBlock_fresh
#print axioms Veir.LLVMLowering.CreationAudit.OldSound.createBody_spec
#print axioms Veir.LLVMLowering.CreationAudit.OldSound.createBlock_step
#print axioms Veir.LLVMLowering.CreationAudit.OldSound.createBlocks_spec
