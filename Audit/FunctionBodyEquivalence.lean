import Veir.Parser.LoweringIso
import Veir.Parser.LoweringReverse

/-! Migration audit for the shared function-body view.

Old revision: 74b4502131ac0ebcb5a076784b2d62611f817f04
New revision: 8f92a5cb0497e19b726e618718ec19505c82d255

The old predicates are copied verbatim apart from their names from
Veir/Parser/LoweringIso.lean and Veir/Parser/LoweringReverse.lean at the old
revision. Both logical equivalences are proved in both directions.

From a built checkout of the new revision:
  lake env lean /path/to/Audit/FunctionBodyEquivalence.lean
-/

namespace Veir.LLVMLowering.FunctionBodyAudit

open LLVMParserProp NameResolutionSketch Unique

def OldFuncView (ctx : WfIRContext OpCode) (f : ResolvedFunction) (o : OperationPtr) (values : ValueMap) : Prop :=
  MatchesOp ctx o Llvm.func #[] #[] #[regOf ctx o] (funcProps f) ∧
  (regOf ctx o).BlockChain ctx.raw (bodyOf ctx o).toArray ∧ (bodyOf ctx o).length = f.blocks.size ∧
  (∃ entry, (bodyOf ctx o)[0]? = some entry ∧ LowersEntry ctx f ((bodyOf ctx o)[·]?) values entry) ∧
  ∀ i dst, i ≠ 0 → (bodyOf ctx o)[i]? = some dst → LowersBlock ctx f ((bodyOf ctx o)[·]?) values i dst

structure OldFunctionShape (ctx : WfIRContext OpCode) (f : ResolvedFunction) (body : Array BlockPtr)
    (entry : BlockPtr) (values : ValueMap) : Prop where
  valid : ValidResolvedFunction f
  nodup : body.toList.Nodup
  size : body.size = f.blocks.size
  entryEq : body[0]? = some entry
  params : ∀ i, values (.param i) = (entry.getArguments! ctx.raw)[i]?
  entryTypes : entry.getArgumentTypes! ctx.raw = f.header.params.toArray.map (lowerType ·.ty)
  block : ∀ (i : Nat) src, f.blocks[i]? = some src → ∃ b ops, body[i]? = some b ∧
    b.OpChain ctx.raw ops.toArray ∧ LowersBlockOps ctx f (body[·]?) values i (blockOffset f i) src ops ∧
    (i = 0 → ∀ inst ∈ src.insts, inst.phiType = none) ∧
    (i ≠ 0 → src.insts.Pairwise (fun earlier later => later.phiType ≠ none → earlier.phiType ≠ none) ∧
      LowersBlockArgs ctx.raw values f i (src.insts.zipIdx (blockOffset f i)) b)

variable {ctx : WfIRContext OpCode}

theorem funcView_iff : OldFuncView ctx f op values ↔ FuncView ctx f op values := by
  constructor
  · rintro ⟨hm, hc, hs, ⟨entry, he, hE⟩, hB⟩
    refine ⟨hm, hc, entry, blockChain_nodup hc, by simpa using hs,
      by simpa using he, ?_, ?_⟩
    · simpa only [List.getElem?_toArray] using hE
    · simpa only [List.getElem?_toArray] using hB
  · rintro ⟨hm, hc, entry, hb⟩
    exact ⟨hm, hc, by simpa using hb.size,
      ⟨entry, by simpa using hb.entryEq, by simpa only [List.getElem?_toArray] using hb.entrySpec⟩,
      by simpa only [List.getElem?_toArray] using hb.blocks⟩

theorem functionShape_iff : OldFunctionShape ctx f body entry values ↔
    ValidResolvedFunction f ∧ FunctionBody ctx f body entry values := by
  constructor
  · intro h
    refine ⟨h.valid, h.nodup, h.size, h.entryEq, ?_, ?_⟩
    · have hi : 0 < f.blocks.size := h.size ▸ (Array.getElem?_eq_some_iff.mp h.entryEq).1
      obtain ⟨src, hs⟩ : ∃ src, f.blocks[0]? = some src :=
        Option.isSome_iff_exists.mp (by simp [hi])
      obtain ⟨b, ops, hb, hc, hcode, hn, _⟩ := h.block 0 src hs
      have he : b = entry := Option.some.inj (hb.symm.trans h.entryEq)
      subst b
      exact ⟨src, hs, h.entryEq, h.entryTypes, h.params, hn rfl, ops,
        by simpa [blockOffset] using hcode, hc⟩
    · intro i b hi hb
      have hsize : i < f.blocks.size := h.size ▸ (Array.getElem?_eq_some_iff.mp hb).1
      obtain ⟨src, hs⟩ : ∃ src, f.blocks[i]? = some src :=
        Option.isSome_iff_exists.mp (by simp [hsize])
      obtain ⟨b', ops, hb', hc, hcode, _, hn⟩ := h.block i src hs
      cases hb.symm.trans hb'
      exact ⟨src, hs, hb, (hn hi).1, (hn hi).2, ops, hcode, hc⟩
  · rintro ⟨hv, hb⟩
    exact ⟨hv, hb.nodup, hb.size, hb.entryEq, hb.params, hb.entryTypes, hb.block⟩

#print axioms funcView_iff
#print axioms functionShape_iff

end Veir.LLVMLowering.FunctionBodyAudit
