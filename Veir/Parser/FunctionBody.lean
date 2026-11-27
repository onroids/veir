import Veir.Parser.LoweringUnique

/-! Shared observations of a lowered function body.

The entry block and the remaining blocks have different argument rules, but share
one operation relation. `FunctionBody` packages the original lowering clauses;
its methods expose either clause or read any block uniformly. Reverse lowering
and graph isomorphism use this same interface.
-/

namespace Veir.LLVMLowering

open LLVMParserProp NameResolutionSketch Unique

variable {ctx : WfIRContext OpCode}

theorem blockChain_nodup {c : IRContext OpCode} (h : RegionPtr.BlockChain r c bs) :
    bs.toList.Nodup := by
  exact List.nodup_iff_eq_of_getElem_eq.mpr fun i j hi hj he =>
    Classical.byContradiction fun hne => RegionPtr.BlockChain_array_injective h i j
      (by simpa using hi) (by simpa using hj) hne (by simpa using he)

/-- The body clauses of `LowersFunction`, with distinct blocks supplied by its region chain. -/
structure FunctionBody (ctx : WfIRContext OpCode) (f : ResolvedFunction)
    (body : Array BlockPtr) (entry : BlockPtr) (values : ValueMap) : Prop where
  nodup : body.toList.Nodup
  size : body.size = f.blocks.size
  entryEq : body[0]? = some entry
  entrySpec : LowersEntry ctx f (body[·]?) values entry
  blocks : ∀ i dst, i ≠ 0 → body[i]? = some dst → LowersBlock ctx f (body[·]?) values i dst

theorem LowersFunction.body (h : LowersFunction ctx f op) :
    ∃ region body entry values,
      MatchesOp ctx op Llvm.func #[] #[] #[region]
        (LLVMFuncProperties.mk ⟨f.header.name.toUTF8⟩
          { inputs := f.header.params.toArray.map (fun p => (lowerType p.ty).val)
            outputs := #[(lowerType f.header.retType).val] } defaultFuncExtra) ∧
      region.BlockChain ctx.raw body ∧ FunctionBody ctx f body entry values := by
  obtain ⟨_, region, body, entry, values, hm, hc, hs, he, hE, hB⟩ := h
  exact ⟨region, body, entry, values, hm, hc, blockChain_nodup hc, hs, he, hE, hB⟩

theorem FunctionBody.params (h : FunctionBody ctx f body entry values) :
    ∀ i, values (.param i) = (entry.getArguments! ctx.raw)[i]? :=
  h.entrySpec.choose_spec.2.2.2.1

theorem FunctionBody.entryTypes (h : FunctionBody ctx f body entry values) :
    entry.getArgumentTypes! ctx.raw = f.header.params.toArray.map (lowerType ·.ty) :=
  h.entrySpec.choose_spec.2.2.1

theorem FunctionBody.blockTypes (h : FunctionBody ctx f body entry values)
    (hi : i ≠ 0) (hb : body[i]? = some b) (hs : f.blocks[i]? = some src) :
    b.getArgumentTypes! ctx.raw =
      ((src.insts.zipIdx (blockOffset f i)).filterMap (·.1.phiType.map lowerType)).toArray := by
  obtain ⟨_, hs', _, _, ha, _⟩ := h.blocks i b hi hb
  cases hs.symm.trans hs'
  exact blockArgs_types ha

/-- Read a block's operations directly from the graph, regardless of its argument rules. -/
theorem FunctionBody.code (h : FunctionBody ctx f body entry values) (hb : body[k]? = some b) :
    ∃ src, f.blocks[k]? = some src ∧
      LowersBlockOps ctx f (body[·]?) values k (blockOffset f k) src (opsOf ctx b) ∧
      b.OpChain ctx.raw (opsOf ctx b).toArray := by
  obtain ⟨src, hs, ops, hcode, hc⟩ := blockCode_of h.entrySpec h.blocks hb
  have he : opsOf ctx b = ops := by simpa using opsOf_eq hc
  exact ⟨src, hs, he ▸ hcode, he ▸ hc⟩

/-- A source-indexed view, including the argument rules needed by reverse lowering. -/
theorem FunctionBody.block (h : FunctionBody ctx f body entry values)
    (i : Nat) (src : ResolvedBlock) (hsrc : f.blocks[i]? = some src) :
    ∃ b ops, body[i]? = some b ∧ b.OpChain ctx.raw ops.toArray ∧
      LowersBlockOps ctx f (body[·]?) values i (blockOffset f i) src ops ∧
      (i = 0 → ∀ inst ∈ src.insts, inst.phiType = none) ∧
      (i ≠ 0 → src.insts.Pairwise (fun earlier later => later.phiType ≠ none → earlier.phiType ≠ none) ∧
        LowersBlockArgs ctx.raw values f i (src.insts.zipIdx (blockOffset f i)) b) := by
  by_cases hi : i = 0
  · subst i
    obtain ⟨src₀, hs₀, hb₀, _, _, hnp, ops, hcode, ho⟩ := h.entrySpec
    cases hs₀.symm.trans hsrc
    exact ⟨entry, ops, hb₀, ho, by simpa [blockOffset] using hcode,
      fun _ => hnp, fun h => absurd rfl h⟩
  · obtain ⟨b, hb⟩ : ∃ b, body[i]? = some b := Option.isSome_iff_exists.mp
      (by simp [h.size, (Array.getElem?_eq_some_iff.mp hsrc).1])
    obtain ⟨src', hs', _, hp, ha, ops, hcode, ho⟩ := h.blocks i b hi hb
    cases hs'.symm.trans hsrc
    exact ⟨b, ops, hb, ho, hcode, fun h => absurd h hi, fun _ => ⟨hp, ha⟩⟩

theorem FunctionBody.ne_entry {i : Nat} (hS : FunctionBody ctx f body entry values) (hi : i ≠ 0)
    (hb : body[i]? = some b) : b ≠ entry := by
  rintro rfl
  have := List.nodup_iff_eq_of_getElem_eq.mp hS.nodup i 0 (by simpa using (Array.getElem?_eq_some_iff.mp hb).1)
    (by simpa using (Array.getElem?_eq_some_iff.mp hS.entryEq).1)
    (by simp [(Array.getElem?_eq_some_iff.mp hb).2, (Array.getElem?_eq_some_iff.mp hS.entryEq).2])
  exact hi this

theorem FunctionBody.chain (h : FunctionBody ctx f body entry values) (hb : b ∈ body.toList) :
    b.OpChain ctx.raw (opsOf ctx b).toArray := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hb
  exact (h.code (by simpa using hi)).choose_spec.2.2

theorem FunctionBody.index (hS : FunctionBody ctx f body entry values) (hb : b ∈ body.toList) :
    ∃ (i : Nat) (src : ResolvedBlock), body[i]? = some b ∧ f.blocks[i]? = some src ∧
      ∀ (j : Nat), body[j]? = some b → j = i := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hb
  have hl : i < body.size := by simpa using (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨src, hsrc⟩ : ∃ src, f.blocks[i]? = some src :=
    Option.isSome_iff_exists.mp (by simp [← hS.size, hl])
  refine ⟨i, src, by simpa using hi, hsrc, fun j hj => ?_⟩
  exact ((hS.nodup.getElem?_inj (by simpa using hl)).mp (by rw [hi]; simpa using hj.symm)).symm

end Veir.LLVMLowering
