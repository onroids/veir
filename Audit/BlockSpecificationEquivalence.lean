import Veir.Parser.LLVMParser
import Veir.Parser.LoweringReverse

/-! Migration audit: factoring block contents out of entry and phi rules.
Legacy specifications are copied from parser/simplify@c83baf1eae8477e07650aa82daa422c81d1f2757.
The new specifications come from parser/simplify@0cdfc4811c965325187711775a534d3770f6e6cd.
Keep this equivalence proof outside the maintained branch.

Run `lake build Veir.Parser.LLVMParser Veir.Parser.LoweringReverse`, then
`lake env lean Audit/BlockSpecificationEquivalence.lean` on this branch.
The equalities cover all inputs and do not depend on admitted theorems. -/
namespace Veir.LLVMLowering
open LLVMParserProp NameResolutionSketch
namespace LegacyBlockSpec
def LowersBlock (ctx : WfIRContext OpCode) (f : ResolvedFunction)
    (blocks : BlockMap) (values : ValueMap)
    (id : BlockId) (dst : BlockPtr) : Prop :=
  let offset := ((f.blocks.toList.take id).map (·.insts.length)).sum
  ∃ src instTiles termTile,
    f.blocks[id]? = some src ∧
    blocks id = some dst ∧
    src.insts.Pairwise (fun earlier later => later.phiType ≠ none → earlier.phiType ≠ none) ∧
    LowersBlockArgs ctx.raw values f id (src.insts.zipIdx offset) dst ∧
    ResolvesList (LowersResolvedInstTile ctx values) (src.insts.zipIdx offset) instTiles ∧
    LowersTerminatorTile ctx f blocks values id src.terminator termTile ∧
    dst.OpChain ctx.raw (instTiles.flatten ++ termTile).toArray

def LowersEntry (ctx : WfIRContext OpCode) (f : ResolvedFunction)
    (blocks : BlockMap) (values : ValueMap) (dst : BlockPtr) : Prop :=
  ∃ src instTiles termTile,
    f.blocks[0]? = some src ∧ blocks 0 = some dst ∧
    dst.getArgumentTypes! ctx.raw = f.header.params.toArray.map (lowerType ·.ty) ∧
    (∀ i, values (.param i) = (dst.getArguments! ctx.raw)[i]?) ∧
    (∀ inst ∈ src.insts, inst.phiType = none) ∧
    ResolvesList (LowersResolvedInstTile ctx values) src.insts.zipIdx instTiles ∧
    LowersTerminatorTile ctx f blocks values 0 src.terminator termTile ∧
    dst.OpChain ctx.raw (instTiles.flatten ++ termTile).toArray

def LowersFunction (ctx : WfIRContext OpCode) (f : ResolvedFunction) (op : OperationPtr) : Prop :=
  ValidResolvedFunction f ∧
  ∃ (region : RegionPtr) (body : Array BlockPtr) (entry : BlockPtr) (values : ValueMap),
    MatchesOp ctx op Llvm.func #[] #[] #[region]
      (LLVMFuncProperties.mk ⟨f.header.name.toUTF8⟩
        { inputs := f.header.params.toArray.map (fun p => (lowerType p.ty).val)
          outputs := #[(lowerType f.header.retType).val] } defaultFuncExtra) ∧
    region.BlockChain ctx.raw body ∧ body.size = f.blocks.size ∧
    body[0]? = some entry ∧ LowersEntry ctx f (fun i => body[i]?) values entry ∧
    ∀ i dst, i ≠ 0 → body[i]? = some dst → LowersBlock ctx f (fun j => body[j]?) values i dst

def LowersModule (ctx : WfIRContext OpCode) (m : ResolvedModule) (root : OperationPtr) : Prop :=
  ∃ (region : RegionPtr) (block : BlockPtr) (funcs : List OperationPtr),
    MatchesOp ctx root Builtin.module #[] #[] #[region] default defaultModuleAttrs ∧
    region.BlockChain ctx.raw #[block] ∧ block.OpChain ctx.raw funcs.toArray ∧
    block.getArgumentTypes! ctx.raw = #[] ∧ ResolvesList (LowersFunction ctx) m.funcs funcs

def ParsesModule (src : String) (ctx : WfIRContext OpCode) (root : OperationPtr) : Prop :=
  ∃ m r, ParsesTo src.toList m ∧ ResolvesModule m r ∧ LowersModule ctx r root

end LegacyBlockSpec
namespace BlockSpecAudit

theorem block_iff : LegacyBlockSpec.LowersBlock ctx f blocks values index dst ↔
    LowersBlock ctx f blocks values index dst := by
  constructor
  · rintro ⟨src, tiles, term, hs, hb, ho, ha, hi, ht, hc⟩
    exact ⟨src, hs, hb, ho, ha, _, ⟨tiles, term, hi, ht, rfl⟩, hc⟩
  · rintro ⟨src, hs, hb, ho, ha, _, ⟨tiles, term, hi, ht, rfl⟩, hc⟩
    exact ⟨src, tiles, term, hs, hb, ho, ha, hi, ht, hc⟩

theorem entry_iff : LegacyBlockSpec.LowersEntry ctx f blocks values dst ↔
    LowersEntry ctx f blocks values dst := by
  constructor
  · rintro ⟨src, tiles, term, hs, hb, ha, hp, hn, hi, ht, hc⟩
    exact ⟨src, hs, hb, ha, hp, hn, _, ⟨tiles, term, hi, ht, rfl⟩, hc⟩
  · rintro ⟨src, hs, hb, ha, hp, hn, _, ⟨tiles, term, hi, ht, rfl⟩, hc⟩
    exact ⟨src, tiles, term, hs, hb, ha, hp, hn, hi, ht, hc⟩

@[simp] theorem block_eq : LegacyBlockSpec.LowersBlock = LowersBlock := by
  funext ctx f blocks values index dst
  exact propext block_iff

@[simp] theorem entry_eq : LegacyBlockSpec.LowersEntry = LowersEntry := by
  funext ctx f blocks values dst
  exact propext entry_iff

@[simp] theorem function_eq : LegacyBlockSpec.LowersFunction = LowersFunction := by
  funext ctx f op
  simp only [LegacyBlockSpec.LowersFunction, LowersFunction, block_eq, entry_eq]

@[simp] theorem module_eq : LegacyBlockSpec.LowersModule = LowersModule := by
  funext ctx m root
  simp only [LegacyBlockSpec.LowersModule, LowersModule, function_eq]

theorem parsesModule_eq : LegacyBlockSpec.ParsesModule = LLVMParser.ParsesModule := by
  funext src ctx root
  simp only [LegacyBlockSpec.ParsesModule, LLVMParser.ParsesModule, module_eq]

#print axioms block_iff
#print axioms entry_iff
#print axioms function_eq
#print axioms module_eq
#print axioms parsesModule_eq
end BlockSpecAudit
end Veir.LLVMLowering
