import Veir.Parser.LLVMParser
import Veir.Parser.LoweringReverse

/-! Migration audit: shared block-operation relation.
Legacy definitions are copied from parser/simplify@91557d262dc01b21e94d218a2cde0fa65e6ee535.
The shared relation comes from parser/simplify@c83baf1eae8477e07650aa82daa422c81d1f2757.
This file is maintained only on a separate audit branch.

Run `lake build Veir.Parser.LLVMParser Veir.Parser.LoweringReverse`, then
`lake env lean Audit/BlockRelationEquivalence.lean` on this branch.
These equivalences cover all inputs, without relying on admitted theorems. -/
namespace Veir.LLVMLowering
open LLVMParserProp NameResolutionSketch
namespace LegacyBlock
def LowersBlockCode (ctx : WfIRContext OpCode) (f : ResolvedFunction) (blocks : BlockMap)
    (values : ValueMap) (src offset : Nat) (b : ResolvedBlock) (block : BlockPtr) : Prop :=
  ∃ tiles term,
    ResolvesList (LowersResolvedInstTile ctx values) (b.insts.zipIdx offset) tiles ∧
    LowersTerminatorTile ctx f blocks values src b.terminator term ∧
    block.OpChain ctx.raw (tiles.flatten ++ term).toArray

def LowersBlockOps (ctx : WfIRContext OpCode) (f : ResolvedFunction) (body : Array BlockPtr) (values : ValueMap)
    (i : BlockId) (src : ResolvedBlock) (ops : List OperationPtr) : Prop :=
  ∃ instTiles termTile, ResolvesList (LowersResolvedInstTile ctx values) (src.insts.zipIdx (blockOffset f i)) instTiles ∧
    LowersTerminatorTile ctx f (body[·]?) values i src.terminator termTile ∧ ops = instTiles.flatten ++ termTile

def BlockTiles (ctx : WfIRContext OpCode) (f : ResolvedFunction) (blocks : BlockMap) (values : ValueMap)
    (k : Nat) (src : ResolvedBlock) (tiles : List (List OperationPtr)) (term : List OperationPtr) : Prop :=
  f.blocks[k]? = some src ∧ ResolvesList (LowersResolvedInstTile ctx values) (src.insts.zipIdx (blockOffset f k)) tiles ∧
    LowersTerminatorTile ctx f blocks values k src.terminator term

end LegacyBlock

namespace BlockRelationAudit

theorem blockCode_iff : LegacyBlock.LowersBlockCode ctx f blocks values index offset src block ↔
    Sound.LowersBlockCode ctx f blocks values index offset src block := by
  constructor
  · rintro ⟨tiles, term, hi, ht, hc⟩
    exact ⟨_, ⟨tiles, term, hi, ht, rfl⟩, hc⟩
  · rintro ⟨_, ⟨tiles, term, hi, ht, rfl⟩, hc⟩
    exact ⟨tiles, term, hi, ht, hc⟩

theorem reverseBlockOps_iff : LegacyBlock.LowersBlockOps ctx f body values index src ops ↔
    LowersBlockOps ctx f (body[·]?) values index (blockOffset f index) src ops := Iff.rfl

theorem isoBlockTiles_iff :
    (∃ tiles term, LegacyBlock.BlockTiles ctx f blocks values index src tiles term ∧
      ops = tiles.flatten ++ term) ↔
    f.blocks[index]? = some src ∧
      LowersBlockOps ctx f blocks values index (blockOffset f index) src ops := by
  constructor
  · rintro ⟨tiles, term, ⟨hs, hi, ht⟩, he⟩
    exact ⟨hs, tiles, term, hi, ht, he⟩
  · rintro ⟨hs, tiles, term, hi, ht, he⟩
    exact ⟨tiles, term, ⟨hs, hi, ht⟩, he⟩

#print axioms blockCode_iff
#print axioms reverseBlockOps_iff
#print axioms isoBlockTiles_iff
end BlockRelationAudit
end Veir.LLVMLowering
