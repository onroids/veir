import Experiment.Skeleton.Builder.Build
namespace Veir.SkeletonPrototype.Builder.Tests
instance : IsOpCode Unit where
  fromName _ := some (); name _ := "test.node".toUTF8; propertiesOf _ := Unit
  fromAttrDict _ _ := .ok (); toAttrDict _ _ := ∅
  propertiesHash := inferInstance
  propertiesDefault := inferInstance
  propertiesRepr := inferInstance
  propertiesDecideEq := inferInstance
def node (vs : Array ValueRef := #[]) (bs : Array BlockPath := #[])
    (rs : List (Region (Operation Unit)) := []) : Operation Unit :=
  .mk ⟨(), (), .empty, #[TypeAttr.of IntegerType (.signless 32)], vs, bs⟩ rs
def a : OpPath := [⟨0, 0, 0⟩, ⟨0, 0, 0⟩]
def b : OpPath := [⟨0, 0, 1⟩, ⟨0, 0, 0⟩]
def target : BlockPath := ⟨⟨[⟨0, 0, 1⟩], 0⟩, 0⟩
def nest (child : Operation Unit) := node #[] #[] [⟨[⟨#[], [child]⟩]⟩]
/-- Cross-subtree SSA cycle, forward duplicate uses, repeated CFG edge,
an outer capture, and both an empty block and an empty region. -/
def source := node #[] #[] [⟨[⟨#[], [
  nest (node #[.result b 0, .result b 0] #[target, target]),
  nest (node #[.result a 0, .result [] 0]) ]⟩, ⟨#[], []⟩]⟩, ⟨[]⟩]
def ctx := ofSkeleton source
#guard (index source).operations == [[], [⟨0,0,0⟩], a, [⟨0,0,1⟩], b]
#guard ctx.operations.size == 5 && ctx.regions.size == 4 && ctx.blocks.size == 4 && ctx.nextID == 13
#guard (ctx.operations[OperationPtr.mk 2]!.operands.map (·.value)) ==
  #[.opResult ⟨⟨4⟩,0⟩, .opResult ⟨⟨4⟩,0⟩]
#guard (ctx.operations[OperationPtr.mk 2]!.operands.map (·.nextUse)) == #[some ⟨⟨2⟩,1⟩, none]
#guard (ctx.operations[OperationPtr.mk 2]!.operands.map (·.back)) ==
  #[.valueFirstUse (.opResult ⟨⟨4⟩,0⟩), .operandNextUse ⟨⟨2⟩,0⟩]
#guard (ctx.operations[OperationPtr.mk 4]!.operands.map (·.value)) ==
  #[.opResult ⟨⟨2⟩,0⟩, .opResult ⟨⟨0⟩,0⟩]
#guard (ctx.operations[OperationPtr.mk 2]!.blockOperands.map (·.nextUse)) == #[some ⟨⟨2⟩,1⟩, none]
#guard ctx.blocks[BlockPtr.mk 12]!.firstUse == some ⟨⟨2⟩,0⟩
#guard ctx.regions[RegionPtr.mk 6]!.firstBlock == none && ctx.regions[RegionPtr.mk 6]!.lastBlock == none
#guard ctx.blocks[BlockPtr.mk 10]!.firstOp == none && ctx.blocks[BlockPtr.mk 10]!.lastOp == none

theorem source_bounds : ReferencesInBounds source := by
  intro path op hp
  have hm := (index_operations source path).mpr (by simp [hp])
  have he : (index source).operations = [[], [⟨0,0,0⟩], a, [⟨0,0,1⟩], b] := by cbv
  rw [he] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;>
    simp [source, nest, node, a, b, Operation.at, Operation.regions] at hp <;> subst op <;>
    simp [source, nest, node, a, b, target, Operation.at, Operation.regions, Operation.label,
      Operation.valueType, Operation.blockAt, Operation.regionAt]

def certified := build source source_bounds
example : certified.1.raw.WellFormed := certified.1.wellFormed
example : Represents certified.1 certified.2 source := build_spec source source_bounds
#guard certified.1.raw.nextID == 13 && certified.1.raw.operations.size == 5
#guard certified.1.raw.operations[OperationPtr.mk 2]!.operands.map (·.value) ==
  #[.opResult ⟨⟨4⟩,0⟩, .opResult ⟨⟨4⟩,0⟩]
#guard certified.1.raw.regions[RegionPtr.mk 6]!.firstBlock == none &&
  certified.1.raw.blocks[BlockPtr.mk 10]!.firstOp == none
#print axioms source_bounds

end Veir.SkeletonPrototype.Builder.Tests
