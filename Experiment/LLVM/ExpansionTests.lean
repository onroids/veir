import Experiment.LLVM.Expansion

/-! Exact structural/location equations using shared leaf/property constructors.
They do not independently verify every property/default, invoke a materializer,
printer, the admitted graph round-trip theorem, or native_decide. -/

namespace Veir.SkeletonPrototype.LLVMExpansion.Tests

open LLVMParserProp NameResolutionSketch
open LLVMLowering (lowerType)

def result (path : OpPath) (block operation : Nat) : ValueRef :=
  .result ((bodyBlock path block).child operation) 0

def argument (path : OpPath) (block index : Nat) : ValueRef :=
  .argument (bodyBlock path block) index

def constantSource : ResolvedFunction :=
  ⟨⟨.int 32, "answer", []⟩, #[⟨[], .ret (.intConst 42)⟩]⟩

def constantTree (path : OpPath) : Op :=
  functionOp constantSource.header [⟨#[], [constant (.int 32) 42,
    leaf .return () #[] #[result path 0 0]]⟩]

def identitySource : ResolvedFunction :=
  ⟨⟨.int 32, "identity", [⟨.int 32, "x"⟩]⟩, #[⟨[], .ret (.ref (.param 0))⟩]⟩

def identityTree (path : OpPath) : Op :=
  functionOp identitySource.header [⟨#[lowerType (.int 32)],
    [leaf .return () #[] #[argument path 0 0]]⟩]

theorem constant_expected : expandFunction [] constantSource = .ok (constantTree []) := by cbv
theorem identity_expected : expandFunction [] identitySource = .ok (identityTree []) := by cbv

/-- Distinct absolute function paths within one module; exact default properties/attributes. -/
theorem module_expected : expandModule ⟨[constantSource, identitySource]⟩ =
    .ok (moduleOp [constantTree [⟨0, 0, 0⟩], identityTree [⟨0, 0, 1⟩]]) := by cbv

def loopSource : ResolvedFunction :=
  ⟨⟨.int 32, "loop", []⟩, #[
    ⟨[], .br 1⟩,
    ⟨[.phi (.int 32) [(0, .intConst 0), (1, .ref (.inst 1))],
      .bin (.bin .xor (.int 32) (.ref (.inst 0)) (.intConst 1))], .br 1⟩]⟩

def loopTree (path : OpPath) : Op :=
  functionOp loopSource.header [
    ⟨#[], [constant (.int 32) 0,
      leaf .br { loop_annotation := none } #[] #[result path 0 0] #[bodyBlock path 1]]⟩,
    ⟨#[lowerType (.int 32)], [constant (.int 32) 1,
      leaf .xor () #[lowerType (.int 32)] #[argument path 1 0, result path 1 0],
      leaf .br { loop_annotation := none } #[] #[result path 1 1] #[bodyBlock path 1]]⟩]

theorem loop_definitions : definitionLocations [] loopSource =
    #[argument [] 1 0, result [] 1 1] := by cbv

theorem loop_expected : expandFunction [] loopSource = .ok (loopTree []) := by cbv

/-- Definition IDs span blocks, while operation and phi-argument positions remain local. -/
def crossBlockSource : ResolvedFunction :=
  ⟨loopSource.header, #[
    ⟨[.bin (.bin .xor (.int 32) (.intConst 2) (.intConst 3))], .br 1⟩,
    ⟨[.phi (.int 32) [(0, .ref (.inst 0)), (1, .ref (.inst 2))],
      .bin (.bin .xor (.int 32) (.ref (.inst 1)) (.intConst 1))], .br 1⟩]⟩

theorem cross_block_definitions : definitionLocations [] crossBlockSource =
    #[result [] 0 2, argument [] 1 0, result [] 1 1] := by cbv

theorem cross_block_entry_edge : (expandFunction [] crossBlockSource).map
    (fun op => (op.at [⟨0, 0, 3⟩]).map (·.label.operands)) =
    .ok (some #[result [] 0 2]) := by cbv

theorem cross_block_backedge : (expandFunction [] crossBlockSource).map
    (fun op => (op.at [⟨0, 1, 2⟩]).map (·.label.operands)) =
    .ok (some #[result [] 1 1]) := by cbv

/-- A binary operand may refer to a later binary definition in the same block. -/
def forwardSource : ResolvedFunction :=
  ⟨⟨.int 32, "forward", []⟩, #[⟨[
    .bin (.bin .xor (.int 32) (.ref (.inst 1)) (.intConst 3)),
    .bin (.bin .and (.int 32) (.intConst 4) (.intConst 5))], .ret (.ref (.inst 0))⟩]⟩

def forwardTree (path : OpPath) : Op :=
  functionOp forwardSource.header [⟨#[], [
    constant (.int 32) 3,
    leaf .xor () #[lowerType (.int 32)] #[result path 0 4, result path 0 0],
    constant (.int 32) 4, constant (.int 32) 5,
    leaf .and () #[lowerType (.int 32)] #[result path 0 2, result path 0 3],
    leaf .return () #[] #[result path 0 1]]⟩]

theorem forward_definitions : definitionLocations [] forwardSource =
    #[result [] 0 1, result [] 0 4] := by cbv

theorem forward_expected : expandFunction [] forwardSource = .ok (forwardTree []) := by cbv

def duplicateSource : ResolvedFunction :=
  ⟨⟨.int 32, "duplicate", []⟩, #[
    ⟨[], .condBr (.intConst 1) 1 1⟩,
    ⟨[.phi (.int 32) [(0, .intConst 5), (0, .intConst 5)]], .ret (.ref (.inst 0))⟩]⟩

def duplicateTree (path : OpPath) : Op :=
  functionOp duplicateSource.header [
    ⟨#[], [constant (.int 1) 1, constant (.int 32) 5, constant (.int 32) 5,
      leaf .cond_br {
        branch_weights := ⟨.signless 32, #[]⟩
        loop_annotation := none
        operandSegmentSizes := ⟨.signless 32, #[1, 1, 1]⟩ }
        #[] #[result path 0 0, result path 0 1, result path 0 2]
        #[bodyBlock path 1, bodyBlock path 1]]⟩,
    ⟨#[lowerType (.int 32)], [leaf .return () #[] #[argument path 1 0]]⟩]

theorem duplicate_definitions : definitionLocations [] duplicateSource = #[argument [] 1 0] := by cbv

/-- Two equal edge inputs still produce distinct constant operations in edge order. -/
theorem duplicate_expected : expandFunction [] duplicateSource = .ok (duplicateTree []) := by cbv

def unreachableSource : ResolvedFunction :=
  ⟨⟨.int 32, "unreachable", []⟩,
    #[⟨[], .ret (.intConst 7)⟩, ⟨[], .ret (.intConst 8)⟩]⟩

theorem unreachable_preserved : expandFunction [] unreachableSource = .ok
    (functionOp unreachableSource.header [
      ⟨#[], [constant (.int 32) 7, leaf .return () #[] #[result [] 0 0]]⟩,
      ⟨#[], [constant (.int 32) 8, leaf .return () #[] #[result [] 1 0]]⟩]) := by cbv

/-- The current lowering does not impose binary/return reference-type matching. -/
def permissiveSource : ResolvedFunction :=
  ⟨⟨.int 16, "permissive", [⟨.int 64, "x"⟩]⟩, #[⟨[
    .bin (.bin .or (.int 32) (.ref (.param 0)) (.intConst 1))], .ret (.ref (.inst 0))⟩]⟩

theorem permissive_types_preserved : expandFunction [] permissiveSource = .ok
    (functionOp permissiveSource.header [⟨#[lowerType (.int 64)], [constant (.int 32) 1,
      leaf .or { disjoint := false } #[lowerType (.int 32)] #[argument [] 0 0, result [] 0 0],
      leaf .return () #[] #[result [] 0 1]]⟩]) := by cbv

theorem no_entry_rejected : expandFunction [] ⟨constantSource.header, #[]⟩ =
    .error "function has no entry block" := by cbv

theorem entry_phi_rejected : expandFunction []
    ⟨constantSource.header, #[⟨[.phi (.int 32) []], .ret (.intConst 0)⟩]⟩ =
    .error "phi in entry block" := by cbv

theorem wrong_condition_type_rejected : expandFunction []
    ⟨identitySource.header, #[⟨[], .condBr (.ref (.param 0)) 1 1⟩,
      ⟨[], .ret (.intConst 0)⟩]⟩ = .error "branch condition must be i1" := by cbv

theorem wrong_phi_type_rejected : expandFunction []
    ⟨identitySource.header, #[⟨[], .br 1⟩,
      ⟨[.phi (.int 8) [(0, .ref (.param 0))]], .ret (.intConst 0)⟩]⟩ =
    .error "phi incoming value has the wrong type" := by cbv

/-- Equal after i8 normalization, but rejected by the existing raw phi-agreement check. -/
theorem raw_phi_disagreement_rejected : expandFunction []
    ⟨⟨.int 8, "raw", []⟩, #[⟨[], .condBr (.intConst 1) 1 1⟩,
      ⟨[.phi (.int 8) [(0, .intConst 0), (0, .intConst 256)]], .ret (.ref (.inst 0))⟩]⟩ =
    .error "phi has different values for edges from the same predecessor" := by cbv

#print axioms module_expected
#print axioms loop_definitions
#print axioms loop_expected
#print axioms cross_block_definitions
#print axioms cross_block_entry_edge
#print axioms cross_block_backedge
#print axioms forward_definitions
#print axioms forward_expected
#print axioms duplicate_expected
#print axioms unreachable_preserved
#print axioms permissive_types_preserved
#print axioms wrong_condition_type_rejected
#print axioms wrong_phi_type_rejected
#print axioms raw_phi_disagreement_rejected

end Veir.SkeletonPrototype.LLVMExpansion.Tests
