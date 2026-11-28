import Experiment.LLVM.Atoms

namespace Veir.LLVMFrontend.Fixtures

open LLVMParserProp NameResolutionSketch LLVMSource SkeletonPrototype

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

def crossBlockSource : ResolvedFunction :=
  ⟨loopSource.header, #[
    ⟨[.bin (.bin .xor (.int 32) (.intConst 2) (.intConst 3))], .br 1⟩,
    ⟨[.phi (.int 32) [(0, .ref (.inst 0)), (1, .ref (.inst 2))],
      .bin (.bin .xor (.int 32) (.ref (.inst 1)) (.intConst 1))], .br 1⟩]⟩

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

def unreachableSource : ResolvedFunction :=
  ⟨⟨.int 32, "unreachable", []⟩,
    #[⟨[], .ret (.intConst 7)⟩, ⟨[], .ret (.intConst 8)⟩]⟩

def permissiveSource : ResolvedFunction :=
  ⟨⟨.int 16, "permissive", [⟨.int 64, "x"⟩]⟩, #[⟨[
    .bin (.bin .or (.int 32) (.ref (.param 0)) (.intConst 1))], .ret (.ref (.inst 0))⟩]⟩

end Veir.LLVMFrontend.Fixtures
