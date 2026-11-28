import Experiment.Skeleton.Fold

namespace Veir.SkeletonPrototype

variable {Code : Type} [IsOpCode Code]

/-- Allocation establishes this shape before any SSA or CFG references are wired. -/
def eraseReferences : Operation Code → Operation Code :=
  Operation.fold fun label regions =>
    .mk { label with operands := #[], successors := #[] } regions

structure BlockLayout (Child : Type) where
  pointer : BlockPtr
  operations : List Child

structure RegionLayout (Child : Type) where
  pointer : RegionPtr
  blocks : List (BlockLayout Child)

/-- A finite immutable pointer tree returned by allocation, separate from the skeleton. -/
inductive OperationLayout where
  | mk (pointer : OperationPtr) (regions : List (RegionLayout OperationLayout))

def OperationLayout.pointer : OperationLayout → OperationPtr
  | .mk pointer _ => pointer

def OperationLayout.regions : OperationLayout → List (RegionLayout OperationLayout)
  | .mk _ regions => regions

def OperationLayout.at (root : OperationLayout) : OpPath → Option OperationLayout
  | [] => some root
  | step :: rest => do
      let region ← root.regions[step.region]?
      let block ← region.blocks[step.block]?
      let child ← block.operations[step.operation]?
      child.at rest

def OperationLayout.regionAt (root : OperationLayout) (path : RegionPath) :
    Option (RegionLayout OperationLayout) := do
  let owner ← root.at path.owner
  owner.regions[path.index]?

def OperationLayout.blockAt (root : OperationLayout) (path : BlockPath) :
    Option (BlockLayout OperationLayout) := do
  let region ← root.regionAt path.region
  region.blocks[path.index]?

def OperationLayout.value (root : OperationLayout) : ValueRef → Option ValuePtr
  | .argument path index => (fun block => .blockArgument ⟨block.pointer, index⟩) <$> root.blockAt path
  | .result path index => (fun op => .opResult ⟨op.pointer, index⟩) <$> root.at path

end Veir.SkeletonPrototype
