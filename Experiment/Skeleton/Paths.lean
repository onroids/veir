import Experiment.Skeleton.Schema

/-! Pure prefix observations shared with the generic skeleton's path API.
No arena, mutation, parser, or successful-execution premise occurs here. -/

namespace Veir.SkeletonPrototype

def BlockPath.prefixed (pre : OpPath) (block : BlockPath) : BlockPath :=
  ⟨⟨pre ++ block.region.owner, block.region.index⟩, block.index⟩

def ValueRef.prefixed (pre : OpPath) : ValueRef → ValueRef
  | .argument block index => .argument (block.prefixed pre) index
  | .result operation index => .result (pre ++ operation) index

@[simp] theorem BlockPath.prefixed_nil (block : BlockPath) : block.prefixed [] = block := by
  cases block; rfl

@[simp] theorem ValueRef.prefixed_nil (value : ValueRef) : value.prefixed [] = value := by
  cases value <;> simp [ValueRef.prefixed]

theorem BlockPath.prefixed_child (pre : OpPath) (block : BlockPath) (i : Nat) :
    (block.prefixed pre).child i = pre ++ block.child i := by
  simp [BlockPath.prefixed, BlockPath.child, List.append_assoc]

variable {Code : Type} [IsOpCode Code]

theorem Operation.at_append (s : Operation Code) (pre post : OpPath) :
    s.at (pre ++ post) = (s.at pre).bind (fun op => op.at post) := by
  induction pre generalizing s with
  | nil => rfl
  | cons step pre ih => simp [Operation.at, ih, Option.bind_assoc]

theorem Operation.regionAt_prefixed (s : Operation Code) (pre : OpPath) (path : RegionPath) :
    s.regionAt ⟨pre ++ path.owner, path.index⟩ =
      (s.at pre).bind (fun op => op.regionAt path) := by
  simp [Operation.regionAt, Operation.at_append, Option.bind_assoc]

theorem Operation.blockAt_prefixed (s : Operation Code) (pre : OpPath) (path : BlockPath) :
    s.blockAt ⟨⟨pre ++ path.region.owner, path.region.index⟩, path.index⟩ =
      (s.at pre).bind (fun op => op.blockAt path) := by
  simp [Operation.blockAt, Operation.regionAt_prefixed, Option.bind_assoc]

theorem Operation.valueType_prefixed (root : Operation Code) (pre : OpPath) (value : ValueRef) :
    root.valueType (value.prefixed pre) =
      (root.at pre).bind (fun subtree => subtree.valueType value) := by
  cases value <;>
    simp [ValueRef.prefixed, BlockPath.prefixed, Operation.valueType,
      Operation.blockAt_prefixed, Operation.at_append, Option.bind_assoc]

/-- The tree is observed relative to its own root, while its operands and
successors carry absolute references with this prefix. This does not impose
closed-root ReferencesInBounds on a nested tree with nonempty absolute paths. -/
def RelativeReferencesInBounds (tree : Operation Code) (pre : OpPath) : Prop :=
  ∀ path op, tree.at path = some op →
    (∀ value ∈ op.label.operands,
      ∃ localValue, value = localValue.prefixed pre ∧ (tree.valueType localValue).isSome) ∧
    (∀ block ∈ op.label.successors,
      ∃ localBlock, block = localBlock.prefixed pre ∧ (tree.blockAt localBlock).isSome)

theorem relativeReferencesInBounds_nil (tree : Operation Code) :
    RelativeReferencesInBounds tree [] ↔ ReferencesInBounds tree := by
  simp [RelativeReferencesInBounds, ReferencesInBounds]

/-- Relative observations become absolute when the tree occupies its stated prefix. -/
theorem RelativeReferencesInBounds.embed {tree root : Operation Code}
    (h : RelativeReferencesInBounds tree pre) (he : root.at pre = some tree)
    (hp : tree.at path = some op) :
    (∀ value ∈ op.label.operands, (root.valueType value).isSome) ∧
    (∀ block ∈ op.label.successors, (root.blockAt block).isSome) := by
  obtain ⟨hv, hb⟩ := h path op hp
  constructor
  · intro value hm
    obtain ⟨localValue, rfl, ht⟩ := hv value hm
    simpa [Operation.valueType_prefixed, he] using ht
  · intro block hm
    obtain ⟨localBlock, rfl, ht⟩ := hb block hm
    simpa [BlockPath.prefixed, Operation.blockAt_prefixed, he] using ht

/-- A root with relative-safe children is closed when its own references are valid. -/
theorem Operation.referencesInBounds_of_children (root : Operation Code)
    (top : (∀ value ∈ root.label.operands, (root.valueType value).isSome) ∧
      (∀ block ∈ root.label.successors, (root.blockAt block).isSome))
    (children : ∀ step child, root.at [step] = some child →
      RelativeReferencesInBounds child [step]) : ReferencesInBounds root := by
  intro path op hp
  cases path with
  | nil => cases hp; exact top
  | cons step rest =>
    have ha := Operation.at_append root [step] rest
    simp only [List.singleton_append] at ha
    rw [ha] at hp
    obtain ⟨child, hc, hp⟩ := Option.bind_eq_some_iff.mp hp
    exact (children step child hc).embed hc hp

#print axioms Operation.valueType_prefixed
#print axioms RelativeReferencesInBounds.embed
#print axioms Operation.referencesInBounds_of_children

end Veir.SkeletonPrototype
