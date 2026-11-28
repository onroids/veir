import Experiment.Skeleton.Builder.ArenaReads
import Experiment.Skeleton.Builder.RawReads

namespace Veir.SkeletonPrototype.Builder
variable {Code : Type} [IsOpCode Code]

theorem operation_read! (s : Operation Code) (h : (s.at path).isSome) :
    (ofSkeleton s).operations[(index s).placement.operation path]! =
    rawOperation s (index s) (indexUses (operandRows s (index s))) (indexUses (successorRows s (index s))) path := by
  rw [Std.HashMap.getElem!_eq_get!_getElem?, operation_read s h]; rfl

theorem block_read! (s : Operation Code) (h : (s.blockAt path).isSome) :
    (ofSkeleton s).blocks[(index s).placement.block path]! =
    rawBlock s (index s) (indexUses (operandRows s (index s))) (indexUses (successorRows s (index s))) path := by
  rw [Std.HashMap.getElem!_eq_get!_getElem?, block_read s h]; rfl

theorem region_read! (s : Operation Code) (h : (s.regionAt path).isSome) :
    (ofSkeleton s).regions[(index s).placement.region path]! = rawRegion s (index s) path := by
  rw [Std.HashMap.getElem!_eq_get!_getElem?, region_read s h]; rfl

theorem operation_inBounds (s : Operation Code) (h : (s.at path).isSome) :
    ((index s).placement.operation path).InBounds (ofSkeleton s) := by
  simp only [OperationPtr.InBounds, Std.HashMap.mem_iff_isSome_getElem?, operation_read s h,
    Option.isSome_some]

theorem block_inBounds (s : Operation Code) (h : (s.blockAt path).isSome) :
    ((index s).placement.block path).InBounds (ofSkeleton s) := by
  simp only [BlockPtr.InBounds, Std.HashMap.mem_iff_isSome_getElem?, block_read s h,
    Option.isSome_some]

theorem region_inBounds (s : Operation Code) (h : (s.regionAt path).isSome) :
    ((index s).placement.region path).InBounds (ofSkeleton s) := by
  simp only [RegionPtr.InBounds, Std.HashMap.mem_iff_isSome_getElem?, region_read s h,
    Option.isSome_some]

theorem value_inBounds (s : Operation Code) (h : (s.valueType ref).isSome) :
    ((index s).placement.value ref).InBounds (ofSkeleton s) := by
  cases ref with
  | result p i =>
    obtain ⟨ty, op, hp, hi⟩ := (by simpa [Operation.valueType, Option.isSome_iff_exists,
      Option.bind_eq_some_iff] using h : ∃ ty op, s.at p = some op ∧ op.label.results[i]? = some ty)
    have hop := operation_inBounds s (path := p) (by simp [hp])
    simp only [Placement.value, ValuePtr.inBounds_opResult]
    apply OperationPtr.getResult_inBounds _ hop i
    rw [← OperationPtr.getNumResults!_eq_getNumResults hop]
    simpa [numResults_raw, operation_read! s (path := p) (by simp [hp]), rawOperation, hp]
      using (Array.getElem?_eq_some_iff.mp hi).choose
  | argument p i =>
    obtain ⟨ty, b, hp, hi⟩ := (by simpa [Operation.valueType, Option.isSome_iff_exists,
      Option.bind_eq_some_iff] using h : ∃ ty b, s.blockAt p = some b ∧ b.arguments[i]? = some ty)
    have hb := block_inBounds s (path := p) (by simp [hp])
    simp only [Placement.value, ValuePtr.inBounds_blockArg]
    apply BlockPtr.getArgument_inBounds _ hb i
    rw [← BlockPtr.getNumArguments!_eq_getNumArguments hb]
    simpa [numArguments_raw, block_read! s (path := p) (by simp [hp]), rawBlock, hp]
      using (Array.getElem?_eq_some_iff.mp hi).choose

/-- Actual semantic reference fields are in bounds, including cyclic captures.
This is not yet the stronger IRContext.FieldsInBounds (which also covers links). -/
theorem reference_fields (s : Operation Code) (h : ReferencesInBounds s)
    (hp : s.at path = some op) :
    (∀ v ∈ ((index s).placement.operation path).getOperands! (ofSkeleton s), v.InBounds (ofSkeleton s)) ∧
    (∀ b ∈ ((index s).placement.operation path).getSuccessors! (ofSkeleton s), b.InBounds (ofSkeleton s)) := by
  have hr := operation_read! s (path := path) (by simp [hp])
  simp only [operands_raw, successors_raw, hr]
  dsimp [rawOperation]
  simp only [hp, Option.getD_some, Array.mem_map, Array.mem_mapIdx]
  constructor
  · intro v hv
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := hv
    exact value_inBounds s ((h path op hp).1 _ (Array.getElem_mem hi))
  · intro b hb
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := hb
    exact block_inBounds s ((h path op hp).2 _ (Array.getElem_mem hi))

/-- Ordered endpoints of the actual arena records. -/
theorem block_endpoints (s : Operation Code) (h : (s.blockAt b).isSome) :
    let p := (index s).placement
    let ops := (children s b).map p.operation
    ((p.block b).getFirstOp! (ofSkeleton s), (p.block b).getLastOp! (ofSkeleton s)) =
      (ops[0]?, ops[ops.length-1]?) := by
  have he := block_links_raw (ofSkeleton s) ((index s).placement.block b)
  rw [block_read! s h] at he
  simpa [rawBlock] using congrArg (fun row => row.2.2.2) he

theorem region_endpoints (s : Operation Code) (h : (s.regionAt r).isSome) :
    let p := (index s).placement
    let bs := (childBlocks s r).map p.block
    ((p.region r).getFirstBlock! (ofSkeleton s), (p.region r).getLastBlock! (ofSkeleton s)) =
      (bs[0]?, bs[bs.length-1]?) := by
  have he := region_links_raw (ofSkeleton s) ((index s).placement.region r)
  rw [region_read! s h] at he
  simpa [rawRegion] using congrArg Prod.snd he

end Veir.SkeletonPrototype.Builder
