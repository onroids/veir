import Experiment.Skeleton.Builder.UseBounds

namespace Veir.SkeletonPrototype.Builder
variable {Code : Type} [IsOpCode Code] {s : Operation Code}

theorem list_maybe_bound {α β} (xs : List α) (P : α → β → Prop) (ctx : β)
    (h : ∀ x ∈ xs, P x ctx) (i : Nat) : (xs[i]?).maybe P ctx := by
  rw [Option.maybe_def]; exact fun _ he => h _ (List.mem_of_getElem? he)

theorem operation_link_bounds (hp : s.at path = some op) :
    let ptr := (index s).placement.operation path
    (ptr.getParent! (ofSkeleton s)).maybe BlockPtr.InBounds (ofSkeleton s) ∧
    (ptr.getPrevOp! (ofSkeleton s)).maybe OperationPtr.InBounds (ofSkeleton s) ∧
    (ptr.getNextOp! (ofSkeleton s)).maybe OperationPtr.InBounds (ofSkeleton s) := by
  rcases path_cases path with rfl | ⟨b, i, rfl⟩
  · have he := operation_links_raw (ofSkeleton s) ((index s).placement.operation [])
    rw [operation_read! s (by simp [Operation.at])] at he
    simp [rawOperation, ownerBlock, before] at he
    simp [he.1, he.2.1, he.2.2, Option.maybe_def]
  · rw [child_lookup] at hp
    obtain ⟨block, hb, hi⟩ := Option.bind_eq_some_iff.mp hp
    have he := child_operation_links hb (List.getElem?_eq_some_iff.mp hi).choose
    simp only [Prod.mk.injEq] at he
    dsimp only; rw [he.1, he.2.1, he.2.2]
    have hm := list_maybe_bound (operationChildren s b) OperationPtr.InBounds (ofSkeleton s)
      (fun _ h => operationChildren_inBounds hb h)
    refine ⟨?_, ?_, hm _⟩
    · simpa [Option.maybe_def] using block_inBounds s (by simp [hb])
    · unfold before; split; simp [Option.maybe_def]; exact hm _

theorem block_link_bounds (hp : s.blockAt b = some block) :
    let ptr := (index s).placement.block b
    (ptr.getParent! (ofSkeleton s)).maybe RegionPtr.InBounds (ofSkeleton s) ∧
    (ptr.getPrevBlock! (ofSkeleton s)).maybe BlockPtr.InBounds (ofSkeleton s) ∧
    (ptr.getNextBlock! (ofSkeleton s)).maybe BlockPtr.InBounds (ofSkeleton s) := by
  obtain ⟨region, hr, hi⟩ := block_source_parent hp
  have he := child_block_links hr (List.getElem?_eq_some_iff.mp hi).choose
  simp only [Prod.mk.injEq] at he
  dsimp only; rw [he.1, he.2.1, he.2.2]
  have hm := list_maybe_bound (blockChildren s b.region) BlockPtr.InBounds (ofSkeleton s)
    (fun _ h => blockChildren_inBounds hr h)
  refine ⟨?_, ?_, hm _⟩
  · simpa [Option.maybe_def] using region_inBounds s (by simp [hr])
  · unfold before; split; simp [Option.maybe_def]; exact hm _

theorem regions_eq (hp : s.at path = some op) :
    ((index s).placement.operation path).getRegions! (ofSkeleton s) =
      (List.range op.regions.length).toArray.map (fun i => (index s).placement.region ⟨path, i⟩) :=
  (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (operation_metadata hp)).2).2).2

theorem region_mem_bound (hp : s.at path = some op)
    (h : r ∈ ((index s).placement.operation path).getRegions! (ofSkeleton s)) : r.InBounds (ofSkeleton s) := by
  rw [regions_eq hp] at h
  obtain ⟨i, hi, rfl⟩ := (by simpa using h : ∃ i, i < op.regions.length ∧ (index s).placement.region ⟨path,i⟩ = r)
  exact region_inBounds s (by simp [Operation.regionAt, hp, hi])

theorem operation_fields (hs : ReferencesInBounds s) (hp : s.at path = some op) :
    Veir.Operation.FieldsInBounds ((index s).placement.operation path) (ofSkeleton s) (operation_inBounds s (by simp [hp])) := by
  have links := operation_link_bounds hp
  refine ⟨?_, links.2.1, links.2.2, links.1, fun _ h _ => successor_fields hs h,
    fun _ hi => region_mem_bound hp (OperationPtr.getRegions!.mem_getRegion! hi), fun _ h _ => operand_fields hs h⟩
  intro res hr _
  refine ⟨value_first_bound (v := .opResult res) ((ValuePtr.inBounds_opResult _ _).mpr hr), ?_⟩
  rw [(result_metadata s hr).1]; exact (OpResultPtr.inBounds_def.mp hr).1

theorem block_fields (hp : s.blockAt b = some block) :
    Veir.Block.FieldsInBounds ((index s).placement.block b) (ofSkeleton s) (block_inBounds s (by simp [hp])) := by
  have d := operation_chain hp
  have links := block_link_bounds hp
  refine ⟨block_first_bound d.blockInBounds, links.2.1, links.2.2, links.1, ?_, ?_, ?_⟩
  · rw [d.first, Option.maybe_def]; exact fun _ h => d.arrayInBounds (Array.mem_of_getElem? h)
  · rw [d.last, Option.maybe_def]; exact fun _ h => d.arrayInBounds (Array.mem_of_getElem? h)
  · intro arg ha _
    refine ⟨value_first_bound (v := .blockArgument arg) ((ValuePtr.inBounds_blockArg _ _).mpr ha), ?_⟩
    rw [(argument_metadata s ha).1]; exact (BlockArgumentPtr.inBounds_def.mp ha).1

theorem region_fields (hp : s.regionAt r = some region) :
    ((index s).placement.region r).FieldsInBounds (ofSkeleton s) := by
  have d := block_chain hp
  refine ⟨?_, ?_, ?_⟩
  · intro _ h; exact d.arrayInBounds (Array.mem_of_getElem? (d.first.symm.trans h))
  · intro _ h; exact d.arrayInBounds (Array.mem_of_getElem? (d.last.symm.trans h))
  · intro parent h
    rw [region_parent s (by simp [hp])] at h
    cases Option.some.inj h
    exact operation_inBounds s (by obtain ⟨_, ho, _⟩ := region_source_parent hp; simp [ho])

theorem fields_inBounds (hs : ReferencesInBounds s) : (ofSkeleton s).FieldsInBounds where
  operations_inBounds ptr h := by obtain ⟨path, op, hp, rfl⟩ := operation_cases s h; exact operation_fields hs hp
  blocks_inBounds ptr h := by obtain ⟨path, b, hp, rfl⟩ := block_cases s h; exact block_fields hp
  regions_inBounds ptr h := by obtain ⟨path, r, hp, rfl⟩ := region_cases s h; exact region_fields hp

end Veir.SkeletonPrototype.Builder
