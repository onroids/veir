import Experiment.Skeleton.Builder.SourcePaths

namespace Veir.SkeletonPrototype.Builder
variable {Code : Type} [IsOpCode Code] {s : Operation Code}

def operationChildren (s : Operation Code) (b : BlockPath) := (children s b).map (index s).placement.operation
def blockChildren (s : Operation Code) (r : RegionPath) := (childBlocks s r).map (index s).placement.block

theorem child_operation_links (hp : s.blockAt b = some block) (hi : i < block.operations.length) :
    let ptr := (index s).placement.operation (b.child i)
    (ptr.getParent! (ofSkeleton s), ptr.getPrevOp! (ofSkeleton s), ptr.getNextOp! (ofSkeleton s)) =
      (some ((index s).placement.block b), before (operationChildren s b) i, (operationChildren s b)[i+1]?) := by
  have hc : (s.at (b.child i)).isSome := by simp [child_lookup, hp, hi]
  dsimp only
  rw [operation_links_raw, operation_read! s hc]
  simp [rawOperation, owner_child, child_index, operationChildren, before_map]

theorem child_block_links (hp : s.regionAt r = some region) (hi : i < region.blocks.length) :
    let ptr := (index s).placement.block ⟨r, i⟩
    (ptr.getParent! (ofSkeleton s), ptr.getPrevBlock! (ofSkeleton s), ptr.getNextBlock! (ofSkeleton s)) =
      (some ((index s).placement.region r), before (blockChildren s r) i, (blockChildren s r)[i+1]?) := by
  have hc : (s.blockAt ⟨r, i⟩).isSome := by simp [Operation.blockAt, hp, hi]
  have he := block_links_raw (ofSkeleton s) ((index s).placement.block ⟨r, i⟩)
  rw [block_read! s hc] at he
  simpa [rawBlock, blockChildren, before_map] using
    congrArg (fun row => (row.1, row.2.1, row.2.2.1)) he

theorem operation_child_iff (hp : s.blockAt b = some block) {ptr : OperationPtr}
    (hb : ptr.InBounds (ofSkeleton s)) :
    ptr ∈ operationChildren s b ↔ ptr.getParent! (ofSkeleton s) = some ((index s).placement.block b) := by
  have hm : ptr ∈ operationChildren s b ↔
      ∃ i, i < block.operations.length ∧ (index s).placement.operation (b.child i) = ptr := by
    simp [operationChildren, children, hp, List.mem_map]
  rw [hm]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact (Prod.mk.inj (child_operation_links hp hi)).1
  · intro hparent
    obtain ⟨path, op, ho, rfl⟩ := operation_cases s hb
    rw [operation_parent s (by simp [ho])] at hparent
    rcases path_cases path with rfl | ⟨owner, i, rfl⟩
    · simp [ownerBlock] at hparent
    · simp only [owner_child, Option.map_some, Option.some.injEq] at hparent
      rw [child_lookup] at ho
      obtain ⟨source, hs, hi⟩ := Option.bind_eq_some_iff.mp ho
      have he := (placement_injective s).2.2 owner b (by simp [hs]) (by simp [hp]) hparent
      subst owner
      rw [hp] at hs; cases hs
      exact ⟨i, (List.getElem?_eq_some_iff.mp hi).choose, rfl⟩

theorem block_child_iff (hp : s.regionAt r = some region) {ptr : BlockPtr}
    (hb : ptr.InBounds (ofSkeleton s)) :
    ptr ∈ blockChildren s r ↔ ptr.getParent! (ofSkeleton s) = some ((index s).placement.region r) := by
  have hm : ptr ∈ blockChildren s r ↔
      ∃ i, i < region.blocks.length ∧ (index s).placement.block ⟨r, i⟩ = ptr := by
    simp [blockChildren, childBlocks, hp, List.mem_map]
  rw [hm]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact (Prod.mk.inj (child_block_links hp hi)).1
  · intro hparent
    obtain ⟨⟨owner, i⟩, block, ho, rfl⟩ := block_cases s hb
    rw [block_parent s (by simp [ho])] at hparent
    obtain ⟨source, hs, hi⟩ := block_source_parent ho
    have he := (placement_injective s).2.1 owner r (by simp [hs]) (by simp [hp]) (Option.some.inj hparent)
    subst owner
    rw [hp] at hs; cases hs
    exact ⟨i, (List.getElem?_eq_some_iff.mp hi).choose, rfl⟩

theorem operationChildren_inBounds (hp : s.blockAt b = some block)
    (h : ptr ∈ operationChildren s b) : ptr.InBounds (ofSkeleton s) := by
  simp [operationChildren, children, hp, List.mem_map] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact operation_inBounds s (by simp [child_lookup, hp, hi])

theorem blockChildren_inBounds (hp : s.regionAt r = some region)
    (h : ptr ∈ blockChildren s r) : ptr.InBounds (ofSkeleton s) := by
  simp [blockChildren, childBlocks, hp, List.mem_map] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact block_inBounds s (by simp [Operation.blockAt, hp, hi])

theorem operation_chain (hp : s.blockAt b = some block) :
    ((index s).placement.block b).OpChain (ofSkeleton s) (operationChildren s b).toArray := by
  let xs := operationChildren s b
  change ((index s).placement.block b).OpChain (ofSkeleton s) xs.toArray
  have hr : ∀ i (hi : i < xs.length),
      xs[i].getPrevOp! (ofSkeleton s) = before xs i ∧ xs[i].getNextOp! (ofSkeleton s) = xs[i+1]? := by
    intro i hi
    have hib : i < block.operations.length := by simpa [xs, operationChildren, children, hp] using hi
    simpa [xs, operationChildren, children, hp, hib] using
      Prod.mk.inj (Prod.mk.inj (child_operation_links hp hib)).2
  have ends := block_endpoints s (b := b) (by simp [hp])
  refine ⟨block_inBounds s (by simp [hp]), ?_, ?_, ?_, ?_, ?_, (by simpa [xs, operationChildren, blockChildren] using (Prod.mk.inj ends).1),
    ?_, ?_, ?_, ?_⟩
  · intro op ho; exact operationChildren_inBounds hp (by simpa using ho)
  · simp
  · intro op ho; exact (operation_child_iff hp (operationChildren_inBounds hp (by simpa using ho))).mp (by simpa using ho)
  · simp
  · intro op ho he; simpa using (operation_child_iff hp ho).mpr he
  · simpa [xs, operationChildren] using (Prod.mk.inj ends).2
  · intro op ho
    rw [(Prod.mk.inj ends).1] at ho
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp (show xs[0]? = some op from ho)
    subst op
    simpa [before] using (hr 0 hi).1
  · intro i hp hi
    have hi : i < xs.length := by simpa using hi
    simpa [before, Nat.ne_of_gt hp, List.getElem?_eq_getElem (show i-1 < xs.length by omega)] using (hr i hi).1
  · intro i hi; simpa using (hr i hi).2

theorem block_chain (hp : s.regionAt r = some region) :
    ((index s).placement.region r).BlockChain (ofSkeleton s) (blockChildren s r).toArray := by
  let xs := blockChildren s r
  change ((index s).placement.region r).BlockChain (ofSkeleton s) xs.toArray
  have hr : ∀ i (hi : i < xs.length),
      xs[i].getPrevBlock! (ofSkeleton s) = before xs i ∧ xs[i].getNextBlock! (ofSkeleton s) = xs[i+1]? := by
    intro i hi
    have hib : i < region.blocks.length := by simpa [xs, blockChildren, childBlocks, hp] using hi
    simpa [xs, blockChildren, childBlocks, hp, hib] using
      Prod.mk.inj (Prod.mk.inj (child_block_links hp hib)).2
  have ends := region_endpoints s (r := r) (by simp [hp])
  refine ⟨region_inBounds s (by simp [hp]), ?_, ?_, (by simpa [xs, operationChildren, blockChildren] using (Prod.mk.inj ends).1), ?_, ?_, ?_, ?_, ?_⟩
  · intro bl hb; exact blockChildren_inBounds hp (by simpa using hb)
  · intro bl hb; exact (block_child_iff hp (blockChildren_inBounds hp (by simpa using hb))).mp (by simpa using hb)
  · simpa [xs, blockChildren] using (Prod.mk.inj ends).2
  · intro bl hb
    rw [(Prod.mk.inj ends).1] at hb
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp (show xs[0]? = some bl from hb)
    subst bl
    simpa [before] using (hr 0 hi).1
  · intro i hp hi
    have hi : i < xs.length := by simpa using hi
    simpa [before, Nat.ne_of_gt hp, List.getElem?_eq_getElem (show i-1 < xs.length by omega)] using (hr i hi).1
  · intro i hi; simpa using (hr i hi).2
  · intro bl hb he; simpa using (block_child_iff hp hb).mpr he

end Veir.SkeletonPrototype.Builder
