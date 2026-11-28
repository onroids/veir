import Experiment.Skeleton.Builder.ValueChains
import Experiment.Skeleton.Builder.BlockChains
import Experiment.Skeleton.Paths

namespace Veir.SkeletonPrototype.Builder
variable {Code : Type} [IsOpCode Code]
variable {s : Operation Code}

theorem child_lookup (s : Operation Code) (b : BlockPath) (i : Nat) :
    s.at (b.child i) = (s.blockAt b).bind (fun block => block.operations[i]?) := by
  simp [BlockPath.child, Operation.at_append, Operation.at, Operation.blockAt,
    Operation.regionAt, Option.bind_assoc]

theorem owner_child (b : BlockPath) (i : Nat) : ownerBlock (b.child i) = some b := by
  cases b with
  | mk r b => cases r; simp [ownerBlock, BlockPath.child]

theorem child_index (b : BlockPath) (i : Nat) :
    ((b.child i).getLast?.map (·.operation)).getD 0 = i := by simp [BlockPath.child]

theorem path_cases (path : OpPath) : path = [] ∨ ∃ (b : BlockPath) (i : Nat), path = b.child i := by
  rcases List.eq_nil_or_concat path with h | ⟨pre, ⟨r, b, i⟩, h⟩
  · exact .inl h
  · exact .inr ⟨⟨⟨pre, r⟩, b⟩, i, by simpa [BlockPath.child] using h⟩

theorem region_cases (s : Operation Code) (h : ptr.InBounds (ofSkeleton s)) :
    ∃ path r, s.regionAt path = some r ∧ ptr = (index s).placement.region path := by
  obtain ⟨path, hp, he⟩ := arena_member (index s).regions
    (by exact eraseDups_nodup _) (fun i => RegionPtr.mk ((index s).operations.length + i)) _ h
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp ((index_regions s path).mp hp)
  exact ⟨path, r, hr, he⟩

theorem block_source_parent (h : s.blockAt b = some block) :
    ∃ region, s.regionAt b.region = some region ∧ region.blocks[b.index]? = some block := by
  exact Option.bind_eq_some_iff.mp h

theorem region_source_parent (h : s.regionAt r = some region) :
    ∃ op, s.at r.owner = some op ∧ op.regions[r.index]? = some region := by
  exact Option.bind_eq_some_iff.mp h

theorem operation_parent (s : Operation Code) (h : (s.at path).isSome) :
    ((index s).placement.operation path).getParent! (ofSkeleton s) =
      (ownerBlock path).map (index s).placement.block := by
  have he := operation_links_raw (ofSkeleton s) ((index s).placement.operation path)
  rw [operation_read! s h] at he
  exact (Prod.mk.inj he).1

theorem block_parent (s : Operation Code) (h : (s.blockAt b).isSome) :
    ((index s).placement.block b).getParent! (ofSkeleton s) = some ((index s).placement.region b.region) := by
  have he := block_links_raw (ofSkeleton s) ((index s).placement.block b)
  rw [block_read! s h] at he
  exact (Prod.mk.inj he).1

theorem region_parent (s : Operation Code) (h : (s.regionAt r).isSome) :
    ((index s).placement.region r).getParent! (ofSkeleton s) = some ((index s).placement.operation r.owner) := by
  have he := region_links_raw (ofSkeleton s) ((index s).placement.region r)
  rw [region_read! s h] at he
  exact (Prod.mk.inj he).1

end Veir.SkeletonPrototype.Builder
