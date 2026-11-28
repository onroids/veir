import Experiment.Skeleton.Builder.ShapeLemmas

namespace Veir.SkeletonPrototype

/-- Pure one-step containment edges, retaining the existing local indices. -/
def blockEdges (r b : Nat) (block : Block α) : List (Step × α) :=
  block.operations.zipIdx.map fun (child, o) => (⟨r, b, o⟩, child)

def regionEdges (r : Nat) (region : Region α) : List (Step × α) :=
  region.blocks.zipIdx.flatMap fun (block, b) => blockEdges r b block

def childEdges (regions : List (Region α)) : List (Step × α) :=
  regions.zipIdx.flatMap fun (region, r) => regionEdges r region

private theorem zipIdx_distinct (xs : List α) : xs.zipIdx.Pairwise (fun a b => a.2 ≠ b.2) := by
  apply List.pairwise_map.mp (show (xs.zipIdx.map Prod.snd).Nodup from ?_)
  rw [List.zipIdx_map_snd]
  exact List.nodup_range'

private theorem blockEdges_indices {r b : Nat} {block : Block α} {edge : Step × α}
    (h : edge ∈ blockEdges r b block) : edge.1.region = r ∧ edge.1.block = b := by
  simp only [blockEdges, List.mem_map] at h
  obtain ⟨⟨child, o⟩, _, rfl⟩ := h
  exact ⟨rfl, rfl⟩

private theorem regionEdges_index {r : Nat} {region : Region α} {edge : Step × α}
    (h : edge ∈ regionEdges r region) : edge.1.region = r := by
  obtain ⟨⟨block, b⟩, _, hb⟩ := List.mem_flatMap.mp h
  exact (blockEdges_indices hb).1

private theorem blockEdges_distinct (r b : Nat) (block : Block α) :
    (blockEdges r b block).Pairwise (fun a b => a.1 ≠ b.1) := by
  apply (zipIdx_distinct block.operations).map
  intro a b hn he
  exact hn (congrArg Step.operation he)

private theorem regionEdges_distinct (r : Nat) (region : Region α) :
    (regionEdges r region).Pairwise (fun a b => a.1 ≠ b.1) := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun _ _ => blockEdges_distinct _ _ _, ?_⟩
  apply (zipIdx_distinct region.blocks).imp
  intro a b different x hx y hy he
  have ha := (blockEdges_indices hx).2
  have hb := (blockEdges_indices hy).2
  exact different (by simpa [ha, hb] using congrArg Step.block he)

theorem childEdges_distinct (regions : List (Region α)) :
    (childEdges regions).Pairwise (fun a b => a.1 ≠ b.1) := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun _ _ => regionEdges_distinct _ _, ?_⟩
  apply (zipIdx_distinct regions).imp
  intro a b different x hx y hy he
  have ha := regionEdges_index hx
  have hb := regionEdges_index hy
  exact different (by simpa [ha, hb] using congrArg Step.region he)

theorem childEdges_lookup (regions : List (Region α)) (step : Step) (child : α) :
    (step, child) ∈ childEdges regions ↔ (do
      let region ← regions[step.region]?
      let block ← region.blocks[step.block]?
      block.operations[step.operation]?) = some child := by
  constructor
  · intro hm
    obtain ⟨⟨region, r⟩, hr, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨⟨block, b⟩, hb, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨⟨op, o⟩, ho, he⟩ := List.mem_map.mp hm
    cases he
    have hr := List.mk_mem_zipIdx_iff_getElem?.mp hr
    have hb := List.mk_mem_zipIdx_iff_getElem?.mp hb
    have ho := List.mk_mem_zipIdx_iff_getElem?.mp ho
    simp [hr, hb, ho]
  · intro hp
    obtain ⟨region, hr, hp⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨block, hb, ho⟩ := Option.bind_eq_some_iff.mp hp
    apply List.mem_flatMap.mpr
    refine ⟨(region, step.region), List.mk_mem_zipIdx_iff_getElem?.mpr hr, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨(block, step.block), List.mk_mem_zipIdx_iff_getElem?.mpr hb, ?_⟩
    apply List.mem_map.mpr
    exact ⟨(child, step.operation), List.mk_mem_zipIdx_iff_getElem?.mpr ho, by cases step; rfl⟩

private theorem list_forM_flatMap {m : Type → Type} [Monad m] [LawfulMonad m]
    (xs : List α) (f : α → List β) (act : β → m Unit) :
    forM (xs.flatMap f) act = forM xs (fun x => forM (f x) act) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem childEdges_forM {m : Type → Type} [Monad m] [LawfulMonad m]
    (regions : List (Region α)) (act : Step → α → m Unit) :
    forM (childEdges regions) (fun (step, child) => act step child) =
      forM regions.zipIdx (fun (region, r) =>
        forM region.blocks.zipIdx (fun (block, b) =>
          forM block.operations.zipIdx (fun (child, o) => act ⟨r, b, o⟩ child))) := by
  simp [childEdges, regionEdges, blockEdges, list_forM_flatMap]

variable {Code : Type} [IsOpCode Code]

theorem Operation.childEdges_lookup (label : Label Code) (regions : List (Region (Operation Code))) :
    (step, child) ∈ childEdges regions ↔ (Operation.mk label regions).at [step] = some child := by
  simpa [Operation.at, Operation.regions, Option.bind_assoc] using Veir.SkeletonPrototype.childEdges_lookup regions step child

end Veir.SkeletonPrototype
