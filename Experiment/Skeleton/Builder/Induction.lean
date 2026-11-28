import Experiment.Skeleton.Builder.Skeleton

namespace Veir.SkeletonPrototype
variable {Code : Type} [IsOpCode Code]

/-- Structural induction exposes exactly the immediate children in each region
and block; allocation and wiring can share this traversal principle. -/
theorem Operation.inductChildren {P : Operation Code → Prop}
    (step : ∀ label regions,
      (∀ region ∈ regions, ∀ block ∈ region.blocks, ∀ child ∈ block.operations, P child) →
      P (.mk label regions)) (source : Operation Code) : P source := by
  cases source with
  | mk label regions =>
    apply step
    intro region hr block hb child hc
    exact Operation.inductChildren step child
termination_by sizeOf source
decreasing_by
  have hrSize := List.sizeOf_lt_of_mem hr
  have hbSize := List.sizeOf_lt_of_mem hb
  have hcSize := List.sizeOf_lt_of_mem hc
  cases region
  cases block
  simp_all +arith
  omega

end Veir.SkeletonPrototype
