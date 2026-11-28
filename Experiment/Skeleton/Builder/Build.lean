import Experiment.Skeleton.Builder.Ownership

/-! The complete certificate is assembled from final-record reads: exhaustive arena membership, containment chains, use chains, field bounds and ownership. -/

namespace Veir.SkeletonPrototype.Builder
variable {Code : Type} [IsOpCode Code]

/-- All eight existing invariants, with no omitted operands, successors, or operations. -/
theorem wellFormed (s : Operation Code) (h : ReferencesInBounds s) : (ofSkeleton s).WellFormed where
  inBounds := fields_inBounds h
  valueDefUseChains v hv := ⟨_, by simpa using value_defUse s hv⟩
  blockDefUseChains b hb := ⟨_, by simpa using block_defUse s hb⟩
  opChain b hb := by
    obtain ⟨path, block, hp, rfl⟩ := block_cases s hb
    exact ⟨_, operation_chain hp⟩
  blockChain r hr := by
    obtain ⟨path, region, hp, rfl⟩ := region_cases s hr
    exact ⟨_, block_chain hp⟩
  operations _ hb := operation_wf h hb
  blocks _ hb := block_wf hb
  regions _ hr := region_wf hr

/-- Proof erasure leaves only the direct arena constructor. -/
def context (s : Operation Code) (h : ReferencesInBounds s) : WfIRContext Code :=
  ⟨ofSkeleton s, wellFormed s h⟩

theorem realizes (s : Operation Code) (h : ReferencesInBounds s) :
    (index s).placement.Realizes (context s h) s where
  injective := placement_injective s
  operations path op hp := by
    have hm := operation_metadata hp
    simp only [Prod.mk.injEq] at hm
    exact {
      inBounds := operation_inBounds s (by simp [hp])
      code := hm.1
      properties := operation_properties hp
      attributes := hm.2.1
      results := hm.2.2.1
      operands := (operation_references hp).1
      successors := (operation_references hp).2
      regions := hm.2.2.2 }
  regions path region hp := {
    inBounds := region_inBounds s (by simp [hp])
    parent := region_parent s (by simp [hp])
    blocks := by simpa [context, blockChildren, childBlocks, hp, ← List.map_toArray, Function.comp_def] using block_chain hp }
  blocks path block hp := {
    inBounds := block_inBounds s (by simp [hp])
    parent := block_parent s (by simp [hp])
    arguments := block_arguments hp
    operations := by simpa [context, operationChildren, children, hp, ← List.map_toArray, Function.comp_def] using operation_chain hp }

/-- Construct the certified context and its root. The source premise checks references,
not graph execution, typing, or dominance. -/
def build (s : Operation Code) (h : ReferencesInBounds s) : WfIRContext Code × OperationPtr :=
  (context s h, (index s).placement.operation [])

/-- Direct final-record observations establish the independent representation relation. -/
theorem build_spec (s : Operation Code) (h : ReferencesInBounds s) :
    Represents (build s h).1 (build s h).2 s :=
  ⟨h, (index s).placement, rfl, realizes s h⟩

end Veir.SkeletonPrototype.Builder
