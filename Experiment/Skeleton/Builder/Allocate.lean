import Experiment.Skeleton.Builder.Owner
import Experiment.Skeleton.Builder.PlacedAssembly
import Experiment.Skeleton.Builder.Induction

namespace Veir.SkeletonPrototype.RecursiveMaterializer

variable {Code : Type} [HasOpInfo Code]

attribute [local simp] StateT.run StateT.bind StateT.get StateT.set StateT.pure StateT.lift
  bind pure get getThe MonadState.get MonadStateOf.get set MonadStateOf.set
  Except.pure Except.bind throw throwThe MonadExceptOf.throw

/-- Complete arbitrary region lists, create their owner once, then assemble the
independent representation. Only immediate-child induction hypotheses are used. -/
theorem allocate_step (label : Label Code) (regions : List (Region (Operation Code)))
    (childSpec : ∀ region ∈ regions, ∀ block ∈ region.blocks, ∀ child ∈ block.operations,
      ∀ before : WfIRContext Code, Veir.AllocationSafe before.raw →
      ∃ out layout, (allocate child).run before = .ok (layout, out) ∧
        ShapeAllocated before.raw out child layout)
    (ctx : WfIRContext Code) (safe : Veir.AllocationSafe ctx.raw) :
    ∃ out layout, (allocate (.mk label regions)).run ctx = .ok (layout, out) ∧
      ShapeAllocated ctx.raw out (.mk label regions) layout := by
  have initial : RegionListState ctx.raw ctx [] [] :=
    ⟨safe, .refl _, .nil, by simp, by simp⟩
  obtain ⟨bodyCtx, layouts, bodyRun, bodyProof⟩ := allocate_regions_spec regions childSpec initial
  clear childSpec
  simp only [List.nil_append] at bodyProof
  have bounds : ∀ r ∈ (layouts.map RegionLayout.pointer).toArray, r.InBounds bodyCtx.raw := by
    intro r hr
    exact bodyProof.placed.root_inBounds (by simpa using hr)
  have detached : ∀ r ∈ (layouts.map RegionLayout.pointer).toArray, r.getParent! bodyCtx.raw = none := by
    simpa using bodyProof.detached
  obtain ⟨ownerCtx, root, rootRun, rootSafe⟩ := wfCreateDetachedOp_total bodyProof.safe
    label.code label.properties label.results (layouts.map RegionLayout.pointer).toArray bounds detached
    (by simpa using bodyProof.distinct)
  have rootIn := WfRewriter.createOp_new_inBounds root rootRun
  have rootRaw := wfCreateDetachedOp_raw rootRun
  have rootFresh : ¬root.InBounds ctx.raw := fun hp =>
    WfRewriter.createOp_new_not_inBounds root rootRun (bodyProof.oldArena.operations root hp).1
  have frame := bodyProof.oldArena.createDetachedOp
    (fun r hr => bodyProof.placed.root_fresh (by simpa using hr)) rootRaw
  let out := WfRewriter.setAttributes ownerCtx root label.attributes rootIn
  have finalPlaced : RegionsPlaced ctx.raw out regions layouts :=
    bodyProof.placed.finishOwner rootRun detached rootIn
  have finalDetached : root.getParent! out.raw = none := by
    dsimp [out]
    grind [WfRewriter.setAttributes]
  have finalParents : ∀ layout ∈ layouts, layout.pointer.getParent! out.raw = some root := by
    intro layout hl
    have hm : layout.pointer ∈ (layouts.map RegionLayout.pointer).toArray := by
      simp only [List.mem_toArray, List.mem_map]
      exact ⟨layout, hl, rfl⟩
    dsimp [out]
    grind [WfRewriter.setAttributes]
  have rootRegions : root.getRegions! out.raw = (layouts.map RegionLayout.pointer).toArray := by
    apply Array.ext <;> dsimp [out] <;> grind [WfRewriter.setAttributes]
  have indexedRegions := finalPlaced.regionPointers (root := root)
  have rootObservation : OperationRealizes out (proofPlacement (.mk root layouts)) []
      (eraseReferences (.mk label regions)) := by
    rw [eraseReferences_mk]
    constructor <;>
      simp [proofPlacement, OperationLayout.at, OperationLayout.regionAt,
        OperationLayout.pointer, OperationLayout.regions, Operation.label, Operation.regions] <;>
      dsimp only [out] <;> (try simp_getset) <;> grind [WfRewriter.setAttributes]
  refine ⟨out, .mk root layouts, ?_, ?_⟩
  · rw [allocate_mk]
    have boundsByLayout : ∀ layout ∈ layouts, layout.pointer.InBounds bodyCtx.raw := by simpa using bounds
    simp only [StateT.run] at bodyRun
    simp [createOperation, require, bodyRun, rootRun, out]
    rw [ite_eq_left boundsByLayout]
    simp [rootIn]
  · exact {
      safe := allocationSafe_setAttributes rootSafe rootIn _
      oldArena := frame.setAttributes rootFresh rootIn _
      fresh := finalPlaced.fresh label rootFresh
      domain := finalPlaced.domain
      shape := finalPlaced.realizes rootObservation finalParents finalDetached
      detached := finalDetached }

/-- Total allocation of every finite skeleton. References are deliberately
absent in this pass; no bounds, success or representation premises are assumed. -/
theorem allocate_spec (source : Operation Code) (ctx : WfIRContext Code)
    (safe : Veir.AllocationSafe ctx.raw) :
    ∃ out layout, (allocate source).run ctx = .ok (layout, out) ∧
      ShapeAllocated ctx.raw out source layout := by
  induction source using Operation.inductChildren generalizing ctx with
  | step label regions ih => exact allocate_step label regions ih ctx safe

theorem allocate_fromEmpty (source : Operation Code) :
    ∃ out layout, (allocate source).run ⟨IRContext.empty Code, IRContext.empty_wellFormed⟩ =
      .ok (layout, out) ∧ ShapeAllocated (IRContext.empty Code) out source layout :=
  allocate_spec source _ Veir.AllocationSafe.empty

/-- The allocation pass realizes the erased skeleton from the known empty arena. -/
theorem allocate_fromEmpty_represents (source : Operation Code) :
    ∃ out layout, (allocate source).run ⟨IRContext.empty Code, IRContext.empty_wellFormed⟩ =
      .ok (layout, out) ∧ Represents out layout.pointer (eraseReferences source) := by
  obtain ⟨out, layout, run, proof⟩ := allocate_fromEmpty source
  exact ⟨out, layout, run, proof.represents⟩

end Veir.SkeletonPrototype.RecursiveMaterializer
