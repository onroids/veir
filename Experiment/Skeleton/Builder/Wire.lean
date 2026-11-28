import Experiment.Skeleton.Builder.WireTree

namespace Veir.SkeletonPrototype.RecursiveMaterializer

variable {Code : Type} [HasOpInfo Code]

private theorem represented_op_ne {full : Operation Code} {p : Placement} {initial : WfIRContext Code}
    (shape : p.Realizes initial (eraseReferences full))
    {a b : OpPath} {x y : Operation Code} (ha : full.at a = some x) (hb : full.at b = some y)
    (different : a ≠ b) : p.operation a ≠ p.operation b := by
  intro he
  apply different
  apply shape.injective.1 a b ?_ ?_ he <;> simp [eraseReferences_at, ha, hb]

private theorem child_not_prefix_owner (parent : OpPath) (step : Step) :
    ¬(parent ++ [step]).IsPrefix parent := by
  intro h
  have := h.length_le
  simp at this
  omega

attribute [local simp] StateT.run StateT.bind StateT.get StateT.set StateT.pure StateT.lift
  bind pure get getThe MonadState.get MonadStateOf.get set MonadStateOf.set
  Except.pure Except.bind throw throwThe MonadExceptOf.throw

theorem wire_step {full : Operation Code} {layout : OperationLayout}
    (domain : LayoutDomain full layout) (valid : ReferencesInBounds full)
    {initial : WfIRContext Code} (shape : (proofPlacement layout).Realizes initial (eraseReferences full))
    (label : Label Code) (regions : List (Region (Operation Code)))
    (childSpec : ∀ edge ∈ childEdges regions, ∀ (ctx : WfIRContext Code) (path : OpPath),
      StaticFrame initial ctx → full.at path = some edge.2 →
      EmptyBelow full (proofPlacement layout) ctx path →
      ∃ out, (wireAt edge.2 layout path).run ctx = .ok ((), out) ∧
        WiredBelow full (proofPlacement layout) path ctx out)
    (ctx : WfIRContext Code) (path : OpPath) (frame : StaticFrame initial ctx)
    (atPath : full.at path = some (.mk label regions))
    (empty : EmptyBelow full (proofPlacement layout) ctx path) :
    ∃ out, (wireAt (.mk label regions) layout path).run ctx = .ok ((), out) ∧
      WiredBelow full (proofPlacement layout) path ctx out := by
  obtain ⟨nodeCtx, nodeRun, nodeFrame, nodeRefs, nodeOutside⟩ := wire_node_spec domain valid shape frame atPath
    (by simpa using empty [] _ (by simpa using atPath))
  have childAt : ∀ edge ∈ childEdges regions, full.at (path ++ [edge.1]) = some edge.2 := by
    intro edge hm
    have child := (Operation.childEdges_lookup label regions).mp hm
    simp [Operation.at_append, atPath, child]
  have childrenEmpty : ∀ edge ∈ childEdges regions,
      EmptyBelow full (proofPlacement layout) nodeCtx (path ++ [edge.1]) := by
    intro edge hm suffix op hp
    have different : path ++ [edge.1] ++ suffix ≠ path := by
      intro he
      have := congrArg List.length he
      simp at this
    have same := nodeOutside _ (represented_op_ne shape hp atPath different)
    have old := empty ([edge.1] ++ suffix) op (by simpa [List.append_assoc] using hp)
    exact ⟨same.1.trans (by simpa [List.append_assoc] using old.1),
      same.2.trans (by simpa [List.append_assoc] using old.2)⟩
  obtain ⟨out, childrenRun, childrenFrame, complete, outside⟩ :=
    wire_children_spec (childEdges regions) layout full path (childEdges_distinct regions)
      (frame.trans nodeFrame)
      (fun edge hm before frame empty => childSpec edge hm before _ frame (childAt edge hm) empty)
      childrenEmpty
  refine ⟨out, ?_, nodeFrame.trans childrenFrame, ?_, ?_⟩
  · rw [wireAt_mk]
    simp only [StateT.run, Operation.label] at nodeRun childrenRun
    simpa [nodeRun] using childrenRun
  · intro suffix op hp
    cases suffix with
    | nil =>
      simp only [List.append_nil] at hp ⊢
      have he : op = .mk label regions := by rw [atPath] at hp; exact (Option.some.inj hp).symm
      subst op
      exact nodeRefs.unchanged (outside path _ atPath (fun edge _ => child_not_prefix_owner path edge.1))
    | cons step rest =>
      have hp' : (Operation.mk label regions).at ([step] ++ rest) = some op := by
        simpa [Operation.at_append, atPath] using hp
      rw [Operation.at_append] at hp'
      obtain ⟨child, hc, _⟩ := Option.bind_eq_some_iff.mp hp'
      have hm := (Operation.childEdges_lookup label regions).mpr hc
      simpa [List.append_assoc] using complete (step, child) hm rest op (by simpa [List.append_assoc] using hp)
  · intro other op hp absent
    have different : other ≠ path := by intro he; subst other; exact absent (List.prefix_refl _)
    have a := nodeOutside _ (represented_op_ne shape hp atPath different)
    have b := outside other op hp (fun edge _ h => absent ((List.prefix_append path [edge.1]).trans h))
    exact ⟨b.1.trans a.1, b.2.trans a.2⟩

/-- Total subtree wiring uses global definitions while changing only this
subtree's reference observations. The original erased shape stays the lookup witness. -/
theorem wire_subtree_spec {full : Operation Code} {layout : OperationLayout}
    (domain : LayoutDomain full layout) (valid : ReferencesInBounds full)
    {initial : WfIRContext Code} (shape : (proofPlacement layout).Realizes initial (eraseReferences full))
    (subtree : Operation Code) (ctx : WfIRContext Code) (path : OpPath)
    (frame : StaticFrame initial ctx) (atPath : full.at path = some subtree)
    (empty : EmptyBelow full (proofPlacement layout) ctx path) :
    ∃ out, (wireAt subtree layout path).run ctx = .ok ((), out) ∧
      WiredBelow full (proofPlacement layout) path ctx out := by
  induction subtree using Operation.inductChildren generalizing ctx path with
  | step label regions ih =>
    apply wire_step domain valid shape label regions ?_ ctx path frame atPath empty
    intro edge hm before prefixPath frame atPath empty
    have child := (Operation.childEdges_lookup label regions).mp hm
    obtain ⟨region, hr, child⟩ := Option.bind_eq_some_iff.mp child
    obtain ⟨block, hb, child⟩ := Option.bind_eq_some_iff.mp child
    obtain ⟨op, ho, he⟩ := Option.bind_eq_some_iff.mp child
    cases he
    exact ih region (List.mem_of_getElem? hr) block (List.mem_of_getElem? hb)
      _ (List.mem_of_getElem? ho) before prefixPath frame atPath empty

end Veir.SkeletonPrototype.RecursiveMaterializer
