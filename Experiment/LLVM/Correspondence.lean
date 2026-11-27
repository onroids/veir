import Experiment.LLVM.Layout

namespace Veir.SkeletonPrototype.LLVMExpansion

open LLVMParserProp NameResolutionSketch
open LLVMLowering (lowerType instructionType)

theorem mapM_result_relation {k : α → Except ε β} (h : xs.mapM k = .ok ys) :
    ResolvesList (fun x y => k x = .ok y) xs ys := by
  induction xs generalizing ys with
  | nil => cases h; exact .nil
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := Except.bind_eq_ok.mp h
    obtain ⟨tail, ht, h⟩ := Except.bind_eq_ok.mp h
    cases h
    exact .cons hy (ih ht)

theorem expandFunction_blocks (h : expandFunction path f = .ok tree) :
    ∃ blocks, tree = functionOp f.header blocks ∧
      ResolvesList (fun row target =>
        expandBlock path f (definitionLocations path f) row.1 row.2 = .ok target)
        f.blocks.toList.zipIdx blocks := by
  unfold expandFunction at h
  obtain ⟨done, _, h⟩ := Except.bind_eq_ok.mp h
  cases done
  obtain ⟨blocks, hb, h⟩ := Except.bind_eq_ok.mp h
  cases h
  exact ⟨blocks, rfl, mapM_result_relation hb⟩

theorem expanded_block_at
    (h : ResolvesList (fun row target =>
      expandBlock path f (definitionLocations path f) row.1 row.2 = .ok target)
      f.blocks.toList.zipIdx blocks) (hb : f.blocks[i]? = some source) :
    ∃ target, blocks[i]? = some target ∧
      expandBlock path f (definitionLocations path f) source i = .ok target := by
  have hs : f.blocks.toList.zipIdx[i]? = some (source, i) := by simp [hb]
  have hi : i < blocks.length := by
    rw [← h.length_eq]
    exact (List.getElem?_eq_some_iff.mp hs).1
  have ht : blocks[i]? = some blocks[i] := List.getElem?_eq_getElem hi
  exact ⟨blocks[i], ht, h.getElem? hs ht⟩

theorem expandFunction_definitions (hd : FunctionDomain f)
    (he : expandFunction path f = .ok tree) :
    ResolvesList (fun inst ref => ∃ localRef, ref = localRef.prefixed path ∧
      tree.valueType localRef = some (lowerType (instructionType inst)))
      (f.blocks.toList.flatMap (·.insts)) (definitionLocations path f).toList := by
  obtain ⟨blocks, rfl, hb⟩ := expandFunction_blocks he
  have blockRelation (row : ResolvedBlock × Nat) (hm : row ∈ f.blocks.toList.zipIdx) :
      ResolvesList (fun inst ref => ∃ localRef, ref = localRef.prefixed path ∧
        (functionOp f.header blocks).valueType localRef = some (lowerType (instructionType inst)))
        row.1.insts (blockDefinitions (bodyBlock path row.2) row.1.insts 0 0) := by
    have hs : f.blocks[row.2]? = some row.1 := by
      simpa using List.mk_mem_zipIdx_iff_getElem?.mp hm
    obtain ⟨target, ht, hx⟩ := expanded_block_at hb hs
    exact (expandBlock_definitions hd hs hx).2.imp_left fun _ _ _ h => h.in_function ht
  have groups := ResolvesList.map_of_mem (xs := f.blocks.toList.zipIdx) blockRelation
  have flat := groups.flatten
  have source : (f.blocks.toList.zipIdx.map (fun row => row.1.insts)).flatten =
      f.blocks.toList.flatMap (·.insts) := by
    simpa only [List.zipIdx_map_fst, List.flatMap_def] using
      (List.flatMap_map Prod.fst (fun b : ResolvedBlock => b.insts) f.blocks.toList.zipIdx).symm
  simpa only [definitionLocations, source, List.flatMap_def] using flat

/-- The source's declared type is the actual target type at the definition's
relative location. References returned by lookup carry the absolute prefix. -/
theorem lookup_type {id : ValueId} (hd : FunctionDomain f) (he : expandFunction path f = .ok tree)
    (ht : f.valueType id = some ty) :
    ∃ localRef, lookup path f (definitionLocations path f) id = .ok (localRef.prefixed path) ∧
      tree.valueType localRef = some (lowerType ty) := by
  cases id with
  | param i =>
    obtain ⟨param, hp, hty⟩ := Option.map_eq_some_iff.mp ht
    obtain ⟨blocks, rfl, hb⟩ := expandFunction_blocks he
    obtain ⟨entry, hentry, _⟩ := hd.entry
    obtain ⟨target, htarget, hx⟩ := expanded_block_at hb hentry
    have ha := (expandBlock_definitions hd hentry hx).1
    have hi := (List.getElem?_eq_some_iff.mp hp).1
    refine ⟨.argument (bodyBlock [] 0) i, ?_, ?_⟩
    · simp [lookup, hi, ValueRef.prefixed, BlockPath.prefixed, bodyBlock]
    · simp [Operation.valueType, functionOp_blockAt, htarget, ha, hp, hty]
  | inst i =>
    obtain ⟨inst, hi, hty⟩ := Option.map_eq_some_iff.mp ht
    have hr := expandFunction_definitions hd he
    have hbound : i < (definitionLocations path f).size := by
      rw [definitionLocations_size]
      exact (List.getElem?_eq_some_iff.mp hi).1
    have hx : (definitionLocations path f).toList[i]? =
        some (definitionLocations path f)[i] := by simp [hbound]
    obtain ⟨localRef, hl, hv⟩ := hr.getElem? hi hx
    refine ⟨localRef, ?_, ?_⟩
    · rw [lookup, Array.getElem?_eq_getElem hbound, hl]
      rfl
    · change instructionType inst = ty at hty
      simpa only [hty] using hv

#print axioms expandFunction_definitions
#print axioms lookup_type

end Veir.SkeletonPrototype.LLVMExpansion
