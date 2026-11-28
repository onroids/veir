import Experiment.LLVM.Expansion

namespace Veir.LLVMFrontend

open LLVMParserProp NameResolutionSketch LLVMSource SkeletonPrototype

/-- A local observation of the only source-definition table, not another table. -/
def DefinitionAt (block : BlockPath) (args : Array TypeAttr) (ops : List Op)
    (ref : ValueRef) (ty : TypeAttr) : Prop :=
  (∃ i, ref = .argument block i ∧ args[i]? = some ty) ∨
  (∃ i r op, ref = .result (block.child i) r ∧ ops[i]? = some op ∧ op.label.results[r]? = some ty)

theorem DefinitionAt.append (h : DefinitionAt b args ops ref ty) (tail : List Op) :
    DefinitionAt b args (ops ++ tail) ref ty := by
  rcases h with h | ⟨i, r, op, he, ho, ht⟩
  · exact .inl h
  · exact .inr ⟨i, r, op, he,
      (List.getElem?_append_left (List.getElem?_eq_some_iff.mp ho).1).trans ho, ht⟩

theorem DefinitionAt.changeArgs {args args' : Array TypeAttr} (h : DefinitionAt b args ops ref ty)
    (ha : ∀ (i : Nat) (t : TypeAttr), args[i]? = some t → args'[i]? = some t) :
    DefinitionAt b args' ops ref ty := by
  rcases h with ⟨i, he, ht⟩ | h
  · exact .inl ⟨i, he, ha i ty ht⟩
  · exact .inr h

abbrev phiArguments (insts : List ResolvedInst) : List TypeAttr :=
  insts.filterMap fun i => i.phiType.map lowerType

theorem instructions_end (defs : Array ValueRef) (b : BlockPath)
    (insts : List ResolvedInst) (next : Nat) :
    (instructions defs b insts next).1 = next + (instructions defs b insts next).2.length := by
  induction insts generalizing next with
  | nil => simp [instructions]
  | cons inst rest ih =>
    simp only [instructions, List.length_append, instructionOps_length]
    exact (ih _).trans (by omega)

theorem blockDefinitions_length (b : BlockPath) (insts : List ResolvedInst) (arg next : Nat) :
    (blockDefinitions b insts arg next).length = insts.length := by
  induction insts generalizing arg next with
  | nil => rfl
  | cons inst rest ih => cases inst <;> simp [blockDefinitions, ih]

theorem definitionLocations_length (f : ResolvedFunction) :
    (definitionLocations f).size = (f.blocks.toList.flatMap (·.insts)).length := by
  simp only [definitionLocations, List.size_toArray, List.length_flatMap, blockDefinitions_length]
  change (List.map ((fun b : ResolvedBlock => b.insts.length) ∘ Prod.fst)
    f.blocks.toList.zipIdx).sum = _
  rw [← List.map_map (f := Prod.fst) (g := fun b : ResolvedBlock => b.insts.length)]
  simp

theorem instruction_result (defs : Array ValueRef) (b : BlockPath) (next : Nat) :
    ∃ op, instructionOps defs b next (.bin (.bin code ty lhs rhs)) =
      (literalOps ty lhs).toList ++ (literalOps ty rhs).toList ++ [op] ∧
      op.label.results = #[lowerType ty] := by
  cases code <;> exact ⟨_, rfl, rfl⟩

/-- Prefix lengths fix local positions; concatenation makes later tiles irrelevant. -/
theorem instructions_definitions (defs : Array ValueRef) (b : BlockPath)
    (insts : List ResolvedInst) (leading : List TypeAttr) (before : List Op) :
    ResolvesList (fun inst ref => DefinitionAt b (leading ++ phiArguments insts).toArray
      (before ++ (instructions defs b insts before.length).2) ref (lowerType (instructionType inst)))
      insts (blockDefinitions b insts leading.length before.length) := by
  induction insts generalizing leading before with
  | nil => exact .nil
  | cons inst rest ih => cases inst with
    | phi ty incoming =>
      have tail := ih (leading ++ [lowerType ty]) before
      have ha : leading ++ phiArguments (.phi ty incoming :: rest) =
          (leading ++ [lowerType ty]) ++ phiArguments rest := by
        simp [phiArguments, ResolvedInst.phiType, List.append_assoc]
      rw [ha]
      apply ResolvesList.cons
      · exact .inl ⟨leading.length, rfl, by simp [instructionType]⟩
      · simpa [blockDefinitions, instructions, instructionOps, tileSize] using tail
    | bin binary => cases binary with
      | bin code ty lhs rhs =>
        let inst := ResolvedInst.bin (.bin code ty lhs rhs)
        let tile := instructionOps defs b before.length inst
        have hn : (before ++ tile).length = before.length + tileSize inst := by
          simp [tile, instructionOps_length]
        have tail := ih leading (before ++ tile)
        simp only [hn] at tail
        obtain ⟨op, hop, hty⟩ := instruction_result (defs := defs) (b := b)
          (next := before.length) (code := code) (ty := ty) (lhs := lhs) (rhs := rhs)
        have head : DefinitionAt b (leading ++ phiArguments rest).toArray (before ++ tile)
            (.result (b.child (before.length + tileSize inst - 1)) 0) (lowerType ty) := by
          refine .inr ⟨_, 0, op, rfl, ?_, by simp [hty]⟩
          have hi : before.length + tileSize inst - 1 =
              (before ++ (literalOps ty lhs).toList ++ (literalOps ty rhs).toList).length := by
            simp [inst, tileSize, literalOps_size]
          rw [hi]
          simp only [tile, inst, hop, ← List.append_assoc]
          simp
        simp only [blockDefinitions, instructions, instructionType,
          phiArguments, List.filterMap_cons, ResolvedInst.phiType, Option.map_none]
        apply ResolvesList.cons
        · simpa only [List.append_assoc, phiArguments, ResolvedInst.phiType, inst, tile] using head.append
            (instructions defs b rest (before.length + tileSize inst)).2
        · simpa only [List.append_assoc, phiArguments, ResolvedInst.phiType,
            instructionType, inst, tile] using tail

theorem function_block (f : ResolvedFunction) (hb : f.blocks[i]? = some source) :
    (function f).blockAt (bodyBlock [] i) = some (block f (definitionLocations f) source i) := by
  simp [function, functionOp, bodyBlock, SkeletonPrototype.Operation.blockAt, SkeletonPrototype.Operation.regionAt,
    SkeletonPrototype.Operation.at, SkeletonPrototype.Operation.regions, List.getElem?_map, List.getElem?_zipIdx, hb]

theorem block_definitions (hd : FunctionDomain f) (hb : f.blocks[i]? = some source) :
    ResolvesList (fun inst ref => DefinitionAt (bodyBlock [] i)
      (block f defs source i).arguments (block f defs source i).operations
      ref (lowerType (instructionType inst))) source.insts
      (blockDefinitions (bodyBlock [] i) source.insts 0 0) := by
  have h := instructions_definitions defs (bodyBlock [] i) source.insts [] []
  apply h.imp_left
  intro inst ref _ hr
  simp only [List.nil_append, List.length_nil] at hr
  apply (hr.append _).changeArgs
  intro k ty hk
  by_cases hi : i = 0
  · subst i
    obtain ⟨entry, he, hn⟩ := hd.entry
    have : entry = source := Option.some.inj (he.symm.trans hb)
    subst entry
    have hp : phiArguments source.insts = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro inst hin
      simp [hn inst hin]
    simp [hp] at hk
  · simpa [block, hi] using hk

theorem DefinitionAt.in_function (h : DefinitionAt (bodyBlock [] i)
    (block f (definitionLocations f) source i).arguments
    (block f (definitionLocations f) source i).operations ref ty)
    (hb : f.blocks[i]? = some source) : (function f).valueType ref = some ty := by
  rcases h with ⟨k, rfl, ht⟩ | ⟨k, r, op, rfl, ho, ht⟩
  · simp [SkeletonPrototype.Operation.valueType, function_block f hb, ht]
  · simp [SkeletonPrototype.Operation.valueType, function, functionOp, bodyBlock, BlockPath.child,
      SkeletonPrototype.Operation.at, SkeletonPrototype.Operation.regions, List.getElem?_map, List.getElem?_zipIdx, hb, ho, ht]

theorem function_definitions (hd : FunctionDomain f) :
    ResolvesList (fun inst ref => (function f).valueType ref = some (lowerType (instructionType inst)))
      (f.blocks.toList.flatMap (·.insts)) (definitionLocations f).toList := by
  have one (row : ResolvedBlock × Nat) (hm : row ∈ f.blocks.toList.zipIdx) :
      ResolvesList (fun inst ref => (function f).valueType ref = some (lowerType (instructionType inst)))
        row.1.insts (blockDefinitions (bodyBlock [] row.2) row.1.insts 0 0) := by
    have hs : f.blocks[row.2]? = some row.1 := by
      simpa using List.mk_mem_zipIdx_iff_getElem?.mp hm
    exact (block_definitions (defs := definitionLocations f) hd hs).imp_left
      fun _ _ _ h => h.in_function hs
  have flat := (ResolvesList.map_of_mem (xs := f.blocks.toList.zipIdx) one).flatten
  have source : (f.blocks.toList.zipIdx.map (fun row => row.1.insts)).flatten =
      f.blocks.toList.flatMap (·.insts) := by
    simpa only [List.zipIdx_map_fst, List.flatMap_def] using
      (List.flatMap_map Prod.fst (fun b : ResolvedBlock => b.insts) f.blocks.toList.zipIdx).symm
  simpa only [definitionLocations, source, List.flatMap_def] using flat

/-- Source-declared types equal the target types at the corresponding definition locations. -/
theorem sourceReference_type {id : ValueId} (hd : FunctionDomain f)
    (ht : f.valueType id = some ty) :
    (function f).valueType (sourceReference (definitionLocations f) id) = some (lowerType ty) := by
  cases id with
  | param i =>
    obtain ⟨param, hp, hty⟩ := Option.map_eq_some_iff.mp ht
    obtain ⟨entry, he, _⟩ := hd.entry
    simp [sourceReference, SkeletonPrototype.Operation.valueType, function_block f he, block, hp, hty]
  | inst i =>
    obtain ⟨inst, hi, hty⟩ := Option.map_eq_some_iff.mp ht
    have hbound : i < (definitionLocations f).size := by
      rw [definitionLocations_length]
      exact (List.getElem?_eq_some_iff.mp hi).1
    have hx : (definitionLocations f).toList[i]? = some (definitionLocations f)[i] := by
      simp [hbound]
    have hv := (function_definitions hd).getElem? hi hx
    change instructionType inst = ty at hty
    simpa [sourceReference, Array.getElem?_eq_getElem hbound, hty] using hv

#print axioms function_definitions
#print axioms sourceReference_type

end Veir.LLVMFrontend
