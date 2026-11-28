import Veir.Parser.LLVM.Readback.Blocks

namespace Veir.LLVMReadback
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend Skeleton
attribute [local simp] ok_bind map_ok pure_eq_ok

/-- Direct readback of a function subtree at any enclosing prefix. -/
theorem reverseFunction_represents {ctx : WfIRContext OpCode} {p : Placement} {whole : Op}
    (hr : p.Realizes ctx whole) (he : whole.at pre = some (rebase pre (function f)))
    (hd : FunctionDomain f) :
    ∃ result, reverseFunction ctx.raw (p.operation pre) = .ok result ∧ result.Equiv f := by
  obtain ⟨decoded, decodeRead, decodeLength, decodeAgree⟩ := decoded_blocks hr he hd
  obtain ⟨blocks, blocksRead, blocksLength, blocksAgree⟩ := rebuilt_blocks hr he hd decodeLength decodeAgree
  obtain ⟨entry, entryAt, _⟩ := hd.entry
  have entryTypes := (function_block_observation hr he entryAt).arguments
  have first : (functionBlocks p pre f)[0]? = some (p.block (bodyBlock pre 0)) := by
    simp [functionBlocks, (Array.getElem?_eq_some_iff.mp entryAt).1]
  obtain ⟨tail, bodyHead⟩ : ∃ tail, functionBlocks p pre f = p.block (bodyBlock pre 0) :: tail := by
    cases hb : functionBlocks p pre f with
    | nil => simp [hb] at first
    | cons b tail => exact ⟨tail, by simpa [hb] using first⟩
  have regionRead := function_blocks_read hr he
  have bodyRead := function_body_read hr he
  have root := hr.operations pre _ he
  simp only [function, functionOp] at root
  rw (transparency := .default) [rebase_mk] at root
  have code := root.code
  have props := dialect_properties root.code root.properties
  simp only [Skeleton.Operation.label, HasDialect.ofDialectProperties] at code props
  have entryCheck : ((p.block (bodyBlock pre 0)).getArgumentTypes! ctx.raw).toList.map Subtype.val =
      f.header.params.map fun param => (lowerType param.ty).val := by
    simp [entryTypes, block, map_val_lowerType]
  rw [bodyHead] at regionRead bodyRead blocksRead
  simp only [functionValue, functionIds, functionBlockIds] at decodeRead blocksRead
  rw [bodyHead] at decodeRead
  simp only [bind_pure_comp] at bodyRead blocksRead
  simp only [reverseFunction, code, props, ofDialect, HasDialect.inject,
    fromUTF8?_toByteArray, reverseIntType_lowerType, String.toUTF8_eq_toByteArray,
    Array.toList_map, List.toList_toArray, mapM_reverseIntType, regionRead,
    entryCheck, beq_self_eq_true, ite_true, ok_bind, bind_pure_comp, bodyRead, decodeRead, blocksRead]
  simp only [Functor.map, Except.map]
  refine ⟨_, rfl, ?_, ?_⟩
  · simp only [ResolvedFunction.normalizeLiterals, ResolvedFunction.eraseLocalNames]
    rw [params_erase]
  · simp only [ResolvedFunction.normalizeLiterals, ResolvedFunction.eraseLocalNames, Array.toList_map]
    refine ResolvesList.of_getElem? (by simp [blocksLength]) fun i x y hx hy => ?_
    obtain ⟨rb, hrb, rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ hx)
    obtain ⟨source, hs, rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ hy)
    simpa only [ResolvedBlock.Equiv, ResolvesList.map_left_iff, ResolvesList.map_right_iff,
      LLVMSource.Equivalence.BlockEq, LLVMSource.Equivalence.InstEq] using
      blocksAgree i rb source hrb (by simpa using hs)

/-- The unchanged decoder recovers the source modulo local names, literal bit
patterns and phi-input permutation. It is independent of allocation and root ownership. -/
theorem reverseModule_represents (m : ValidatedModule) (h : Represents ctx root (expand m)) :
    ∃ result, reverseModule ctx root = .ok result ∧ result.Equiv m.val := by
  obtain ⟨_, p, rootEq, realizes⟩ := h
  rw [← rootEq, reverseModule_representation realizes]
  obtain ⟨functions, read, agree⟩ := ResolvesList.mapM_ok (xs := m.val.funcs.zipIdx)
    (g := fun row => reverseFunction ctx.raw (p.operation [⟨0, 0, row.2⟩]))
    (P := fun row result => result.Equiv row.1) fun (f, i) hf => by
      have sourceAt := List.mk_mem_zipIdx_iff_getElem?.mp hf
      apply reverseFunction_represents realizes
      · simp [expand, moduleOp, Skeleton.Operation.at, Skeleton.Operation.regions, sourceAt]
      · exact m.property f (List.fst_mem_of_mem_zipIdx hf)
  have positions := zipIdx_positions m.val.funcs (fun i => p.operation [⟨0, 0, i⟩])
  have readers : ((List.range m.val.funcs.length).map (fun i => p.operation [⟨0, 0, i⟩])).mapM
      (reverseFunction ctx.raw) = .ok functions := by
    rw [← positions, List.mapM_map]
    exact read
  refine ⟨⟨functions⟩, ?_, ?_⟩
  · simp [List.length_map, List.length_zipIdx, readers]
  · exact (ResolvesList.of_zipIdx agree).flip

#print axioms reverseFunction_represents
#print axioms reverseModule_represents

end Veir.LLVMReadback
