import Veir.Parser.LLVM.Readback.Definitions

namespace Veir.LLVMReadback
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend Skeleton

variable {ctx : WfIRContext OpCode} {p : Placement} {whole : Op} {pre : OpPath} {f : ResolvedFunction}
  (hr : p.Realizes ctx whole) (he : whole.at pre = some (rebase pre (function f)))
include hr he

theorem functionBlocks_nodup : (functionBlocks p pre f).Nodup := by
  have chain := function_region_chain hr he
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj same
  exact Classical.byContradiction fun different => RegionPtr.BlockChain_array_injective chain i j
    (by simpa using hi) (by simpa using hj) different (by simpa using same)

theorem function_keys_nodup :
    (((p.block (bodyBlock pre 0)).getArguments! ctx.raw).toList ++
      (bodyRows p pre f).flatMap (blockDefs ctx.raw (p.block (bodyBlock pre 0)))).Nodup := by
  apply keys_nodup _ (bodyRows_chains hr he)
  rw [bodyRows_fst]
  exact functionBlocks_nodup hr he

/-- The actual decoder IDs invert the one source definition table. References
can be forward or cyclic; ID discovery precedes all operand decoding. -/
theorem source_ids {id : ValueId} (hd : FunctionDomain f)
    (hv : ValidResolvedValue f.header.params.length (f.blocks.toList.flatMap (·.insts)).length (.ref id)) :
    (reverseValueIds ctx.raw (p.block (bodyBlock pre 0)) (bodyRows p pre f))[
      p.value ((sourceReference (definitionLocations f) id).prefixed pre)]? = some id := by
  apply numbering_get (function_keys_nodup hr he)
  cases id with
  | param i =>
    apply List.mem_append_left
    refine List.mem_map.mpr ⟨(_, i), List.mk_mem_zipIdx_iff_getElem?.mpr ?_, rfl⟩
    obtain ⟨entry, hent, _⟩ := hd.entry
    rw [arguments_of_types (function_block_observation hr he hent).arguments]
    change i < f.header.params.length at hv
    simp [block, hv, BlockPath.prefixed, bodyBlock]
  | inst i =>
    apply List.mem_append_right
    refine List.mem_map.mpr ⟨(_, i), List.mk_mem_zipIdx_iff_getElem?.mpr ?_, rfl⟩
    rw [bodyRows_defs hr he hd, List.getElem?_map]
    have bound : i < (definitionLocations f).size := by
      rw [definitionLocations_length]
      exact hv
    simp [sourceReference, bound, Placement.value]

/-- The returned body is certified by the unchanged chain readers, rather than
supplied through a lookup agreement hypothesis. The enclosing root may be embedded. -/
theorem numbering_readback (hd : FunctionDomain f) :
    ∃ tail body,
      reverseRegion ctx.raw (p.operation pre) = .ok (p.block (bodyBlock pre 0) :: tail) ∧
      (p.block (bodyBlock pre 0) :: tail).mapM (fun b => do return (b, ← reverseBlockOps ctx.raw b)) = .ok body ∧
      (∀ id, ValidResolvedValue f.header.params.length (f.blocks.toList.flatMap (·.insts)).length (.ref id) →
        (reverseValueIds ctx.raw (p.block (bodyBlock pre 0)) body)[
          p.value ((sourceReference (definitionLocations f) id).prefixed pre)]? = some id) ∧
      (∀ c : OperationPtr, c.getOpType! ctx.raw = .llvm .mlir__constant →
        (reverseValueIds ctx.raw (p.block (bodyBlock pre 0)) body)[ValuePtr.opResult (c.getResult 0)]? = none) := by
  obtain ⟨entry, hent, _⟩ := hd.entry
  have positive : 0 < f.blocks.size := (Array.getElem?_eq_some_iff.mp hent).1
  have head : (functionBlocks p pre f)[0]? = some (p.block (bodyBlock pre 0)) := by
    simp [functionBlocks, positive]
  cases hb : functionBlocks p pre f with
  | nil => simp [hb] at head
  | cons first tail =>
    have same : first = p.block (bodyBlock pre 0) := by simpa [hb] using head
    subst first
    refine ⟨tail, bodyRows p pre f, ?_, ?_, fun id hv => source_ids hr he hd hv, fun c hc => constant_not_numbered hc⟩
    · simpa only [hb] using function_blocks_read hr he
    · simpa only [hb] using function_body_read hr he

#print axioms source_ids
#print axioms numbering_readback
#print axioms constant_not_numbered

end Veir.LLVMReadback
