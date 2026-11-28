import RefactorAudit.Bridge.FunctionPlacement
import Veir.Parser.LoweringReverse

namespace Veir.SkeletonPrototype.LLVMGraphBridge

open LLVMParserProp NameResolutionSketch LLVMLowering LLVMLowering.Unique
open LLVMFrontend (bodyBlock)
open LLVMFrontend (blockDefinitions definitionLocations sourceReference)

/-- Each block's source definitions read exactly the old specification's ValueMap. -/
theorem block_identity (h : FuncView ctx f root values) (hs : f.blocks[i]? = some source) :
    (blockDefinitions (bodyBlock [] i) source.insts 0 0).map
      (fun ref => some ((functionPlacement ctx root).value ref)) =
      (source.insts.zipIdx (blockOffset f i)).map (fun row => values (.inst row.2)) := by
  obtain ⟨entry, hbody⟩ := h.body
  obtain ⟨dst, ops, hb, hchain, ⟨tiles, term, htiles, _, rfl⟩, hzero, hnonzero⟩ :=
    hbody.block i source hs
  have hb : (bodyOf ctx root)[i]? = some dst := by simpa using hb
  have hops : opsOf ctx dst = tiles.flatten ++ term := by simpa using opsOf_eq hchain
  have hread : ∀ j op, ([] ++ tiles.flatten ++ term)[j]? = some op →
      (functionPlacement ctx root).operation ((bodyBlock [] i).child j) = op := by
    intro j op hj
    exact placement_operation hb (by simpa [hops] using hj)
  by_cases hi : i = 0
  · have hfilter : ((source.insts.zipIdx (blockOffset f i)).filter
        fun row => row.1.phiType ≠ none) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro row hm
      simp [hzero hi row.1 (List.fst_mem_of_mem_zipIdx hm)]
    exact scan_identity source.insts htiles (args := []) (by rw [hfilter]; exact .nil)
      (by simp) (placement_block hb) hread
  · have hargs := (hnonzero hi).2
    apply scan_identity source.insts htiles (args := (dst.getArguments! ctx.raw).toList)
      (hargs.imp_right fun _ _ _ ⟨_, _, _, _, hv, _⟩ => hv) ?_ (placement_block hb) hread
    intro j v hv
    simpa only [Nat.zero_add] using getArguments_getElem? (by simpa using hv)

/-- Only this audit adapter mentions old block offsets. The public source table
continues to be the direct concatenation in source instruction order. -/
theorem definitions_identity (h : FuncView ctx f root values) :
    (definitionLocations f).toList.map (fun ref => some ((functionPlacement ctx root).value ref)) =
      ((f.blocks.toList.flatMap (·.insts)).zipIdx 0).map (fun row => values (.inst row.2)) := by
  unfold definitionLocations
  simp only [List.map_flatMap]
  apply Reverse.flatMap_offsets (o := 0) _ _ (by simp)
  intro i source row hs hr
  have hz : f.blocks.toList.zipIdx[i]? = some (source, i) := by simp [hs]
  cases hr.symm.trans hz
  simpa only [Nat.zero_add, blockOffset] using block_identity h (by simpa using hs)

/-- Pointer identity, not just type equality. This includes cross-block forward
references and cycles because ValueId lookup indexes the complete table. -/
theorem value_identity (h : FuncView ctx f root values) {id : ValueId}
    (hv : ValidResolvedValue f.header.params.length
      (f.blocks.toList.flatMap (·.insts)).length (.ref id)) :
    values id = some ((functionPlacement ctx root).value (sourceReference (definitionLocations f) id)) := by
  cases id with
  | param i =>
    obtain ⟨entry, hbody⟩ := h.body
    have hb : (bodyOf ctx root)[0]? = some entry := by simpa using hbody.entryEq
    have hn : entry.getNumArguments! ctx.raw = f.header.params.length := by
      rw [← BlockPtr.getArgumentTypes!.size_eq_getNumArguments!, hbody.entryTypes]
      simp
    rw [hbody.params]
    simp [sourceReference, Placement.value, placement_block hb, BlockPtr.getArguments!,
      hn, show i < f.header.params.length from hv,
      BlockPtr.getArgument]
  | inst i =>
    have hbound : i < (definitionLocations f).size := by
      simpa only [LLVMFrontend.definitionLocations_length] using (show i < _ from hv)
    have he := congrArg (fun xs : List (Option ValuePtr) => xs[i]?) (definitions_identity h)
    simp only [List.getElem?_map, List.getElem?_zipIdx, Nat.zero_add] at he
    rw [List.getElem?_eq_getElem hv] at he
    have ht : (definitionLocations f).toList[i]? = some (definitionLocations f)[i] := by simp [hbound]
    rw [ht] at he
    simpa [sourceReference, Array.getElem?_eq_getElem hbound] using (Option.some.inj he).symm

theorem value_identity_iff (h : FuncView ctx f root values) {id : ValueId}
    (hv : ValidResolvedValue f.header.params.length
      (f.blocks.toList.flatMap (·.insts)).length (.ref id)) :
    values id = some ptr ↔ (functionPlacement ctx root).value
      (sourceReference (definitionLocations f) id) = ptr := by
  rw [value_identity h hv]
  simp

/-- Every old lowering has its genuine specification ValueMap and the canonical
chain-derived placement, with the same pointer at every valid source ID. -/
theorem LowersFunction_value_identity (h : LowersFunction ctx f root) :
    ∃ values, FuncView ctx f root values ∧ ∀ id,
      ValidResolvedValue f.header.params.length (f.blocks.toList.flatMap (·.insts)).length (.ref id) →
      values id = some ((functionPlacement ctx root).value (sourceReference (definitionLocations f) id)) := by
  obtain ⟨values, hv⟩ := h.view
  exact ⟨values, hv, fun _ hi => value_identity hv hi⟩

#print axioms scan_identity
#print axioms block_identity
#print axioms definitions_identity
#print axioms value_identity
#print axioms LowersFunction_value_identity

end Veir.SkeletonPrototype.LLVMGraphBridge
