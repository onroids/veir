import Audit.CanonicalSource.Link
import Veir.Parser.LLVM.Source.Domain
import Veir.Parser.LLVM.Source.Attributes

/-! External migration evidence: normalizing raw source preserves every old
structural domain clause. The converse is deliberately false for raw phis. -/
namespace Veir.CanonicalSource
open LLVMParserProp NameResolutionSketch LLVMSource

@[simp] theorem valid_value : ValidResolvedValue np ni (value ty v) ↔ ValidResolvedValue np ni v := by
  cases ty; cases v <;> rfl

@[simp] theorem phiType_instruction (i : ResolvedInst) : (instruction i).phiType = i.phiType := by
  cases i <;> rfl

@[simp] theorem type_instruction (i : ResolvedInst) : instructionType (instruction i) = instructionType i := by
  cases i with
  | bin b => cases b; rfl
  | phi => rfl

@[simp] theorem successors_terminator (ret : LLType) (t : ResolvedTerminator) :
    (terminator ret t).successors = t.successors := by cases t <;> rfl

@[simp] theorem valid_instruction : ValidResolvedInst np ni nb (instruction i) ↔ ValidResolvedInst np ni nb i := by
  cases i with
  | bin b => cases b; simp only [instruction, ValidResolvedInst, valid_value]
  | phi ty inputs =>
    simp only [instruction, ValidResolvedInst, List.mem_map, forall_exists_index, and_imp]
    constructor
    · intro h p hp; exact ⟨(h _ p hp rfl).1, valid_value.mp (h _ p hp rfl).2⟩
    · rintro h _ p hp rfl; exact ⟨(h p hp).1, valid_value.mpr (h p hp).2⟩

@[simp] theorem valid_terminator : ValidResolvedTerminator np ni nb (terminator ret t) ↔
    ValidResolvedTerminator np ni nb t := by
  cases t <;> simp only [terminator, ValidResolvedTerminator, valid_value]

@[simp] theorem function_valueType (f : ResolvedFunction) (id : ValueId) :
    (function f).valueType id = f.valueType id := by
  cases id with
  | param => rfl
  | inst i =>
    have types (g : ResolvedFunction) : g.valueType (.inst i) =
        ((g.blocks.toList.flatMap (·.insts)).map instructionType)[i]? := by
      simp only [List.getElem?_map, ResolvedFunction.valueType]
      rfl
    rw [types, types]
    simp [function, block, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]

@[simp] theorem function_hasType (f : ResolvedFunction) (ty : LLType) (v : ResolvedValue) :
    (function f).HasType ty (value ty v) ↔ f.HasType ty v := by
  cases ty; cases v <;> simp [value, ResolvedFunction.HasType]

theorem function_valid (h : ValidResolvedFunction f) : ValidResolvedFunction (function f) := by
  simpa [ValidResolvedFunction, function, block, List.flatMap_map,
    List.length_flatMap, List.map_map, Function.comp_def] using h

theorem phi_agree (h : PhiInputsAgree inputs) :
    PhiInputsAgree (inputs.map fun p => (p.1, value ty p.2)) := by
  rintro _ hx _ hy he
  obtain ⟨x, hxin, rfl⟩ := List.mem_map.mp hx
  obtain ⟨y, hyin, rfl⟩ := List.mem_map.mp hy
  exact congrArg (value ty) (h x hxin y hyin he)

theorem predEdges (h : HasPredEdges f dst inputs) : HasPredEdges (function f) dst inputs := by
  intro src
  cases hs : f.blocks[src]? <;> simpa [function, block, hs] using h src

theorem function_phiTypes (h : PhiTypes f) : PhiTypes (function f) := by
  intro b hb i hi
  obtain ⟨oldBlock, hblock, rfl⟩ := List.mem_map.mp (by simpa only [function, Array.toList_map] using hb)
  obtain ⟨oldInst, hinst, rfl⟩ := List.mem_map.mp hi
  have old := h oldBlock hblock oldInst hinst
  cases oldInst with
  | bin => trivial
  | phi ty inputs =>
    rintro _ hi
    obtain ⟨edge, hedge, rfl⟩ := List.mem_map.mp hi
    exact (function_hasType f ty edge.2).mpr (old edge hedge)

theorem function_conditionTypes (h : ConditionTypes f) : ConditionTypes (function f) := by
  intro b hb
  obtain ⟨oldBlock, hblock, rfl⟩ := List.mem_map.mp (by simpa only [function, Array.toList_map] using hb)
  have old := h oldBlock hblock
  cases ht : oldBlock.terminator with
  | ret => simp [block, ht, terminator, ConditionTyped]
  | br => simp [block, ht, terminator, ConditionTyped]
  | condBr => simpa [block, ht, terminator, ConditionTyped] using old

theorem function_domain (h : FunctionDomain f) : FunctionDomain (function f) := by
  refine ⟨function_valid h.references, ?_, ?_, ?_,
    phiTypes_iff.mp (function_phiTypes (phiTypes_iff.mpr h.phiTypes)),
    conditionTypes_iff.mp (function_conditionTypes (conditionTypes_iff.mpr h.conditionTypes))⟩
  · obtain ⟨b, hb, hn⟩ := h.entry
    exact ⟨block f.header.retType b, by simp [function, hb], by simpa [block] using hn⟩
  · intro b hb dst hd
    obtain ⟨oldBlock, hblock, rfl⟩ := List.mem_map.mp (by simpa only [function, Array.toList_map] using hb)
    simpa only [function, Array.size_map] using h.successors oldBlock hblock dst
      (by simpa only [block, successors_terminator] using hd)
  · intro b id hb
    have hget : (function f).blocks[id]? = some b := by simpa using List.mk_mem_zipIdx_iff_getElem?.mp hb
    obtain ⟨old, ho, rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [function, Array.getElem?_map] using hget)
    obtain ⟨ordered, phis⟩ := h.phis old id (List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using ho))
    refine ⟨by simpa [block, List.pairwise_map] using ordered, ?_⟩
    intro ty inputs hi
    obtain ⟨inst, hinst, he⟩ := List.mem_map.mp hi
    cases inst with
    | bin binary => cases binary; cases he
    | phi ty' raw =>
      cases he
      obtain ⟨agree, edges⟩ := phis _ _ hinst
      exact ⟨phi_agree agree, by simpa [List.map_map, Function.comp_def] using predEdges edges⟩

theorem module_domain (h : ∀ f ∈ m.funcs, FunctionDomain f) : ModuleDomain (module m) := by
  refine ⟨?_, ?_⟩
  · simpa only [← production_module] using module_idem m
  · rintro _ hf
    obtain ⟨f, hfin, rfl⟩ := List.mem_map.mp hf
    exact function_domain (h f hfin)

#print axioms module_domain
end Veir.CanonicalSource
