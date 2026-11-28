import Audit.CanonicalSource.Domain
import Audit.CanonicalSource.RawExpansion

/-! External migration evidence: canonicalization changes no expansion tree,
even on raw source outside the validated domain. No allocator facts are used. -/
namespace Veir.CanonicalSource
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend Skeleton

@[simp] theorem function_header (f : ResolvedFunction) : (function f).header = f.header := rfl
@[simp] theorem function_blocks (f : ResolvedFunction) :
    (function f).blocks = f.blocks.map (block f.header.retType) := rfl

@[simp] theorem literalCount_value (ty : LLType) (v : ResolvedValue) :
    literalOpCount (value ty v) = literalOpCount v := by cases ty; cases v <;> rfl

@[simp] theorem operandReference_value (ty : LLType) (v : ResolvedValue) :
    operandReference defs b next (value ty v) = operandReference defs b next v := by
  cases ty; cases v <;> rfl

@[simp] theorem literalOps_value (ty : LLType) (v : ResolvedValue) :
    literalOps ty (value ty v) = literalOps ty v := by
  cases ty; cases v <;> simp only [value, literalOps, constant, attribute_normalize]

@[simp] theorem tileSize_instruction (i : ResolvedInst) : tileSize (instruction i) = tileSize i := by
  cases i with
  | phi => rfl
  | bin b => cases b; simp only [instruction, tileSize, literalCount_value]

@[simp] theorem instructionOps_instruction (i : ResolvedInst) :
    instructionOps defs b next (instruction i) = instructionOps defs b next i := by
  cases i with
  | phi => rfl
  | bin binary => cases binary; simp only [instruction, instructionOps,
      literalCount_value, literalOps_value, operandReference_value]

@[simp] theorem blockDefinitions_map (xs : List ResolvedInst) :
    blockDefinitions b (xs.map instruction) arg next = blockDefinitions b xs arg next := by
  induction xs generalizing arg next with
  | nil => rfl
  | cons i xs ih =>
    cases i with
    | phi => simp only [List.map_cons, instruction, blockDefinitions, ih]
    | bin binary => cases binary; simp only [List.map_cons, instruction, blockDefinitions,
        tileSize, literalCount_value, ih]

@[simp] theorem instructions_map (xs : List ResolvedInst) :
    instructions defs b (xs.map instruction) next = instructions defs b xs next := by
  induction xs generalizing next with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons, instructions, tileSize_instruction,
      instructionOps_instruction, ih]

@[simp] theorem definitionLocations_function (f : ResolvedFunction) :
    definitionLocations (function f) = definitionLocations f := by
  simp [definitionLocations, block, List.zipIdx_map, List.flatMap_map]

def input (p : LLType × ResolvedValue) : LLType × ResolvedValue := (p.1, value p.1 p.2)

theorem lookup_value (xs : List (BlockId × ResolvedValue)) :
    (xs.map fun p => (p.1, value ty p.2)).lookup src = (xs.lookup src).map (value ty) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨key, val⟩ := p
    cases he : src == key <;> simp [List.lookup_cons, he, ih]

theorem selectPhiInputs_map (xs : List ResolvedInst) :
    selectPhiInputs src (xs.map instruction) = (selectPhiInputs src xs).map (List.map input) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases i with
    | bin => exact ih
    | phi ty incoming =>
      simp only [List.map_cons, instruction, selectPhiInputs, lookup_value, ih]
      cases incoming.lookup src <;> cases selectPhiInputs src xs <;> rfl

@[simp] theorem edgeInputs_function (f : ResolvedFunction) :
    edgeInputs (function f) src dst = (edgeInputs f src dst).map input := by
  cases hb : f.blocks[dst]? with
  | none => simp [edgeInputs, function, hb]
  | some b =>
    cases hs : selectPhiInputs src b.insts <;>
      simp [edgeInputs, function, hb, block, selectPhiInputs_map, hs]

@[simp] theorem operands_map (xs : List (LLType × ResolvedValue)) :
    operands defs b (xs.map input) next = operands defs b xs next := by
  induction xs generalizing next with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨ty, v⟩ := p
    simp only [List.map_cons, input, operands, literalCount_value, literalOps_value,
      operandReference_value, ih]

@[simp] theorem terminatorOps_terminator (f : ResolvedFunction) (t : ResolvedTerminator) :
    terminatorOps (function f) defs src next (terminator f.header.retType t) =
      terminatorOps f defs src next t := by
  cases t <;> simp only [terminator, terminatorOps, function_header, literalOps_value,
    literalCount_value, operandReference_value, edgeInputs_function, operands_map]

theorem block_block (f : ResolvedFunction) (b : ResolvedBlock) :
    LLVMFrontend.block (function f) defs (block f.header.retType b) idx =
      LLVMFrontend.block f defs b idx := by
  simp only [LLVMFrontend.block, block, instructions_map, List.filterMap_map,
    Function.comp_def, phiType_instruction, terminatorOps_terminator, function_header]

theorem function_expansion (f : ResolvedFunction) :
    LLVMFrontend.function (function f) = LLVMFrontend.function f := by
  simp only [LLVMFrontend.function, definitionLocations_function]
  simp [List.zipIdx_map, List.map_map, Function.comp_def, block_block]

theorem rawExpansion_normalize (m : ResolvedModule) : rawExpansion (module m) = rawExpansion m := by
  simp [rawExpansion, module, List.zipIdx_map, List.map_map, Function.comp_def, function_expansion]

/-- Actual maintained canonical source covers precisely the old structural graph
range, including arbitrary restrictions on retained headers. -/
theorem maintained_expansion_range (P : List FuncHeader → Prop) (R : Op → Prop) :
    (∃ m : ResolvedModule, (∀ f ∈ m.funcs, FunctionDomain f) ∧
      R (rawExpansion m) ∧ P (m.funcs.map (·.header))) ↔
      ∃ m : ValidatedModule, R (expand m) ∧ P (m.val.funcs.map (·.header)) := by
  constructor
  · rintro ⟨m, hm, hr, hp⟩
    refine ⟨⟨module m, module_domain hm⟩, ?_, ?_⟩
    · simpa only [expansion_link, rawExpansion_normalize] using hr
    · simpa only [module, function, List.map_map, Function.comp_def] using hp
  · rintro ⟨m, hr, hp⟩
    exact ⟨m.val, m.property.functions, (expansion_link m) ▸ hr, hp⟩

#print axioms function_expansion
#print axioms rawExpansion_normalize
#print axioms maintained_expansion_range
end Veir.CanonicalSource
