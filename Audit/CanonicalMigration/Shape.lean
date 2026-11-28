import Audit.CanonicalMigration.OldValidator
import Audit.CanonicalMigration.Common

namespace Veir.CanonicalMigration.Shape
open LLVMParserProp NameResolutionSketch LLVMSource

@[simp] theorem header (f : ResolvedFunction) : f.normalizeLiterals.header = f.header := rfl
theorem blocks (f : ResolvedFunction) : f.normalizeLiterals.blocks =
    f.blocks.map (·.normalizeLiterals f.header.retType) := rfl

@[simp] theorem phiType (i : ResolvedInst) : i.normalizeLiterals.phiType = i.phiType := by
  cases i <;> rfl

@[simp] theorem successors (ret : LLType) (t : ResolvedTerminator) :
    (t.normalizeLiterals ret).successors = t.successors := by cases t <;> rfl

@[simp] theorem block_length (b : ResolvedBlock) (ret : LLType) :
    (b.normalizeLiterals ret).insts.length = b.insts.length := by
  simp only [ResolvedBlock.normalizeLiterals, List.length_map]

theorem flatten (f : ResolvedFunction) :
    f.normalizeLiterals.blocks.toList.flatMap (·.insts) =
      (f.blocks.toList.flatMap (·.insts)).map ResolvedInst.normalizeLiterals := by
  simp only [ResolvedFunction.normalizeLiterals, Array.toList_map, ResolvedBlock.normalizeLiterals,
    List.flatMap_map, List.map_flatMap]

@[simp] theorem flatten_length (f : ResolvedFunction) :
    (f.normalizeLiterals.blocks.toList.flatMap (·.insts)).length =
      (f.blocks.toList.flatMap (·.insts)).length := by rw [flatten, List.length_map]

@[simp] theorem valid_value : ValidResolvedValue np ni (v.normalize ty) ↔ ValidResolvedValue np ni v := by
  cases ty; cases v <;> rfl

@[simp] theorem valid_inst : ValidResolvedInst np ni nb i.normalizeLiterals ↔ ValidResolvedInst np ni nb i := by
  cases i with
  | bin b => cases b; simp only [ResolvedInst.normalizeLiterals, ValidResolvedInst, valid_value]
  | phi ty inputs =>
    simp only [ResolvedInst.normalizeLiterals, ValidResolvedInst, List.mem_map, forall_exists_index, and_imp]
    constructor
    · intro h p hp; exact ⟨(h _ p hp rfl).1, valid_value.mp (h _ p hp rfl).2⟩
    · rintro h _ p hp rfl; exact ⟨(h p hp).1, valid_value.mpr (h p hp).2⟩

@[simp] theorem valid_term : ValidResolvedTerminator np ni nb (t.normalizeLiterals ret) ↔
    ValidResolvedTerminator np ni nb t := by
  cases t <;> simp only [ResolvedTerminator.normalizeLiterals, ValidResolvedTerminator, valid_value]

def instType : ResolvedInst → LLType
  | .bin (.bin _ ty _ _) | .phi ty _ => ty

@[simp] theorem instType_normalize (i : ResolvedInst) : instType i.normalizeLiterals = instType i := by
  cases i with
  | bin b => cases b; rfl
  | phi => rfl

@[simp] theorem valueType (f : ResolvedFunction) (id : ValueId) :
    f.normalizeLiterals.valueType id = f.valueType id := by
  cases id with
  | param => rfl
  | inst i =>
    have types (g : ResolvedFunction) : g.valueType (.inst i) =
        ((g.blocks.toList.flatMap (·.insts)).map instType)[i]? := by
      simp only [List.getElem?_map, ResolvedFunction.valueType]
      rfl
    rw [types, types, flatten]
    simp only [List.map_map, Function.comp_def, instType_normalize]

@[simp] theorem hasType (f : ResolvedFunction) (ty : LLType) (v : ResolvedValue) :
    f.normalizeLiterals.HasType ty (v.normalize ty) ↔ f.HasType ty v := by
  cases ty; cases v <;> simp [ResolvedValue.normalize, ResolvedFunction.HasType]

@[simp] theorem phiTyped (f : ResolvedFunction) (i : ResolvedInst) :
    PhiInstructionTyped f.normalizeLiterals i.normalizeLiterals ↔ PhiInstructionTyped f i := by
  cases i <;> simp only [PhiInstructionTyped, ResolvedInst.normalizeLiterals, List.forall_mem_map, hasType]

@[simp] theorem condTyped (f : ResolvedFunction) (t : ResolvedTerminator) :
    ConditionTyped f.normalizeLiterals (t.normalizeLiterals f.header.retType) ↔ ConditionTyped f t := by
  cases t <;> simp [ConditionTyped, ResolvedTerminator.normalizeLiterals]

end Veir.CanonicalMigration.Shape
