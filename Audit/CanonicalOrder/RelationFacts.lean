import Audit.CanonicalOrder.Relations
import Veir.Parser.LLVM.Source.Domain

namespace Veir.LLVMSource.MigrationEquivalence
open LLVMParserProp NameResolutionSketch LLVMSource
variable {f g : ResolvedFunction}

theorem function_ret_eq (h : f.migrationEquiv g) : f.header.retType = g.header.retType := by
  simpa only [ResolvedFunction.migrationEraseLocalNames] using congrArg FuncHeader.retType h.1

theorem function_param_types (h : f.migrationEquiv g) :
    f.header.params.map Param.ty = g.header.params.map Param.ty := by
  simpa only [ResolvedFunction.migrationEraseLocalNames, List.map_map, Function.comp_def] using
    congrArg (fun hdr => hdr.params.map Param.ty) h.1

theorem function_size (h : f.migrationEquiv g) : f.blocks.size = g.blocks.size := by
  simpa using h.2.length_eq

theorem inst_phiType {a b : ResolvedInst} (h : a.migrationEquiv b) : a.phiType = b.phiType := by
  cases a <;> cases b <;> simp_all [ResolvedInst.migrationEquiv, ResolvedInst.phiType]

theorem inst_valid {a b : ResolvedInst} (h : a.migrationEquiv b) (hv : ValidResolvedInst np ni nb b) :
    ValidResolvedInst np ni nb a := by
  cases a <;> cases b <;> simp_all [ResolvedInst.migrationEquiv]
  exact fun p hp => hv p (h.2.mem_iff.mp hp)

theorem instructionType_eq {a b : ResolvedInst} (h : a.migrationEquiv b) : instructionType a = instructionType b := by
  cases a <;> cases b <;> simp_all [ResolvedInst.migrationEquiv, instructionType]

theorem valueType_eq {id : ValueId} (h : f.migrationEquiv g) : f.valueType id = g.valueType id := by
  have hi := h.2.map_eq (fun _ _ hb => hb.1.map_eq (fun _ _ hi => instructionType_eq hi))
  have insts : (f.blocks.toList.flatMap (·.insts)).map instructionType =
      (g.blocks.toList.flatMap (·.insts)).map instructionType := by
    simpa only [List.map_flatMap, List.flatMap_def, List.map_flatten, List.map_map, Function.comp_def] using congrArg List.flatten hi
  cases id with
  | param i => simpa only [ResolvedFunction.valueType, ← List.getElem?_map] using congrArg (fun xs => xs[i]?) (function_param_types h)
  | inst i =>
    have types (fn : ResolvedFunction) : fn.valueType (.inst i) =
        ((fn.blocks.toList.flatMap (·.insts))[i]?).map instructionType := by
      unfold ResolvedFunction.valueType
      congr 1
    rw [types, types, ← List.getElem?_map, ← List.getElem?_map]
    exact congrArg (fun xs => xs[i]?) insts

theorem hasType_eq (h : f.migrationEquiv g) (v : ResolvedValue) : f.HasType ty v ↔ g.HasType ty v := by
  cases v <;> simp [ResolvedFunction.HasType, valueType_eq h]

theorem function_name_eq (h : f.migrationEquiv g) : f.header.name = g.header.name := by
  simpa only [ResolvedFunction.migrationEraseLocalNames] using congrArg FuncHeader.name h.1

end Veir.LLVMSource.MigrationEquivalence
