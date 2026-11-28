import Audit.CanonicalMigration.Common

namespace Veir.CanonicalMigration
open LLVMParserProp NameResolutionSketch

theorem resolveValue_map (env : NameEnv) (ty : LLType) (value : Value) :
    resolveValue env ty value = (Old.resolveValue env ty value).map (·.normalize ty) := by
  cases value with
  | localIdent => simp [resolveValue, Old.resolveValue, Option.map_map, Function.comp_def, ResolvedValue.normalize]
  | intConst => rfl
  | boolConst b =>
    by_cases ht : ty = .int 1
    · subst ty; cases b <;> rfl
    · simp [resolveValue, Old.resolveValue, ht]

def binary (b : ResolvedBinary) : ResolvedBinary := match b with
  | .bin op ty lhs rhs => .bin op ty (lhs.normalize ty) (rhs.normalize ty)

theorem resolveBinInst_map (env : NameEnv) (b : BinInst) :
    resolveBinInst env b = (Old.resolveBinInst env b).map binary := by
  simp [resolveBinInst, Old.resolveBinInst, resolveValue_map, binary,
    Option.bind_map, Function.comp_def]

theorem resolveIncoming_map (labels : LabelEnv) (values : NameEnv) (ty : LLType) (input : PhiIncoming) :
    resolveIncoming labels values ty input =
      (Old.resolveIncoming labels values ty input).map (fun e => (e.1, e.2.normalize ty)) := by
  simp [resolveIncoming, Old.resolveIncoming, resolveValue_map, normalize_signed,
    Option.bind_map, Function.comp_def]

theorem resolveInst_map (labels : LabelEnv) (values : NameEnv) (inst : Inst) :
    resolveInst labels values inst = (Old.resolveInst labels values inst).map ResolvedInst.normalizeLiterals := by
  cases inst with
  | bin b =>
    simp [resolveInst, Old.resolveInst, resolveBinInst_map, Option.map_map,
      Function.comp_def, binary, ResolvedInst.normalizeLiterals]
  | phi ty incoming =>
    have inputs := mapM_transport (resolveIncoming_map labels values ty) incoming
    simp [resolveInst, Old.resolveInst, inputs,
      Option.map_map, Function.comp_def, ResolvedInst.normalizeLiterals]

theorem resolveTerminator_map (labels : LabelEnv) (values : NameEnv) (ret : LLType) (term : Terminator) :
    resolveTerminator labels values ret term =
      (Old.resolveTerminator labels values ret term).map (·.normalizeLiterals ret) := by
  cases term <;> simp [resolveTerminator, Old.resolveTerminator, resolveValue_map,
    Option.bind_map, Function.comp_def, ResolvedTerminator.normalizeLiterals]

theorem resolveBlock_map (labels : LabelEnv) (values : NameEnv) (ret : LLType) (b : BasicBlock) :
    resolveBlock labels values ret b = (Old.resolveBlock labels values ret b).map (·.normalizeLiterals ret) := by
  simp [resolveBlock, Old.resolveBlock, resolveInst_map, resolveTerminator_map,
    mapM_map_result, Option.bind_map, Function.comp_def, ResolvedBlock.normalizeLiterals]

theorem resolveFunction_map (ast : FuncDef) :
    resolveFunction ast = (Old.resolveFunction ast).map ResolvedFunction.normalizeLiterals := by
  have blocks labels values ret := mapM_transport (resolveBlock_map labels values ret) ast.blocks
  simp [resolveFunction, Old.resolveFunction, blocks,
    Option.bind_map, Function.comp_def, ResolvedFunction.normalizeLiterals,
    labelBindings, Old.labelBindings, valueBindings, Old.valueBindings, bindings, Old.bindings]

theorem resolveModule_map (ast : Module) :
    resolveModule ast = (Old.resolveModule ast).map ResolvedModule.normalizeLiterals := by
  have functions := mapM_transport resolveFunction_map ast.funcs
  simp [resolveModule, Old.resolveModule, functions,
    Option.map_map, Function.comp_def, ResolvedModule.normalizeLiterals]

#print axioms resolveFunction_map
#print axioms resolveModule_map

end Veir.CanonicalMigration
