import Veir.Parser.LLVM.Readback.Phis
import Veir.Parser.LLVM.Readback.Inversion

namespace Veir.LLVMReadback
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend Skeleton
attribute [local simp] ok_bind map_ok pure_eq_ok

/-- The literal spelling returned by the unchanged decoder. For i1, stored 1
normalizes to -1; claiming exact normalized output would be incorrect. -/
def storedValue (ty : LLType) : ResolvedValue → ResolvedValue
  | .ref id => .ref id
  | .intConst n => let .int width := ty; .intConst (IntegerAttr.ofInt n (.signless width)).value

theorem storedValue_decodes (ty : LLType) (v : ResolvedValue) : Decodes ty (storedValue ty v) v := by
  cases v with
  | ref => rfl
  | intConst n => cases ty; exact normalize_ofInt _ _

/-- These are precisely the ID map and operand reader inside reverseFunction. -/
abbrev functionIds (ctx : WfIRContext OpCode) (p : Placement) (pre : OpPath) (f : ResolvedFunction) :=
  reverseValueIds ctx.raw (p.block (bodyBlock pre 0)) (bodyRows p pre f)

abbrev functionValue (ctx : WfIRContext OpCode) (p : Placement) (pre : OpPath) (f : ResolvedFunction) :=
  reverseOperand ctx.raw (functionIds ctx p pre f)

/-- Existing structural positions of a slice, with its starting index retained. -/
def slicePointers (p : Placement) (pre : OpPath) (b : BlockPath) (next : Nat) (ops : List Op) : List OperationPtr :=
  (ops.zipIdx next).map fun row => p.operation (pre ++ b.child row.2)

theorem slicePointers_append : slicePointers p pre b next (xs ++ ys) =
    slicePointers p pre b next xs ++ slicePointers p pre b (next + xs.length) ys := by
  simp [slicePointers, List.zipIdx_append]

theorem slicePointers_placed (p : Placement) (pre : OpPath) (i : Nat) (ops : List Op) :
    slicePointers p pre (bodyBlock [] i) 0 ops = placedOps p (bodyBlock pre i) ops := by
  simp [slicePointers, placedOps, bodyBlock, BlockPath.child]

theorem rebase_leaf (pre : OpPath) (code : Llvm) (props : propertiesOf code)
    (results : Array TypeAttr) (operands : Array ValueRef) (successors : Array BlockPath) :
    rebase pre (leaf code props results operands successors) =
      leaf code props results (operands.map (ValueRef.prefixed pre)) (successors.map (BlockPath.prefixed pre)) := by
  simp [leaf, rebase_mk]

theorem dialect_properties {raw : IRContext OpCode} {op : OperationPtr} {code : Llvm} {props : propertiesOf code}
    (hc : op.getOpType! raw = ofDialect OpCode code)
    (hp : op.getProperties! raw (ofDialect OpCode code) = HasDialect.ofDialectProperties OpCode code props) :
    op.getProperties! raw code = props := by
  unfold OperationPtr.getOpType! at hc
  unfold OperationPtr.getProperties! at hp ⊢
  simp only [ofDialect_hasDialectRefl, hc, dite_true] at hp ⊢
  exact (congrArg (HasDialect.toDialectProperties code) hp).trans
    (HasDialect.toDialectProperties_ofDialectProperties ..)

variable {ctx : WfIRContext OpCode} {p : Placement} {whole : Op} {pre : OpPath} {f : ResolvedFunction}
  (hr : p.Realizes ctx whole) (he : whole.at pre = some (rebase pre (function f)))
include hr he

theorem embedded_operation (ho : (function f).at path = some op) :
    OperationRealizes ctx p (pre ++ path) (rebase pre op) := by
  apply hr.operations
  rw [Skeleton.Operation.at_append, he]
  simp only [Option.bind_some, rebase_at, ho, Option.map_some]

theorem literal_observation (hl : OpsAt (function f) b next (literalOps ty (.intConst n)).toList) :
    OperationRealizes ctx p (pre ++ b.child next) (rebase pre (constant ty n)) := by
  apply embedded_operation hr he
  simpa only [Nat.add_zero] using hl 0 (constant ty n) rfl

theorem operand_read (hd : FunctionDomain f)
    (hv : ValidResolvedValue f.header.params.length (NumInsts f) value)
    (hl : OpsAt (function f) b next (literalOps ty value).toList) :
    functionValue ctx p pre f (p.value ((operandReference (definitionLocations f) b next value).prefixed pre)) =
      .ok (storedValue ty value) := by
  cases value with
  | ref id => simp [functionValue, functionIds, reverseOperand, operandReference, storedValue,
      source_ids hr he hd hv]
  | intConst n =>
    cases ty with
    | int width =>
      have hc := literal_observation hr he hl
      simp only [constant] at hc
      rw (transparency := .default) [rebase_leaf] at hc
      have code : (p.operation (pre ++ b.child next)).getOpType! ctx.raw = .llvm .mlir__constant := by
        exact hc.code
      have props : (p.operation (pre ++ b.child next)).getProperties! ctx.raw Llvm.mlir__constant =
          { value := .integer (IntegerAttr.ofInt n (.signless width)) } := by
        exact dialect_properties hc.code hc.properties
      have absent := constant_not_numbered (entry := p.block (bodyBlock pre 0)) (body := bodyRows p pre f) code
      simp only [OperationPtr.getResult] at absent
      simp [functionValue, functionIds, operandReference, ValueRef.prefixed, Placement.value,
        reverseOperand, absent, code, props, storedValue]

theorem literals_skipped (hl : OpsAt (function f) b next (literalOps ty value).toList) :
    (slicePointers p pre b next (literalOps ty value).toList).filterMapM
      (reverseInst ctx.raw val) = .ok [] := by
  cases value with
  | ref => rfl
  | intConst n =>
    have hc := literal_observation hr he hl
    have code : (p.operation (pre ++ b.child next)).getOpType! ctx.raw = .llvm .mlir__constant := by
      cases ty with
      | int width =>
        simp only [constant] at hc
        rw (transparency := .default) [rebase_leaf] at hc
        exact hc.code
    simp [literalOps, slicePointers, List.zipIdx_cons, reverseInst_const code]

end Veir.LLVMReadback
