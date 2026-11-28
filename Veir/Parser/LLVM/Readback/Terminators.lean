import Veir.Parser.LLVM.Readback.Edges

namespace Veir.LLVMReadback
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend Skeleton
attribute [local simp] ok_bind map_ok pure_eq_ok

theorem bodyBlock_prefixed (pre : OpPath) (i : Nat) :
    (bodyBlock [] i).prefixed pre = bodyBlock pre i := by simp [bodyBlock, BlockPath.prefixed]

variable {ctx : WfIRContext OpCode} {p : Placement} {whole : Op} {pre : OpPath} {f : ResolvedFunction}
  (hr : p.Realizes ctx whole) (he : whole.at pre = some (rebase pre (function f)))
include hr he

theorem terminator_read (hd : FunctionDomain f) (hb : f.blocks[src]? = some source)
    (hl : OpsAt (function f) (bodyBlock [] src) next
      (terminatorOps f (definitionLocations f) src next source.terminator)) :
    ∃ before last, slicePointers p pre (bodyBlock [] src) next
        (terminatorOps f (definitionLocations f) src next source.terminator) = before ++ [last] ∧
      before.filterMapM (reverseInst ctx.raw (functionValue ctx p pre f)) = .ok [] ∧
      ∃ decoded, reverseTerminator ctx.raw (functionBlockIds p pre f) (functionValue ctx p pre f) last = .ok decoded ∧
        TermDecodes f src source.terminator decoded := by
  have hv := (hd.references source (LLVMSource.mem_of_get hb)).2
  cases ht : source.terminator with
  | ret value =>
    rw [ht] at hl hv
    have valueRead := operand_read hr he hd hv hl.left
    have skipped := literals_skipped hr he (val := functionValue ctx p pre f) hl.left
    have op := embedded_operation hr he (hl.right 0 _ rfl)
    rw (transparency := .default) [rebase_leaf] at op
    have code := op.code
    have operands := op.operands
    have successors := op.successors
    simp only [leaf, Skeleton.Operation.label, Nat.add_zero] at code operands successors
    refine ⟨_, p.operation (pre ++ (bodyBlock [] src).child (next + (literalOps f.header.retType value).toList.length)),
      ?_, skipped, (.ret (storedValue f.header.retType value), []), ?_, ?_⟩
    · simp [terminatorOps, slicePointers, List.zipIdx_append, List.zipIdx_cons]
    · simp only [reverseTerminator, code, operands, successors]
      simp [valueRead, ofDialect, HasDialect.inject]
    · refine ⟨?_, rfl, by simp⟩
      exact congrArg ResolvedTerminator.ret (storedValue_decodes _ _)
  | br dst =>
    rw [ht] at hl
    have successor : dst ∈ source.terminator.successors := by simp [ht, ResolvedTerminator.successors]
    obtain ⟨edge, read, same, args, _⟩ := edge_read hr he hd hb successor hl.left
    obtain ⟨_, skipped⟩ := operands_read hr he hd
      (fun input hm => (edgeInputs_valid hd hb successor).2 input hm |>.1) hl.left
    have op := embedded_operation hr he (hl.right 0 _ rfl)
    rw (transparency := .default) [rebase_leaf] at op
    have code := op.code
    have operands := op.operands
    have successors := op.successors
    simp only [leaf, Skeleton.Operation.label, Nat.add_zero] at code operands successors
    refine ⟨_, p.operation (pre ++ (bodyBlock [] src).child (next +
      (LLVMFrontend.operands (definitionLocations f) (bodyBlock [] src) (edgeInputs f src dst) next).2.2.length)),
      ?_, skipped, (.br edge.1, [edge]), ?_, ?_⟩
    · simp [terminatorOps, slicePointers, List.zipIdx_append, List.zipIdx_cons]
    · simp only [reverseTerminator, code, operands, successors]
      simp [bodyBlock_prefixed, ofDialect, HasDialect.inject, Function.comp_def, read]
    · exact ⟨by simp [ResolvedTerminator.normalizeLiterals, same], by simp [same, ResolvedTerminator.successors], by simpa using args⟩
  | condBr condition yes no =>
    rw [ht] at hl hv
    have yesSuccessor : yes ∈ source.terminator.successors := by simp [ht, ResolvedTerminator.successors]
    have noSuccessor : no ∈ source.terminator.successors := by simp [ht, ResolvedTerminator.successors]
    have conditionRead := operand_read hr he hd hv.1 hl.left.left.left
    have conditionSkip := literals_skipped hr he (val := functionValue ctx p pre f) hl.left.left.left
    have yesAt : OpsAt (function f) (bodyBlock [] src) (next + literalOpCount condition)
        (operands (definitionLocations f) (bodyBlock [] src) (edgeInputs f src yes)
          (next + literalOpCount condition)).2.2 := by
      simpa only [Array.length_toList, literalOps_size] using hl.left.left.right
    have noAt : OpsAt (function f) (bodyBlock [] src)
        (operands (definitionLocations f) (bodyBlock [] src) (edgeInputs f src yes)
          (next + literalOpCount condition)).1
        (operands (definitionLocations f) (bodyBlock [] src) (edgeInputs f src no)
          (operands (definitionLocations f) (bodyBlock [] src) (edgeInputs f src yes)
            (next + literalOpCount condition)).1).2.2 := by
      simpa only [List.length_append, Array.length_toList, literalOps_size, operands_finish, Nat.add_assoc] using hl.left.right
    obtain ⟨yesEdge, yesRead, yesSame, yesArgs, yesCount⟩ := edge_read hr he hd hb yesSuccessor yesAt
    obtain ⟨noEdge, noRead, noSame, noArgs, noCount⟩ := edge_read hr he hd hb noSuccessor noAt
    obtain ⟨_, yesSkip⟩ := operands_read hr he hd
      (fun input hm => (edgeInputs_valid hd hb yesSuccessor).2 input hm |>.1) yesAt
    obtain ⟨_, noSkip⟩ := operands_read hr he hd
      (fun input hm => (edgeInputs_valid hd hb noSuccessor).2 input hm |>.1) noAt
    have skipped := filterMapM_append_ok (filterMapM_append_ok conditionSkip yesSkip) noSkip
    have op := embedded_operation hr he (hl.right 0 _ rfl)
    rw (transparency := .default) [rebase_leaf] at op
    have code := op.code
    have operands := op.operands
    have successors := op.successors
    have props := dialect_properties op.code op.properties
    simp only [leaf, Skeleton.Operation.label, Nat.add_zero] at code operands successors props
    let ys := LLVMFrontend.operands (definitionLocations f) (bodyBlock [] src) (edgeInputs f src yes) (next + literalOpCount condition)
    let ns := LLVMFrontend.operands (definitionLocations f) (bodyBlock [] src) (edgeInputs f src no) ys.1
    refine ⟨_, p.operation (pre ++ (bodyBlock [] src).child (next +
      ((literalOps (.int 1) condition).toList ++ ys.2.2 ++ ns.2.2).length)),
      ?_, skipped, (.condBr (storedValue (.int 1) condition) yesEdge.1 noEdge.1, [yesEdge, noEdge]), ?_, ?_⟩
    · simp [terminatorOps, slicePointers, List.zipIdx_cons,
        literalOps_size, operands_finish, List.zipIdx_append, Nat.add_assoc, ys, ns]
    · dsimp only [ys, ns]
      simp only [reverseTerminator, code, operands, successors, props]
      simp [bodyBlock_prefixed, ofDialect, HasDialect.inject, HasDialect.ofDialectProperties,
        ← yesCount, ← noCount, conditionRead, Function.comp_def, yesRead, noRead]
    · refine ⟨?_, by simp [yesSame, noSame, ResolvedTerminator.successors], by simp [yesArgs, noArgs]⟩
      simpa only [ResolvedTerminator.normalizeLiterals, yesSame, noSame] using
        congrArg (fun v => ResolvedTerminator.condBr v yes no) (storedValue_decodes (.int 1) condition)

end Veir.LLVMReadback
