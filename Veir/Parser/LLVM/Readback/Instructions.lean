import Veir.Parser.LLVM.Readback.Operands

namespace Veir.LLVMReadback
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend Skeleton
attribute [local simp] ok_bind map_ok pure_eq_ok

theorem filterMapM_append_ok {xs ys : List α} {out tail : List β} {g : α → Except ε (Option β)}
    (hx : xs.filterMapM g = .ok out) (hy : ys.filterMapM g = .ok tail) :
    (xs ++ ys).filterMapM g = .ok (out ++ tail) := by
  induction xs generalizing out with
  | nil => cases hx; exact hy
  | cons x xs ih =>
    cases hg : g x with
    | error e => simp [hg, bind, Except.bind] at hx
    | ok value =>
      cases value with
      | none =>
        simp [hg] at hx ⊢
        exact ih hx
      | some value =>
        cases ht : xs.filterMapM g with
        | error e => simp [hg, ht, bind, Except.bind] at hx
        | ok rest =>
          simp [hg, ht] at hx
          subst out
          simp [hg, ih ht]

variable {ctx : WfIRContext OpCode} {p : Placement} {whole : Op} {pre : OpPath} {f : ResolvedFunction}
  (hr : p.Realizes ctx whole) (he : whole.at pre = some (rebase pre (function f)))
include hr he

theorem instruction_read (hd : FunctionDomain f)
    (hv : ValidResolvedInst f.header.params.length (NumInsts f) f.blocks.size inst)
    (hl : OpsAt (function f) b next (instructionOps (definitionLocations f) b next inst)) :
    ∃ out, (slicePointers p pre b next (instructionOps (definitionLocations f) b next inst)).filterMapM
      (reverseInst ctx.raw (functionValue ctx p pre f)) = .ok out ∧
      ResolvesList NormEq out ([inst].filter (·.phiType.isNone)) := by
  cases inst with
  | phi => exact ⟨[], rfl, .nil⟩
  | bin binary => cases binary with
    | bin code ty lhs rhs =>
      have left := operand_read hr he hd hv.1 hl.left.left
      have right := operand_read hr he hd hv.2 (by
        simpa only [Array.length_toList, literalOps_size] using hl.left.right)
      have skipLeft := literals_skipped hr he (val := functionValue ctx p pre f) hl.left.left
      have skipRight := literals_skipped hr he (val := functionValue ctx p pre f) hl.left.right
      have last := hl.right 0 _ rfl
      have op := embedded_operation hr he last
      let decoded : ResolvedInst := .bin (.bin code ty (storedValue ty lhs) (storedValue ty rhs))
      refine ⟨[decoded], ?_, ?_⟩
      · simp only [instructionOps, slicePointers_append]
        apply filterMapM_append_ok (filterMapM_append_ok skipLeft skipRight)
        cases code
        all_goals
          dsimp only at op
          simp only [Nat.add_zero, List.length_append, Array.length_toList, literalOps_size] at op
          rw (transparency := .default) [rebase_leaf] at op
          have hc := op.code
          have ht := op.results
          have ho := op.operands
          have hp := dialect_properties op.code op.properties
          simp only [leaf, Skeleton.Operation.label] at hc ht ho hp
          simp only [slicePointers, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil]
          simp [reverseInst, reverseBinOp, reverseBinary, hc, ht, ho, reverseIntType_lowerType,
            left, right, decoded, hp, literalOps_size, ofDialect, HasDialect.inject, HasDialect.ofDialectProperties]
      · have hl := storedValue_decodes ty lhs
        have hr := storedValue_decodes ty rhs
        simp only [Decodes] at hl hr
        simp [decoded, NormEq, ResolvedInst.phiType, ResolvedInst.normalizeLiterals, hl, hr]

theorem instructions_read (hd : FunctionDomain f)
    (hv : ∀ inst ∈ insts, ValidResolvedInst f.header.params.length (NumInsts f) f.blocks.size inst)
    (hl : OpsAt (function f) b next (instructions (definitionLocations f) b insts next).2) :
    ∃ out, (slicePointers p pre b next (instructions (definitionLocations f) b insts next).2).filterMapM
      (reverseInst ctx.raw (functionValue ctx p pre f)) = .ok out ∧
      ResolvesList NormEq out (insts.filter (·.phiType.isNone)) := by
  induction insts generalizing next with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons inst rest ih =>
    obtain ⟨head, hh, hhead⟩ := instruction_read hr he hd (hv inst List.mem_cons_self) hl.left
    obtain ⟨tail, ht, htail⟩ := ih (fun i hi => hv i (List.mem_cons_of_mem _ hi)) (by
      simpa only [instructionOps_length] using hl.right)
    refine ⟨head ++ tail, ?_, ?_⟩
    · simp only [instructions, slicePointers_append, instructionOps_length]
      exact filterMapM_append_ok hh ht
    · simpa only [← List.filter_append, List.singleton_append] using ResolvesList.append hhead htail

end Veir.LLVMReadback
