import Experiment.LLVM.Definitions
import Veir.Parser.LoweringIso

namespace Veir.SkeletonPrototype.LLVMGraphBridge

open LLVMParserProp NameResolutionSketch LLVMLowering LLVMLowering.Unique
open LLVMFrontend (bodyBlock literalOpCount)
open LLVMFrontend (tileSize blockDefinitions definitionLocations sourceReference)

/-- Read the existing ordered chains. Invalid addresses have arbitrary defaults;
the supported function has one region and only leaf operations in its blocks. -/
noncomputable def functionPlacement (ctx : WfIRContext OpCode) (root : OperationPtr) : Placement where
  operation path := match path with
    | [] => root
    | step :: _ => (opsOf ctx (bodyOf ctx root)[step.block]!)[step.operation]!
  region _ := regOf ctx root
  block path := (bodyOf ctx root)[path.index]!

theorem placement_block (hb : (bodyOf ctx root)[i]? = some b) :
    (functionPlacement ctx root).block (bodyBlock [] i) = b := by
  exact List.getElem!_of_getElem? hb

theorem placement_operation (hb : (bodyOf ctx root)[i]? = some b)
    (ho : (opsOf ctx b)[j]? = some op) :
    (functionPlacement ctx root).operation ((bodyBlock [] i).child j) = op := by
  simp [functionPlacement, bodyBlock, BlockPath.child,
    List.getElem!_eq_getElem?_getD, hb, ho]

theorem operandTile_count (h : OperandTile ctx values ty value ptr cs) :
    cs.length = literalOpCount value := by
  simpa only [show operandWidth value = literalOpCount value by cases value <;> rfl]
    using Unique.OperandTile.length h

/-- The only local identity lemma. The old argument/tile relations supply the
values; the placement hypotheses merely read ordered block/operation positions. -/
theorem scan_identity {p : Placement} (insts : List ResolvedInst)
    (ht : ResolvesList (LowersResolvedInstTile ctx values) (insts.zipIdx offset) tiles)
    (ha : ResolvesList (fun row v => values (.inst row.2) = some v)
      ((insts.zipIdx offset).filter fun row => row.1.phiType ≠ none) args)
    (harg : ∀ (j : Nat) (v : ValuePtr), args[j]? = some v → v = .blockArgument ⟨dst, arg + j⟩)
    (hb : p.block address = dst)
    (ho : ∀ j op, (before ++ tiles.flatten ++ term)[j]? = some op →
      p.operation (address.child j) = op) :
    (blockDefinitions address insts arg before.length).map (fun ref => some (p.value ref)) =
      (insts.zipIdx offset).map (fun row => values (.inst row.2)) := by
  induction insts generalizing offset arg before tiles args with
  | nil => cases ht; rfl
  | cons inst rest ih =>
    simp only [List.zipIdx_cons] at ht ha ⊢
    cases ht with
    | cons htile hrest =>
      cases inst with
      | phi ty incoming =>
        have htile : _ = [] := htile
        subst htile
        simp only [List.filter_cons, ResolvedInst.phiType, ne_eq,
          reduceCtorEq, not_false_eq_true, decide_true, ite_true] at ha
        cases ha with
        | cons hvalue hargs =>
          have head := harg 0 _ rfl
          simp only [Nat.add_zero] at head
          have tail := ih (arg := arg + 1) (before := before) hrest hargs
            (fun j v hv => by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using harg (j + 1) v hv)
            (by simpa using ho)
          simp only [blockDefinitions, List.map_cons, List.cons.injEq]
          exact ⟨by simp [Placement.value, hb, ← head, hvalue], tail⟩
      | bin binary => cases binary with
        | bin code ty lhs rhs =>
          simp only [List.filter_cons, ResolvedInst.phiType, ne_eq,
            not_true_eq_false, decide_false] at ha
          obtain ⟨l, r, lc, rc, op, rfl, hl, hr, hvalue, _⟩ := htile
          let tile := lc ++ rc ++ [op]
          have hn : (before ++ tile).length = before.length +
              tileSize (.bin (.bin code ty lhs rhs)) := by
            simp [tile, tileSize, operandTile_count hl, operandTile_count hr, Nat.add_assoc]
          have hi : before.length + tileSize (.bin (.bin code ty lhs rhs)) - 1 =
              (before ++ lc ++ rc).length := by
            simp [tileSize, operandTile_count hl, operandTile_count hr]
          have hposition : p.operation (address.child (before.length +
              tileSize (.bin (.bin code ty lhs rhs)) - 1)) = op := by
            rw [hi]
            apply ho
            simp [List.append_assoc]
          have tail := ih (before := before ++ tile) hrest ha harg
            (by simpa [tile, List.append_assoc] using ho)
          simp only [blockDefinitions, List.map_cons, List.cons.injEq]
          refine ⟨?_, ?_⟩
          · simpa [Placement.value, hposition, OperationPtr.getResult] using hvalue.symm
          · simpa only [hn] using tail

end Veir.SkeletonPrototype.LLVMGraphBridge
