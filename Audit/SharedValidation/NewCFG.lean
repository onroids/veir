import Audit.SharedValidation.Frozen
import Audit.SharedValidation.Effects

/-! New-side only: one source failure traversal agrees with the frozen located traversal. -/
namespace Veir.SharedValidationAudit.NewCFG
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend

def render (fi : Nat) (f : ResolvedFunction) (e : Failure) : Diagnostic :=
  Frozen.located fi f e.clause e.block e.instruction

theorem phi_exact (insts : List ResolvedInst) (next : Nat) :
    (LLVMSource.checkPhi preds insts next).mapError
      (fun e => Frozen.located fi f e.clause (some bid) e.instruction) =
    Frozen.checkPhis (fun clause inst => Frozen.located fi f clause (some bid) (some inst)) preds insts next := by
  induction insts generalizing next with
  | nil => rfl
  | cons i rest ih =>
    cases i with
    | bin => simp only [LLVMSource.checkPhi, Frozen.checkPhis]; split <;> rfl
    | phi =>
      simp only [LLVMSource.checkPhi, Frozen.checkPhis]
      split
      · split
        · exact ih _
        · rfl
      · rfl

theorem add_exact (src dst : BlockId) (p : Array (List BlockId)) :
    (LLVMSource.addPredecessor src dst p).mapError
      (fun e => Frozen.located fi f e.clause (some src) (some next)) =
    (Frozen.addPredecessor src dst p).mapError
      (fun _ => Frozen.located fi f (if dst == 0 then .entrySuccessor else .successorBounds)
        (some src) (some next)) := by
  by_cases hd : dst = 0
  · subst dst; rfl
  · cases hp : p[dst]? <;> simp [LLVMSource.addPredecessor, Frozen.addPredecessor, hd, hp, Except.mapError] <;> rfl

theorem predecessors_exact (fi : Nat) (f : ResolvedFunction) :
    (LLVMSource.collectBlockPredecessors f.blocks.toList.zipIdx (f.blocks.map fun _ => [])).mapError
      (render fi f) = Frozen.predecessors fi f := by
  unfold LLVMSource.collectBlockPredecessors Frozen.predecessors
  apply foldlM_mapError
  intro p pair
  rcases pair with ⟨block, src⟩
  rw [mapError_mapError]
  change (block.terminator.successors.foldlM (fun p dst => LLVMSource.addPredecessor src dst p) p).mapError
      (fun e => Frozen.located fi f e.clause (some src) (some block.insts.length)) = _
  apply foldlM_mapError
  intro q dst
  exact add_exact src dst q

/-- Exact first clause, message and full source location, without a validity premise. -/
theorem checkCFG_exact (fi : Nat) (f : ResolvedFunction) :
    LLVMFrontend.checkCFG fi f = Frozen.checkCFG fi f := by
  change (LLVMSource.checkBlocks f).mapError (render fi f) = Frozen.checkCFG fi f
  unfold LLVMSource.checkBlocks Frozen.checkCFG
  cases he : f.blocks[0]? with
  | none => rfl
  | some entry =>
    dsimp only
    split
    · rfl
    · rw [mapError_bind, predecessors_exact]
      apply congrArg (fun k => Frozen.predecessors fi f >>= k)
      funext preds
      apply forM_mapError
      intro pair
      rcases pair with ⟨block, bid⟩
      rw [mapError_mapError]
      exact phi_exact block.insts 0

#print axioms checkCFG_exact
end Veir.SharedValidationAudit.NewCFG
