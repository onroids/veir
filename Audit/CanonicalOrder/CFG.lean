import Audit.CanonicalOrder.Common

namespace Veir.FullCanonicalAudit
open LLVMParserProp NameResolutionSketch LLVMSource LLVMSource.MigrationEquivalence LLVMFrontend
variable {f g : ResolvedFunction} {fi : Nat}

/-- A public spelling of the checker's private location constructor, reduced by `change`. -/
def diagnostic (fi : Nat) (f : ResolvedFunction) (clause : Clause)
    (block instruction : Option Nat := none) : Diagnostic :=
  ⟨clause, fi, f.header.name, block, instruction⟩

theorem diagnostic_eq (h : f.migrationEquiv g) :
    diagnostic fi f clause block instruction = diagnostic fi g clause block instruction := by
  simp only [diagnostic, function_name_eq h]

theorem predecessors_equiv (h : f.migrationEquiv g) : predecessors fi f = predecessors fi g := by
  have initial : f.blocks.map (fun _ => ([] : List BlockId)) = g.blocks.map (fun _ => []) := by
    apply Array.ext'
    simpa only [Array.toList_map] using h.2.map_eq (fun _ _ _ => rfl)
  unfold predecessors
  rw [initial]
  apply foldlM_zip_eq h.2
  intro p a b src hab
  change a.terminator.successors.foldlM (fun p dst =>
      (addPredecessor src dst p).mapError fun _ =>
        diagnostic fi f (if dst == 0 then .entrySuccessor else .successorBounds)
          (some src) (some a.insts.length)) p =
    b.terminator.successors.foldlM (fun p dst =>
      (addPredecessor src dst p).mapError fun _ =>
        diagnostic fi g (if dst == 0 then .entrySuccessor else .successorBounds)
          (some src) (some b.insts.length)) p
  simp only [hab.2, hab.1.length_eq, diagnostic_eq h]

theorem phi_pass_equiv (h : f.migrationEquiv g) (preds : Array (List BlockId)) :
    f.blocks.toList.zipIdx.forM (fun (b, id) =>
      checkPhis (fun c i => diagnostic fi f c (some id) (some i)) preds[id]! b.insts 0) =
    g.blocks.toList.zipIdx.forM (fun (b, id) =>
      checkPhis (fun c i => diagnostic fi g c (some id) (some i)) preds[id]! b.insts 0) := by
  apply forM_zip_eq h.2
  intro a b id hab
  simp only [diagnostic_eq h, checkPhis_equiv hab.1]

theorem checkCFG_equiv (h : f.migrationEquiv g) : checkCFG fi f = checkCFG fi g := by
  have size := function_size h
  have body := phi_pass_equiv (fi := fi) h
  simp only [diagnostic_eq h] at body
  unfold checkCFG
  change (do
    let some entry := f.blocks[0]? | throw (diagnostic fi f .missingEntry)
    if entry.insts.any (fun (i : ResolvedInst) => i.phiType.isSome) then
      throw (diagnostic fi f .entryPhi (some 0) (some (entry.insts.findIdx (fun (i : ResolvedInst) => i.phiType.isSome))))
    let preds ← predecessors fi f
    f.blocks.toList.zipIdx.forM fun (b, id) =>
      checkPhis (fun c i => diagnostic fi f c (some id) (some i)) preds[id]! b.insts 0) = (do
    let some entry := g.blocks[0]? | throw (diagnostic fi g .missingEntry)
    if entry.insts.any (fun (i : ResolvedInst) => i.phiType.isSome) then
      throw (diagnostic fi g .entryPhi (some 0) (some (entry.insts.findIdx (fun (i : ResolvedInst) => i.phiType.isSome))))
    let preds ← predecessors fi g
    g.blocks.toList.zipIdx.forM fun (b, id) =>
      checkPhis (fun c i => diagnostic fi g c (some id) (some i)) preds[id]! b.insts 0)
  simp only [diagnostic_eq h, predecessors_equiv h, body]
  cases hf : f.blocks[0]? <;> cases hg : g.blocks[0]?
  · rfl
  · have hn := Array.getElem?_eq_none_iff.mp hf
    have hs := (Array.getElem?_eq_some_iff.mp hg).1
    omega
  · have hn := Array.getElem?_eq_none_iff.mp hg
    have hs := (Array.getElem?_eq_some_iff.mp hf).1
    omega
  · have paired := h.2.getElem? (by simpa using hf) (by simpa using hg)
    simp only [phi_any paired.1, phi_findIdx paired.1]

#print axioms checkCFG_equiv
end Veir.FullCanonicalAudit
