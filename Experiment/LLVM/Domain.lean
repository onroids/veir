import Experiment.LLVM.Expansion
import Veir.Parser.LoweringComplete

namespace Veir.SkeletonPrototype.LLVMExpansion

open LLVMParserProp NameResolutionSketch LLVMLowering

/-- Proposed domain for a future total expansion API. All clauses describe source
structure or reference types, independently of expansion/allocation success.
Binary and return reference-type equality, dominance, names and positive widths
are deliberately absent: the current lowering does not enforce those policies. -/
structure FunctionDomain (f : ResolvedFunction) : Prop where
  references : ValidResolvedFunction f
  entry : ∃ b, f.blocks[0]? = some b ∧ ∀ i ∈ b.insts, i.phiType = none
  successors : ∀ b ∈ f.blocks.toList, ∀ dst ∈ b.terminator.successors,
    dst ≠ 0 ∧ dst < f.blocks.size
  phis : ∀ b id, (b, id) ∈ f.blocks.toList.zipIdx →
    b.insts.Pairwise (fun earlier later => later.phiType ≠ none → earlier.phiType ≠ none) ∧
    ∀ ty incoming, ResolvedInst.phi ty incoming ∈ b.insts →
      PhiInputsAgree incoming ∧ HasPredEdges f id (incoming.map Prod.fst)
  phiTypes : Complete.PhiTyped f
  conditionTypes : Complete.CondTyped f

def ModuleDomain (m : ResolvedModule) : Prop := ∀ f ∈ m.funcs, FunctionDomain f

theorem FunctionDomain.checkBlocks (h : FunctionDomain f) : checkBlocks f = .ok () :=
  checkBlocks_accepts_iff.mpr ⟨h.entry, h.successors, h.phis⟩

/-- Every existing relation-level lowering already satisfies the proposed source domain. -/
theorem FunctionDomain.of_lowers (h : LowersFunction ctx f op) : FunctionDomain f := by
  obtain ⟨entry, successors, phis⟩ := checkBlocks_accepts_iff.mp h.checkBlocks
  obtain ⟨phiTypes, conditionTypes⟩ := Complete.LowersFunction.typed h
  exact ⟨h.1, entry, successors, phis, phiTypes, conditionTypes⟩

#print axioms FunctionDomain.checkBlocks
#print axioms FunctionDomain.of_lowers

end Veir.SkeletonPrototype.LLVMExpansion
