import Experiment.LLVM.Expansion

namespace Veir.LLVMFrontend

open LLVMParserProp NameResolutionSketch LLVMSource SkeletonPrototype

theorem edgeInputs_valid (h : FunctionDomain f) (hb : f.blocks[src]? = some source)
    (hd : dst ∈ source.terminator.successors) :
    dst < f.blocks.size ∧ ∀ input ∈ edgeInputs f src dst,
      ValidResolvedValue f.header.params.length (f.blocks.toList.flatMap (·.insts)).length input.2 ∧
      f.HasType input.1 input.2 := by
  have hdst := (h.successors source (LLVMSource.mem_of_get hb) dst hd).2
  let target := f.blocks[dst]
  have ht : f.blocks[dst]? = some target := Array.getElem?_eq_getElem hdst
  have hz : (target, dst) ∈ f.blocks.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using ht)
  obtain ⟨inputs, hi⟩ := selectPhiInputs_exists (src := src) (insts := target.insts)
    (fun ty incoming hm => HasPredEdges.phiInput ((h.phis target dst hz).2 ty incoming hm).2 hb hd)
  refine ⟨hdst, ?_⟩
  simp only [edgeInputs, ht, Option.bind_some, hi, Option.getD_some]
  intro input hm
  obtain ⟨incoming, hin, hv⟩ := LLVMSource.selectPhiInputs_mem hi hm
  refine ⟨(((h.references target (LLVMSource.mem_of_get ht)).1 _ hin) _ hv).2, ?_⟩
  cases he : input.2 with
  | intConst => trivial
  | ref id => exact h.phiTypes dst target input.1 incoming src id ht hin (he ▸ hv)

end Veir.LLVMFrontend
