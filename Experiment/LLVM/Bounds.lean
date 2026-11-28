import Experiment.LLVM.Tiles
import Experiment.LLVM.Inputs

namespace Veir.LLVMFrontend

open LLVMParserProp NameResolutionSketch LLVMSource SkeletonPrototype

def SafeLeaf (tree : Op) (op : Op) : Prop :=
  op.regions = [] ∧ (∀ ref ∈ op.label.operands, (tree.valueType ref).isSome) ∧
    ∀ ref ∈ op.label.successors, (tree.blockAt ref).isSome

theorem leaf_safe {ops : Array ValueRef} (hv : ∀ ref ∈ ops, (tree.valueType ref).isSome)
    (hb : ∀ ref ∈ successors, (tree.blockAt ref).isSome) :
    SafeLeaf tree (leaf code props results ops successors) := ⟨rfl, hv, hb⟩

theorem literalOps_safe (tree : Op) (ty : LLType) (value : ResolvedValue) :
    ∀ op ∈ (literalOps ty value).toList, SafeLeaf tree op := by
  cases value with
  | ref => simp [literalOps]
  | intConst n =>
    intro op hm
    simp only [literalOps, List.mem_singleton] at hm
    subst op
    cases ty
    exact leaf_safe (by simp) (by simp)

theorem operandReference_bound (hd : FunctionDomain f)
    (hv : ValidResolvedValue f.header.params.length
      (f.blocks.toList.flatMap (·.insts)).length value)
    (hl : OpsAt (function f) b next (literalOps ty value).toList) :
    ((function f).valueType (operandReference (definitionLocations f) b next value)).isSome := by
  cases value with
  | ref id =>
    obtain ⟨ty, ht⟩ := LLVMSource.valid_ref hv
    simp [operandReference, sourceReference_type hd ht]
  | intConst n =>
    have hc := hl 0 (constant ty n) rfl
    simp only [Nat.add_zero] at hc
    cases ty
    simp [operandReference, SkeletonPrototype.Operation.valueType, hc, constant, leaf, SkeletonPrototype.Operation.label]

theorem instructionOps_safe (hd : FunctionDomain f)
    (hv : ValidResolvedInst f.header.params.length
      (f.blocks.toList.flatMap (·.insts)).length f.blocks.size inst)
    (hl : OpsAt (function f) b next (instructionOps (definitionLocations f) b next inst)) :
    ∀ op ∈ instructionOps (definitionLocations f) b next inst, SafeLeaf (function f) op := by
  cases inst with
  | phi => simp [instructionOps]
  | bin binary => cases binary with
    | bin code ty lhs rhs =>
      have hlhs := operandReference_bound hd hv.1 hl.left.left
      have hrhs := operandReference_bound hd hv.2 (by
        simpa [literalOps_size] using hl.left.right)
      simp only [instructionOps]
      refine List.forall_mem_append.mpr ?_
      refine ⟨List.forall_mem_append.mpr ⟨literalOps_safe _ _ _, literalOps_safe _ _ _⟩, ?_⟩
      intro op hm
      cases code <;> simp only [List.mem_singleton] at hm <;> subst op <;>
        exact leaf_safe (by simpa using And.intro hlhs hrhs) (by simp)

theorem instructions_safe (hd : FunctionDomain f)
    (hv : ∀ inst ∈ insts, ValidResolvedInst f.header.params.length
      (f.blocks.toList.flatMap (·.insts)).length f.blocks.size inst)
    (hl : OpsAt (function f) b next (instructions (definitionLocations f) b insts next).2) :
    ∀ op ∈ (instructions (definitionLocations f) b insts next).2, SafeLeaf (function f) op := by
  induction insts generalizing next with
  | nil => simp [instructions]
  | cons inst rest ih =>
    simp only [instructions]
    refine List.forall_mem_append.mpr ?_
    refine ⟨instructionOps_safe hd (hv inst (by simp)) hl.left, ?_⟩
    exact ih (fun inst hm => hv inst (List.mem_cons_of_mem _ hm))
      (by simpa [instructionOps_length] using hl.right)

theorem operands_safe (hd : FunctionDomain f)
    (hv : ∀ input ∈ inputs, ValidResolvedValue f.header.params.length
      (f.blocks.toList.flatMap (·.insts)).length input.2)
    (hl : OpsAt (function f) b next (operands (definitionLocations f) b inputs next).2.2) :
    (∀ ref ∈ (operands (definitionLocations f) b inputs next).2.1,
      ((function f).valueType ref).isSome) ∧
    ∀ op ∈ (operands (definitionLocations f) b inputs next).2.2, SafeLeaf (function f) op := by
  induction inputs generalizing next with
  | nil => simp [operands]
  | cons input rest ih =>
    obtain ⟨ty, value⟩ := input
    have head := operandReference_bound hd (hv (ty, value) (by simp)) hl.left
    have tail := ih (fun input hm => hv input (List.mem_cons_of_mem _ hm))
      (by simpa [literalOps_size] using hl.right)
    exact ⟨by simpa [operands] using And.intro head tail.1,
      List.forall_mem_append.mpr ⟨literalOps_safe _ _ _, tail.2⟩⟩

theorem source_block_bound (h : i < f.blocks.size) :
    ((function f).blockAt (bodyBlock [] i)).isSome := by
  simp [function_block f (Array.getElem?_eq_getElem h)]

theorem terminatorOps_safe (hd : FunctionDomain f) (hb : f.blocks[src]? = some source)
    (hl : OpsAt (function f) (bodyBlock [] src) next
      (terminatorOps f (definitionLocations f) src next source.terminator)) :
    ∀ op ∈ terminatorOps f (definitionLocations f) src next source.terminator,
      SafeLeaf (function f) op := by
  have hv := (hd.references source (LLVMSource.mem_of_get hb)).2
  cases ht : source.terminator with
  | ret value =>
    simp only [ht, terminatorOps] at hl ⊢
    have href := operandReference_bound hd (by simpa [ht, ValidResolvedTerminator] using hv) hl.left
    exact List.forall_mem_append.mpr ⟨literalOps_safe _ _ _, by
      intro op hm
      simp only [List.mem_singleton] at hm
      subst op
      exact leaf_safe (by simpa using href) (by simp)⟩
  | br dst =>
    simp only [ht, terminatorOps] at hl ⊢
    obtain ⟨hbound, hinputs⟩ := edgeInputs_valid hd hb (dst := dst)
      (by simp [ht, ResolvedTerminator.successors])
    have he := operands_safe hd (fun v hm => (hinputs v hm).1) hl.left
    exact List.forall_mem_append.mpr ⟨he.2, by
      intro op hm
      simp only [List.mem_singleton] at hm
      subst op
      exact leaf_safe (by simpa using he.1) (by simpa using source_block_bound hbound)⟩
  | condBr condition yes no =>
    simp only [ht, terminatorOps] at hl ⊢
    obtain ⟨hy, hys⟩ := edgeInputs_valid hd hb (dst := yes)
      (by simp [ht, ResolvedTerminator.successors])
    obtain ⟨hn, hns⟩ := edgeInputs_valid hd hb (dst := no)
      (by simp [ht, ResolvedTerminator.successors])
    simp only [ht, ValidResolvedTerminator] at hv
    have hc := operandReference_bound hd hv.1 hl.left.left.left
    have hey := operands_safe hd (fun v hm => (hys v hm).1) (by
      simpa [literalOps_size] using hl.left.left.right)
    have hen := operands_safe hd
      (next := (operands (definitionLocations f) (bodyBlock [] src) (edgeInputs f src yes)
        (next + literalOpCount condition)).1)
      (fun v hm => (hns v hm).1) (by
      simpa [literalOps_size, operands_finish, Nat.add_assoc] using hl.left.right)
    refine List.forall_mem_append.mpr ?_
    refine ⟨List.forall_mem_append.mpr
      ⟨List.forall_mem_append.mpr ⟨literalOps_safe _ _ _, hey.2⟩, hen.2⟩, ?_⟩
    intro op hm
    simp only [List.mem_singleton] at hm
    subst op
    apply leaf_safe
    · intro ref hm
      simp only [Array.mem_append, List.mem_toArray, List.mem_singleton] at hm
      rcases hm with (rfl | hm) | hm
      · exact hc
      · exact hey.1 _ hm
      · exact hen.1 _ hm
    · simpa using And.intro (source_block_bound hy) (source_block_bound hn)

theorem block_safe (hd : FunctionDomain f) (hb : f.blocks[i]? = some source) :
    ∀ op ∈ (block f (definitionLocations f) source i).operations, SafeLeaf (function f) op := by
  have ho := function_opsAt hb
  have hv := hd.references source (LLVMSource.mem_of_get hb)
  simp only [block] at ho ⊢
  refine List.forall_mem_append.mpr ?_
  refine ⟨instructions_safe hd hv.1 ho.left, terminatorOps_safe hd hb ?_⟩
  simpa only [Nat.zero_add, instructions_end] using ho.right

#print axioms operandReference_bound
#print axioms block_safe

end Veir.LLVMFrontend
