import Veir.Parser.NameResolutionSketch

/-! Reference bounds and the type checks enforced by the current fragment.
Binary and return reference-type equality are deliberately not required. -/

namespace Veir.LLVMSource

open LLVMParserProp NameResolutionSketch

variable {f : ResolvedFunction}

theorem valid_ref {id : ValueId} (h : ValidResolvedValue f.header.params.length
    (f.blocks.toList.flatMap (·.insts)).length (.ref id)) : ∃ ty, f.valueType id = some ty := by
  cases id with
  | param i => exact ⟨_, by simp [ResolvedFunction.valueType, show i < _ from h]; rfl⟩
  | inst i =>
    rcases hx : (f.blocks.toList.flatMap (·.insts))[i]'h with (⟨_, ty, _, _⟩ | ⟨ty, _⟩) <;>
      exact ⟨ty, by simp [ResolvedFunction.valueType, List.getElem?_eq_getElem h, hx]⟩

def PhiTyped (f : ResolvedFunction) : Prop :=
  ∀ (dst : BlockId) (target : ResolvedBlock) ty incoming src (id : ValueId), f.blocks[dst]? = some target → .phi ty incoming ∈ target.insts →
    (src, ResolvedValue.ref id) ∈ incoming → f.valueType id = some ty

def CondTyped (f : ResolvedFunction) : Prop :=
  ∀ (src : BlockId) (b : ResolvedBlock) (id : ValueId) yes no, f.blocks[src]? = some b → b.terminator = .condBr (.ref id) yes no →
    f.valueType id = some (.int 1)

theorem mem_of_get {i : Nat} (h : f.blocks[i]? = some b) : b ∈ f.blocks.toList :=
  Array.mem_toList_iff.mpr (Array.mem_of_getElem? h)

/-! Executable finite typing predicates and reference-bounds decisions. -/

instance decidableValidValue (p i : Nat) (v : ResolvedValue) : Decidable (ValidResolvedValue p i v) := by
  cases v with
  | ref id => cases id <;> exact inferInstanceAs (Decidable (_ < _))
  | intConst => exact inferInstanceAs (Decidable True)

instance decidableValidInst (p i b : Nat) (v : ResolvedInst) : Decidable (ValidResolvedInst p i b v) := by
  cases v with
  | bin inst => cases inst; unfold ValidResolvedInst; infer_instance
  | phi => unfold ValidResolvedInst; infer_instance

instance decidableValidTerminator (p i b : Nat) (v : ResolvedTerminator) :
    Decidable (ValidResolvedTerminator p i b v) := by
  cases v <;> unfold ValidResolvedTerminator <;> infer_instance

instance decidableValidFunction (f : ResolvedFunction) : Decidable (ValidResolvedFunction f) := by
  unfold ValidResolvedFunction
  infer_instance

instance decidableHasType (f : ResolvedFunction) (ty : LLType) (v : ResolvedValue) :
    Decidable (f.HasType ty v) := by
  cases v <;> unfold ResolvedFunction.HasType <;> infer_instance

def PhiInstructionTyped (f : ResolvedFunction) : ResolvedInst → Prop
  | .bin _ => True
  | .phi ty incoming => ∀ edge ∈ incoming, f.HasType ty edge.2

def ConditionTyped (f : ResolvedFunction) : ResolvedTerminator → Prop
  | .condBr value _ _ => f.HasType (.int 1) value
  | _ => True

instance decidablePhiInstructionTyped (f : ResolvedFunction) (i : ResolvedInst) :
    Decidable (PhiInstructionTyped f i) := by
  cases i <;> unfold PhiInstructionTyped <;> infer_instance

instance decidableConditionTyped (f : ResolvedFunction) (t : ResolvedTerminator) :
    Decidable (ConditionTyped f t) := by
  cases t <;> unfold ConditionTyped <;> infer_instance

def PhiTypes (f : ResolvedFunction) : Prop :=
  ∀ b ∈ f.blocks.toList, ∀ i ∈ b.insts, PhiInstructionTyped f i

def ConditionTypes (f : ResolvedFunction) : Prop :=
  ∀ b ∈ f.blocks.toList, ConditionTyped f b.terminator

theorem phiTypes_iff : PhiTypes f ↔ PhiTyped f := by
  constructor
  · intro h dst b ty incoming src id hb hi hv
    exact h b (mem_of_get hb) (.phi ty incoming) hi (src, .ref id) hv
  · intro h b hb i hi
    obtain ⟨dst, hd⟩ := List.mem_iff_getElem?.mp hb
    have hd : f.blocks[dst]? = some b := by simpa using hd
    cases i with
    | bin => trivial
    | phi ty incoming =>
      intro ⟨src, value⟩ hv
      cases value with
      | intConst => trivial
      | ref id => exact h dst b ty incoming src id hd hi hv

theorem conditionTypes_iff : ConditionTypes f ↔ CondTyped f := by
  constructor
  · intro h src b id yes no hb ht
    have hh := h b (mem_of_get hb)
    simpa [ht, ConditionTyped, ResolvedFunction.HasType] using hh
  · intro h b hb
    obtain ⟨src, hs⟩ := List.mem_iff_getElem?.mp hb
    have hs : f.blocks[src]? = some b := by simpa using hs
    cases ht : b.terminator with
    | ret => trivial
    | br => trivial
    | condBr value yes no =>
      cases value with
      | intConst => trivial
      | ref id => exact h src b id yes no hs ht

#print axioms valid_ref
#print axioms phiTypes_iff
#print axioms conditionTypes_iff

end Veir.LLVMSource
