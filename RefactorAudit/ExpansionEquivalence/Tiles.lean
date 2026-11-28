import RefactorAudit.ExpansionEquivalence.Source
import Experiment.LLVM.Expansion

namespace Veir.LLVMFrontend.Equivalence

open LLVMParserProp NameResolutionSketch LLVMSource SkeletonPrototype

variable {defs : Array ValueRef} {block : BlockPath} {next arg : Nat}

theorem value_fields {a b : ResolvedValue} {ty : LLType}
    (h : a.normalize ty = b.normalize ty) (defs : Array ValueRef) (block : BlockPath) (next : Nat) :
    literalOpCount a = literalOpCount b ∧ operandReference defs block next a = operandReference defs block next b ∧
      literalOps ty a = literalOps ty b := by
  have count (v : ResolvedValue) : literalOpCount (v.normalize ty) = literalOpCount v := by cases v <;> cases ty <;> rfl
  have ref (v : ResolvedValue) : operandReference defs block next (v.normalize ty) = operandReference defs block next v := by
    cases v <;> cases ty <;> rfl
  have literal (v : ResolvedValue) : literalOps ty (v.normalize ty) = literalOps ty v := by
    cases v <;> cases ty <;> simp only [literalOps, constant, ResolvedValue.normalize, integerAttr_normalize]
  exact ⟨by rw [← count a, ← count b, h], by rw [← ref a, ← ref b, h], by rw [← literal a, ← literal b, h]⟩

theorem inst_phiType (h : InstEq a b) : a.phiType = b.phiType := by
  cases a <;> cases b <;> simp_all [InstEq, ResolvedInst.normalizeLiterals, ResolvedInst.Equiv, ResolvedInst.phiType]

theorem instructionOps_eq (h : InstEq a b) : instructionOps defs block next a = instructionOps defs block next b := by
  cases a with
  | phi ty xs => cases b <;> simp_all [InstEq, ResolvedInst.normalizeLiterals, ResolvedInst.Equiv, instructionOps]
  | bin a => cases a with
    | bin code ty l r =>
      cases b with
      | phi => simp [InstEq, ResolvedInst.normalizeLiterals, ResolvedInst.Equiv] at h
      | bin b => cases b with
        | bin code' ty' l' r' =>
          simp only [InstEq, ResolvedInst.normalizeLiterals, ResolvedInst.Equiv,
            ResolvedInst.bin.injEq, ResolvedBinary.bin.injEq] at h
          obtain ⟨rfl, rfl, hl, hr⟩ := h
          obtain ⟨cl, rl, ll⟩ := value_fields hl defs block next
          obtain ⟨_, rr, lr⟩ := value_fields hr defs block (next + literalOpCount l')
          cases code <;> simp [instructionOps, cl, rl, ll, rr, lr]

theorem tileSize_eq (h : InstEq a b) : tileSize a = tileSize b := by
  simpa only [instructionOps_length] using congrArg List.length (instructionOps_eq (defs := #[]) (block := bodyBlock [] 0) (next := 0) h)

theorem blockDefinitions_eq (h : ResolvesList InstEq as bs) :
    blockDefinitions block as arg next = blockDefinitions block bs arg next := by
  induction h generalizing arg next with
  | nil => rfl
  | @cons a b as bs hh _ ih =>
    have ht := inst_phiType hh
    have hs := tileSize_eq hh
    cases a <;> cases b <;> simp_all [blockDefinitions, ResolvedInst.phiType]

theorem instructions_eq (h : ResolvesList InstEq as bs) : instructions defs block as next = instructions defs block bs next := by
  induction h generalizing next with
  | nil => rfl
  | cons hh _ ih => simp only [instructions, instructionOps_eq hh, tileSize_eq hh, ih]

theorem phiArguments_eq (h : ResolvesList InstEq as bs) :
    as.filterMap (fun i => i.phiType.map lowerType) = bs.filterMap (fun i => i.phiType.map lowerType) := by
  induction h with
  | nil => rfl
  | cons hh _ ih => simp only [List.filterMap_cons, inst_phiType hh, ih]

theorem operands_eq {as bs : List (LLType × ResolvedValue)} (h : as.map normInput = bs.map normInput) :
    operands defs block as next = operands defs block bs next := by
  induction as generalizing bs next with
  | nil => cases bs <;> simp_all [operands]
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      obtain ⟨ty, a⟩ := a
      obtain ⟨ty', b⟩ := b
      simp only [List.map_cons, List.cons.injEq, normInput, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, hv⟩, ht⟩ := h
      obtain ⟨hc, hr, hl⟩ := value_fields hv defs block next
      simp only [operands, hc, hr, hl, ih ht]

theorem selectPhiInputs_eq (h : ResolvesList InstEq as bs)
    (ha : ∀ ty incoming, ResolvedInst.phi ty incoming ∈ as → PhiInputsAgree incoming)
    (hb : ∀ ty incoming, ResolvedInst.phi ty incoming ∈ bs → PhiInputsAgree incoming) :
    (selectPhiInputs src as).map (List.map normInput) = (selectPhiInputs src bs).map (List.map normInput) := by
  induction h with
  | nil => rfl
  | @cons a b as bs hh _ ih =>
    have tail := ih (fun ty incoming hi => ha ty incoming (List.mem_cons_of_mem _ hi))
      (fun ty incoming hi => hb ty incoming (List.mem_cons_of_mem _ hi))
    cases a <;> cases b <;> simp only [InstEq, ResolvedInst.normalizeLiterals, ResolvedInst.Equiv] at hh
    · exact tail
    · cases hh
    · cases hh
    · rename_i ty xs ty' ys
      obtain ⟨rfl, hp⟩ := hh
      have heads := lookup_equiv (ha _ _ List.mem_cons_self) (hb _ _ List.mem_cons_self) hp (src := src)
      cases hx : xs.lookup src <;> cases hy : ys.lookup src <;>
        simp only [hx, hy, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at heads
      all_goals cases ht : selectPhiInputs src as <;> cases hu : selectPhiInputs src bs <;>
        simp_all only [selectPhiInputs, bind, pure, Option.bind_none, Option.bind_some,
          Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq, List.map_cons, normInput]

end Veir.LLVMFrontend.Equivalence
