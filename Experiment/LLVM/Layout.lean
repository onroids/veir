import Experiment.LLVM.Growth
import Experiment.Skeleton.Paths

/-! Internal local definition observations. These are reads of the emitted tree,
not a second instruction grammar or an additional source-ID witness table. -/

namespace Veir.SkeletonPrototype.LLVMExpansion

open LLVMParserProp NameResolutionSketch
open LLVMLowering (lowerType instructionType)

def BlockDefines (block : BlockPath) (arguments : Array TypeAttr) (ops : Array Op)
    (ref : ValueRef) (ty : TypeAttr) : Prop :=
  (∃ i, ref = .argument block i ∧ arguments[i]? = some ty) ∨
  (∃ i r op, ref = .result (block.child i) r ∧ ops[i]? = some op ∧ op.label.results[r]? = some ty)

theorem BlockDefines.append (h : BlockDefines block arguments ops ref ty) (suffix : Array Op) :
    BlockDefines block arguments (ops ++ suffix) ref ty := by
  rcases h with h | ⟨i, r, op, he, ho, ht⟩
  · exact .inl h
  · exact .inr ⟨i, r, op, he,
      (Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp ho).1).trans ho, ht⟩

theorem BlockDefines.changeArguments {arguments arguments' : Array TypeAttr}
    (h : BlockDefines block arguments ops ref ty)
    (ha : ∀ (i : Nat) (t : TypeAttr), arguments[i]? = some t → arguments'[i]? = some t) :
    BlockDefines block arguments' ops ref ty := by
  rcases h with ⟨i, he, ht⟩ | h
  · exact .inl ⟨i, he, ha i ty ht⟩
  · exact .inr h

theorem binary_emitted_shape
    (h : (instruction path f defs block (.bin (.bin code ty lhs rhs))).run s = .ok ((), t)) :
    ∃ op, t = s ++ literalOps ty lhs ++ literalOps ty rhs ++ #[op] ∧
      op.label.results = #[lowerType ty] := by
  obtain ⟨l, s₁, hl, h⟩ := emit_bind_ok.mp h
  obtain ⟨r, s₂, hr, h⟩ := emit_bind_ok.mp h
  let op := match code with
    | .and => leaf .and () #[lowerType ty] #[l, r]
    | .or => leaf .or { disjoint := false } #[lowerType ty] #[l, r]
    | .xor => leaf .xor () #[lowerType ty] #[l, r]
  change Except.ok ((), s₂.push op) = Except.ok ((), t) at h
  have he : t = s₂.push op := (congrArg Prod.snd (Except.ok.inj h)).symm
  refine ⟨op, ?_, ?_⟩
  · rw [he, (operand_shape hr).1, (operand_shape hl).1]
    rfl
  · cases code <;> rfl

abbrev phiArguments (insts : List ResolvedInst) : List TypeAttr :=
  insts.filterMap fun i => i.phiType.map lowerType

/-- Every definition in an instruction stream has its declared type in the
resulting operation prefix. Later operations can only append to that prefix. -/
theorem definitions_emitted (insts : List ResolvedInst) (leading : List TypeAttr)
    (h : (insts.forM (instruction path f defs block)).run before = .ok ((), after)) :
    ResolvesList (fun inst ref => BlockDefines block (leading ++ phiArguments insts).toArray
      after ref (lowerType (instructionType inst)))
      insts (blockDefinitions block insts leading.length before.size) := by
  induction insts generalizing leading before after with
  | nil => exact .nil
  | cons inst rest ih =>
    rw [List.forM_eq_forM, List.forM_cons] at h
    obtain ⟨done, mid, hi, hr⟩ := emit_bind_ok.mp h
    cases done
    cases inst with
    | phi ty inputs =>
      change Except.ok ((), before) = Except.ok ((), mid) at hi
      have he : mid = before := (congrArg Prod.snd (Except.ok.inj hi)).symm
      subst mid
      have tail := ih (leading ++ [lowerType ty]) hr
      have ha : leading ++ phiArguments (.phi ty inputs :: rest) =
          (leading ++ [lowerType ty]) ++ phiArguments rest := by
        simp [phiArguments, ResolvedInst.phiType, List.append_assoc]
      rw [ha]
      apply ResolvesList.cons
      · exact .inl ⟨leading.length, rfl, by
          simp [instructionType]⟩
      · simpa [blockDefinitions] using tail
    | bin binary =>
      cases binary with
      | bin code ty lhs rhs =>
        obtain ⟨op, he, hop⟩ := binary_emitted_shape hi
        have he' : mid = (before ++ literalOps ty lhs ++ literalOps ty rhs) ++ #[op] := by
          simpa only [Array.append_assoc] using he
        obtain ⟨suffix, hs⟩ := (Grows.forM (fun _ _ => instruction_grows)) mid () after hr
        have hm : mid.size = before.size + literalOpCount lhs + literalOpCount rhs + 1 := by
          simp [he, literalOps_size, Nat.add_assoc]
        have tail := ih leading hr
        simp only [phiArguments, List.filterMap_cons, ResolvedInst.phiType, Option.map_none,
          blockDefinitions, instructionType]
        apply ResolvesList.cons
        · have localDef : BlockDefines block (leading ++ phiArguments rest).toArray mid
              (.result (block.child (before.size + literalOpCount lhs + literalOpCount rhs)) 0)
              (lowerType ty) := by
            refine .inr ⟨_, 0, op, rfl, ?_, ?_⟩
            · rw [he']
              have hn : before.size + literalOpCount lhs + literalOpCount rhs =
                  (before ++ literalOps ty lhs ++ literalOps ty rhs).size := by
                    simp [literalOps_size, Nat.add_assoc]
              rw [hn, Array.getElem?_append_right (Nat.le_refl _)]
              simp
            · simp [hop]
          rw [hs]
          exact localDef.append suffix
        · simpa only [hm, phiArguments, ResolvedInst.phiType, instructionType] using tail

theorem expandBlock_definitions (hd : FunctionDomain f) (hb : f.blocks[i]? = some source)
    (he : expandBlock path f defs source i = .ok target) :
    target.arguments = (if i == 0 then f.header.params.toArray.map (lowerType ·.ty)
      else (phiArguments source.insts).toArray) ∧
    ResolvesList (fun inst ref => BlockDefines (bodyBlock path i) target.arguments
      target.operations.toArray ref (lowerType (instructionType inst)))
      source.insts (blockDefinitions (bodyBlock path i) source.insts 0 0) := by
  unfold expandBlock at he
  obtain ⟨⟨done, ops⟩, hrun, ht⟩ := Except.bind_eq_ok.mp he
  cases done
  cases ht
  refine ⟨rfl, ?_⟩
  obtain ⟨done, mid, hi, hterm⟩ := emit_bind_ok.mp hrun
  cases done
  obtain ⟨suffix, hs⟩ := terminator_grows mid () ops hterm
  have hdefs := definitions_emitted source.insts [] hi
  apply hdefs.imp_left
  intro inst ref _ hdef
  simp only [List.nil_append] at hdef
  have hg := hdef.append suffix
  rw [← hs] at hg
  simp only [Array.toArray_toList]
  apply BlockDefines.changeArguments hg
  intro k ty hk
  by_cases hi : i = 0
  · subst i
    obtain ⟨entry, hentry, hno⟩ := hd.entry
    have heq : entry = source := Option.some.inj (hentry.symm.trans hb)
    subst entry
    have hp : phiArguments source.insts = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro inst hin
      simp [hno inst hin]
    simp [hp] at hk
  · simpa [hi] using hk

theorem functionOp_blockAt (header : FuncHeader) (blocks : List (Block Op)) (i : Nat) :
    (functionOp header blocks).blockAt (bodyBlock [] i) = blocks[i]? := by
  simp [functionOp, bodyBlock, Operation.blockAt, Operation.regionAt,
    Operation.at, Operation.regions]

theorem BlockDefines.in_function (h : BlockDefines (bodyBlock path i) block.arguments
    block.operations.toArray ref ty) (hb : blocks[i]? = some block) :
    ∃ localRef, ref = localRef.prefixed path ∧
      (functionOp header blocks).valueType localRef = some ty := by
  rcases h with ⟨k, rfl, ht⟩ | ⟨k, r, op, rfl, ho, ht⟩
  · refine ⟨.argument (bodyBlock [] i) k, ?_, ?_⟩
    · simp [ValueRef.prefixed, BlockPath.prefixed, bodyBlock]
    · simp [Operation.valueType, functionOp_blockAt, hb, ht]
  · refine ⟨.result ((bodyBlock [] i).child k) r, ?_, ?_⟩
    · simp [ValueRef.prefixed, BlockPath.child, bodyBlock]
    · simp only [List.getElem?_toArray] at ho
      simp [Operation.valueType, functionOp, bodyBlock, BlockPath.child, Operation.at,
        Operation.regions, hb, ho, ht]

end Veir.SkeletonPrototype.LLVMExpansion
