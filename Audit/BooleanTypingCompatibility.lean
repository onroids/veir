import Veir.Parser.LLVMParser

/-! External migration audit. `Old` is the executable resolver at 162a26710644ef27f66d8cf930ec14af067ea204.
    Compatibility is a syntactic condition on boolean spellings, independent of execution success.

Reproduce after `lake build Veir.Parser.LLVMParser`:
  lake env lean Audit/BooleanTypingCompatibility.lean
-/

open Veir Veir.LLVMParserProp Veir.NameResolutionSketch

namespace BooleanTypingCompatibility

namespace Old

def resolveValue (env : NameEnv) : Value → Option ResolvedValue
  | .localIdent name => (env name).map .ref
  | .intConst value => some (.intConst value)
  | .boolConst b => some (.intConst (if b then 1 else 0))

def resolveBinInst (env : NameEnv) (inst : BinInst) : Option ResolvedBinary := do
  let lhs ← resolveValue env inst.lhs
  let rhs ← resolveValue env inst.rhs
  return .bin inst.op inst.ty lhs rhs

def resolveIncoming (labels : LabelEnv) (values : NameEnv) (ty : LLType) (input : PhiIncoming) :
    Option (BlockId × ResolvedValue) := do
  return (← labels input.predecessor, (← resolveValue values input.value).normalize ty)

def resolveInst (labels : LabelEnv) (values : NameEnv) : Inst → Option ResolvedInst
  | .bin bin => ResolvedInst.bin <$> resolveBinInst values bin
  | .phi ty incoming => ResolvedInst.phi ty <$> incoming.mapM (resolveIncoming labels values ty)

def resolveTerminator (labels : LabelEnv) (values : NameEnv) (retType : LLType) :
    Terminator → Option ResolvedTerminator
  | .ret tv => do
    guard (tv.ty == retType)
    return .ret (← resolveValue values tv.val)
  | .br dst => return .br (← labels dst)
  | .condBr c yes no => return .condBr (← resolveValue values c) (← labels yes) (← labels no)

def resolveBlock (labels : LabelEnv) (values : NameEnv) (retType : LLType) (b : BasicBlock) :
    Option ResolvedBlock := do
  return ⟨← b.insts.mapM (fun i => resolveInst labels values i.inst),
    ← resolveTerminator labels values retType b.term⟩

def resolveFunction (f : FuncDef) : Option ResolvedFunction := do
  let labelEntries := labelBindings f
  let valueEntries := valueBindings f
  guard (((labelEntries.map Prod.fst) ++ (valueEntries.map Prod.fst)).Nodup)
  let labels : LabelEnv := (labelEntries.lookup ·)
  let values : NameEnv := (valueEntries.lookup ·)
  let blocks ← f.blocks.mapM (resolveBlock labels values f.header.retType)
  return ⟨f.header, blocks.toArray⟩

def resolveModule (m : Module) : Option ResolvedModule :=
  ResolvedModule.mk <$> m.funcs.mapM resolveFunction

end Old

def ValueCompatible (ty : LLType) : Value → Prop
  | .boolConst _ => ty = .int 1
  | _ => True

def InstCompatible : Inst → Prop
  | .bin i => ValueCompatible i.ty i.lhs ∧ ValueCompatible i.ty i.rhs
  | .phi ty inputs => ∀ input ∈ inputs, ValueCompatible ty input.value

def TerminatorCompatible : Terminator → Prop
  | .ret tv => ValueCompatible tv.ty tv.val
  | .br _ | .condBr .. => True

def BlockCompatible (b : BasicBlock) : Prop :=
  (∀ i ∈ b.insts, InstCompatible i.inst) ∧ TerminatorCompatible b.term

def FunctionCompatible (f : FuncDef) : Prop :=
  ∀ b ∈ f.blocks, BlockCompatible b

def ModuleCompatible (m : Module) : Prop :=
  ∀ f ∈ m.funcs, FunctionCompatible f

theorem value_eq (env : NameEnv) (ty : LLType) (v : Value) (h : ValueCompatible ty v) :
    resolveValue env ty v = Old.resolveValue env v := by
  cases v <;> simp_all [ValueCompatible, resolveValue, Old.resolveValue]

private theorem mapM_eq {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons]
    rw [h x (by simp), ih (by intro y hy; exact h y (by simp [hy]))]

theorem binary_eq (env : NameEnv) (i : BinInst) (h : InstCompatible (.bin i)) :
    resolveBinInst env i = Old.resolveBinInst env i := by
  simp only [resolveBinInst, Old.resolveBinInst, value_eq _ _ _ h.1, value_eq _ _ _ h.2]

theorem incoming_eq (labels : LabelEnv) (values : NameEnv) (ty : LLType) (i : PhiIncoming)
    (h : ValueCompatible ty i.value) :
    resolveIncoming labels values ty i = Old.resolveIncoming labels values ty i := by
  simp only [resolveIncoming, Old.resolveIncoming, value_eq _ _ _ h]

theorem inst_eq (labels : LabelEnv) (values : NameEnv) (i : Inst) (h : InstCompatible i) :
    resolveInst labels values i = Old.resolveInst labels values i := by
  cases i with
  | bin i => simp only [resolveInst, Old.resolveInst, binary_eq _ _ h]
  | phi ty inputs =>
    simp only [resolveInst, Old.resolveInst]
    rw [mapM_eq inputs _ _ (by intro i hi; exact incoming_eq _ _ _ _ (h i hi))]

theorem terminator_eq (labels : LabelEnv) (values : NameEnv) (retType : LLType)
    (t : Terminator) (h : TerminatorCompatible t) :
    resolveTerminator labels values retType t = Old.resolveTerminator labels values retType t := by
  cases t with
  | ret tv =>
    by_cases ht : tv.ty = retType
    · have hv : ValueCompatible retType tv.val := by simpa [TerminatorCompatible, ht] using h
      simp only [resolveTerminator, Old.resolveTerminator, value_eq _ _ _ hv]
    · simp [resolveTerminator, Old.resolveTerminator, guard, ht]
      rfl
  | br dst => rfl
  | condBr c yes no =>
    have hv : ValueCompatible (.int 1) c := by cases c <;> simp [ValueCompatible]
    simp only [resolveTerminator, Old.resolveTerminator, value_eq _ _ _ hv]

theorem block_eq (labels : LabelEnv) (values : NameEnv) (retType : LLType)
    (b : BasicBlock) (h : BlockCompatible b) :
    resolveBlock labels values retType b = Old.resolveBlock labels values retType b := by
  simp only [resolveBlock, Old.resolveBlock, terminator_eq _ _ _ _ h.2]
  rw [mapM_eq b.insts _ _ (by intro i hi; exact inst_eq _ _ _ (h.1 i hi))]

theorem function_eq (f : FuncDef) (h : FunctionCompatible f) :
    resolveFunction f = Old.resolveFunction f := by
  simp only [resolveFunction, Old.resolveFunction]
  rw [mapM_eq f.blocks _ _ (by intro b hb; exact block_eq _ _ _ _ (h b hb))]

theorem module_eq (m : Module) (h : ModuleCompatible m) :
    resolveModule m = Old.resolveModule m := by
  simp only [resolveModule, Old.resolveModule]
  rw [mapM_eq m.funcs _ _ (by intro f hf; exact function_eq _ (h f hf))]

/-- Parsed source with correctly typed boolean spellings retains its entire resolved result. -/
theorem parsed_source_eq (src : String) (m : Module) (hparse : parse src = .ok m)
    (h : ModuleCompatible m) :
    (parse src).map resolveModule = (parse src).map Old.resolveModule := by
  simp only [hparse, Except.map, module_eq m h]

theorem wide_boolean_rejected (env : NameEnv) (w : Nat) (hw : w ≠ 1) (b : Bool) :
    resolveValue env (.int w) (.boolConst b) = none ∧
      Old.resolveValue env (.boolConst b) = some (.intConst (if b then 1 else 0)) := by
  simp [resolveValue, Old.resolveValue, hw]

theorem numeric_one_preserved (env : NameEnv) (ty : LLType) :
    resolveValue env ty (.intConst 1) = some (.intConst 1) := rfl

def returnModule (value : Value) : Module :=
  ⟨[⟨⟨.int 32, "b", []⟩, [⟨"entry", [], .ret ⟨.int 32, value⟩⟩]⟩]⟩

def returnResolved : ResolvedModule :=
  ⟨[⟨⟨.int 32, "b", []⟩, #[⟨[], .ret (.intConst 1)⟩]⟩]⟩

/-- The previously indistinguishable modules now receive the intended distinct verdicts. -/
theorem old_collision_new_distinction :
    Old.resolveModule (returnModule (.boolConst true)) = some returnResolved ∧
    Old.resolveModule (returnModule (.intConst 1)) = some returnResolved ∧
    resolveModule (returnModule (.boolConst true)) = none ∧
    resolveModule (returnModule (.intConst 1)) = some returnResolved := by
  decide +kernel

#print axioms value_eq
#print axioms module_eq
#print axioms parsed_source_eq
#print axioms wide_boolean_rejected
#print axioms numeric_one_preserved
#print axioms old_collision_new_distinction
#print axioms resolveValue_sound
#print axioms resolveValue_complete
#print axioms resolveFunction_round_trip
#print axioms resolve_round_trip
#print axioms LLVMParser.parseAndLower_correct

end BooleanTypingCompatibility
