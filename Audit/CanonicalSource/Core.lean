import Veir.Parser.NameResolutionSketch
import Veir.IR.Attribute

/-! A source normal form using the actual stored IntegerAttr convention.
This prototype changes no existing resolver, validator or equivalence relation. -/
namespace Veir.CanonicalSource
open LLVMParserProp NameResolutionSketch

theorem bits_normalize (ty : IntegerType) (n : Int) :
    BitVec.ofInt ty.bitwidth (IntegerAttr.normalizeValue ty n) = BitVec.ofInt ty.bitwidth n := by
  unfold IntegerAttr.normalizeValue
  split <;> simp only [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt]

theorem normalize_idem (ty : IntegerType) (n : Int) :
    IntegerAttr.normalizeValue ty (IntegerAttr.normalizeValue ty n) = IntegerAttr.normalizeValue ty n := by
  unfold IntegerAttr.normalizeValue
  split <;> simp only [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt]

/-- Normalizing source literals does not change the materialized attribute. -/
theorem attribute_normalize (ty : IntegerType) (n : Int) :
    IntegerAttr.ofInt (IntegerAttr.normalizeValue ty n) ty = IntegerAttr.ofInt n ty := by
  simp only [IntegerAttr.ofInt, normalize_idem]

def value (ty : LLType) : ResolvedValue → ResolvedValue
  | .ref id => .ref id
  | .intConst n => let .int w := ty; .intConst (IntegerAttr.normalizeValue (.signless w) n)

@[simp] theorem value_idem (ty : LLType) (v : ResolvedValue) : value ty (value ty v) = value ty v := by
  cases ty; cases v <;> simp only [value, normalize_idem]

/-- On canonical literals readback returns the same integer, including i1 +1. -/
theorem canonical_leaf (h : value (.int w) (.intConst n) = .intConst n) :
    (IntegerAttr.ofInt n (.signless w)).value = n := ResolvedValue.intConst.inj h

theorem value_reference (ty : LLType) (v : ResolvedValue) (id : ValueId) :
    value ty v = .ref id ↔ v = .ref id := by cases ty; cases v <;> simp [value]

def instruction : ResolvedInst → ResolvedInst
  | .bin (.bin op ty lhs rhs) => .bin (.bin op ty (value ty lhs) (value ty rhs))
  | .phi ty inputs => .phi ty (inputs.map fun (src, v) => (src, value ty v))

def terminator (ret : LLType) : ResolvedTerminator → ResolvedTerminator
  | .ret v => .ret (value ret v)
  | .br dst => .br dst
  | .condBr v yes no => .condBr (value (.int 1) v) yes no

def block (ret : LLType) (b : ResolvedBlock) : ResolvedBlock :=
  ⟨b.insts.map instruction, terminator ret b.terminator⟩

def function (f : ResolvedFunction) : ResolvedFunction :=
  { f with blocks := f.blocks.map (block f.header.retType) }

def module (m : ResolvedModule) : ResolvedModule := ⟨m.funcs.map function⟩

@[simp] theorem instruction_idem (i : ResolvedInst) : instruction (instruction i) = instruction i := by
  cases i with
  | bin b => cases b; simp only [instruction, value_idem]
  | phi => simp [instruction, List.map_map, Function.comp_def]

@[simp] theorem terminator_idem (ret : LLType) (t : ResolvedTerminator) :
    terminator ret (terminator ret t) = terminator ret t := by
  cases t <;> simp only [terminator, value_idem]

@[simp] theorem block_idem (ret : LLType) (b : ResolvedBlock) : block ret (block ret b) = block ret b := by
  simp [block, List.map_map, Function.comp_def]

@[simp] theorem function_idem (f : ResolvedFunction) : function (function f) = function f := by
  simp [function, Array.map_map, Function.comp_def]

@[simp] theorem module_idem (m : ResolvedModule) : module (module m) = module m := by
  simp [module, List.map_map, Function.comp_def]

def Canonical (m : ResolvedModule) : Prop := module m = m
abbrev CanonicalModule := {m : ResolvedModule // Canonical m}

def canonicalize (m : ResolvedModule) : CanonicalModule := ⟨module m, module_idem m⟩

/-- The proposed stronger relation has no literal quotient. Existing instruction
equivalence already means exact binary equality and permutation of phi inputs. -/
def FunctionEquiv (f g : ResolvedFunction) : Prop :=
  f.eraseLocalNames.header = g.eraseLocalNames.header ∧
    ResolvesList ResolvedBlock.Equiv f.blocks.toList g.blocks.toList

def ModuleEquiv (m n : ResolvedModule) : Prop := ResolvesList FunctionEquiv m.funcs n.funcs

/-- Leaf prototype of the narrow resolver edit. The existing integer and bool
guards/lookup failures are reused; only the successful value is canonicalized. -/
def resolveValueCanonical (env : NameEnv) (ty : LLType) (v : Value) : Option ResolvedValue :=
  (resolveValue env ty v).map (value ty)

theorem resolveValueCanonical_accepts :
    (resolveValueCanonical env ty v).isSome = (resolveValue env ty v).isSome := by
  simp [resolveValueCanonical]

theorem resolveValueCanonical_fixed (h : resolveValueCanonical env ty v = some r) : value ty r = r := by
  obtain ⟨r', _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact value_idem ty r'

end Veir.CanonicalSource
