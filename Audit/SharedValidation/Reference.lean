import Audit.SharedValidation.Frozen
import Veir.Parser.LLVM.Importer

namespace Veir.SharedValidationAudit.Frozen
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend Skeleton

/-- An erased certificate for the extracted checker. Each actual-side link proves it. -/
def CheckerSound : Prop :=
  ∀ m, checkModule m = .ok () → ∀ f ∈ m.funcs, FunctionDomain f

/-- Old validation control flow, with the correctness proof supplied separately. -/
def validate (sound : CheckerSound) (m : ResolvedModule) : Except Diagnostic ValidatedModule :=
  match h : checkModule m.canonicalize with
  | .error d => .error d
  | .ok () => .ok ⟨m.canonicalize, ⟨m.canonicalize_idem, sound _ h⟩⟩

def lowerValidated (m : ValidatedModule) : WfIRContext OpCode × OperationPtr :=
  Builder.build (expand m) (expand_closed m)

def lowerResolved (sound : CheckerSound) (m : ResolvedModule) :
    Except Diagnostic (WfIRContext OpCode × OperationPtr) :=
  (validate sound m).map lowerValidated

def parseAndLower (sound : CheckerSound) (src : String) :
    Except String (WfIRContext OpCode × OperationPtr) := do
  let ast ← (parse src).mapError (fun err => s!"parse: {reprStr err}")
  let some resolved := resolveModule ast | .error "resolveModule failed"
  (lowerResolved sound resolved).mapError Diagnostic.render

/-- Neither validated values nor complete allocated graph results depend on the proof chosen. -/
theorem proof_independent (a b : CheckerSound) :
    validate a = validate b ∧ lowerResolved a = lowerResolved b ∧ parseAndLower a = parseAndLower b :=
  ⟨rfl, rfl, rfl⟩

#print axioms proof_independent
end Veir.SharedValidationAudit.Frozen

namespace Veir.SharedValidationAudit
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend

/-- No unproved correctness assumption is needed once the actual checker identity is known. -/
theorem checker_sound_of_identity (h : checkModule = Frozen.checkModule) : Frozen.CheckerSound := by
  intro m hm
  exact checkModule_ok.mp (by simpa only [h] using hm)

theorem checker_sound_exists_of_identity (h : checkModule = Frozen.checkModule) :
    Nonempty Frozen.CheckerSound := ⟨checker_sound_of_identity h⟩

theorem validate_of_identity (h : checkModule = Frozen.checkModule) (sound : Frozen.CheckerSound)
    (m : ResolvedModule) : validate m = Frozen.validate sound m := by
  have same := congrFun h m.canonicalize
  unfold validate Frozen.validate
  split
  · rename_i d hd
    split
    · rename_i e he
      have eq := hd.symm.trans (same.trans he)
      cases eq
      rfl
    · rename_i he
      have eq := hd.symm.trans (same.trans he)
      cases eq
  · rename_i hd
    split
    · rename_i e he
      have eq := hd.symm.trans (same.trans he)
      cases eq
    · rfl

theorem lowerResolved_of_identity (h : checkModule = Frozen.checkModule) (sound : Frozen.CheckerSound)
    (m : ResolvedModule) : lowerResolved m = Frozen.lowerResolved sound m := by
  simp only [lowerResolved, Frozen.lowerResolved, validate_of_identity h sound]
  rfl

/-- Full Except equality: successful context/root pairs, as well as every error. -/
theorem parseAndLower_of_identity (h : checkModule = Frozen.checkModule) (sound : Frozen.CheckerSound)
    (src : String) : LLVMParser.parseAndLower src = Frozen.parseAndLower sound src := by
  unfold LLVMParser.parseAndLower Frozen.parseAndLower
  simp only [lowerResolved_of_identity h sound]
  rfl

#print axioms checker_sound_exists_of_identity
#print axioms validate_of_identity
#print axioms parseAndLower_of_identity
end Veir.SharedValidationAudit
