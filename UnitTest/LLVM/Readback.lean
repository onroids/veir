import Veir.Parser.LLVM.RoundTrip
import Veir.Parser.LLVM.Lowering
import UnitTest.LLVM.Fixtures

/-! Concrete builder execution is confined to this test module. The production
theorem imports neither the builder nor its correctness proof. -/
namespace Veir.LLVMReadback.Examples
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend Skeleton
open LLVMFrontend.Fixtures

private def decideResolves (R : α → β → Prop) [DecidableRel R] :
    (xs : List α) → (ys : List β) → Decidable (ResolvesList R xs ys)
  | [], ys => decidable_of_iff (ys = []) ResolvesList.nil_left_iff.symm
  | _ :: _, [] => .isFalse (fun h => by cases h)
  | x :: xs, y :: ys =>
    let _ := decideResolves R xs ys
    decidable_of_iff (R x y ∧ ResolvesList R xs ys) ResolvesList.cons_iff.symm

private instance [DecidableRel R] : Decidable (ResolvesList R xs ys) := decideResolves R xs ys
private instance : DecidableRel ResolvedInst.Equiv := fun i j => by
  cases i <;> cases j <;> simp only [ResolvedInst.Equiv] <;> infer_instance
private instance : DecidableRel ResolvedBlock.Equiv := fun b c =>
  inferInstanceAs (Decidable (ResolvesList ResolvedInst.Equiv b.insts c.insts ∧ b.terminator = c.terminator))
private instance : DecidableRel ResolvedFunction.Equiv := fun f g => by
  unfold ResolvedFunction.Equiv
  infer_instance
private instance : DecidableRel ResolvedModule.Equiv := fun m n =>
  inferInstanceAs (Decidable (ResolvesList ResolvedFunction.Equiv m.funcs n.funcs))

def booleanSource : ResolvedFunction :=
  ⟨⟨.int 1, "boolean", []⟩, #[⟨[.bin (.bin .or (.int 1) (.intConst (-1)) (.intConst 3))],
    .ret (.intConst (-1))⟩]⟩

def zeroWidth : ResolvedFunction :=
  ⟨⟨.int 0, "zero", []⟩, #[⟨[], .ret (.intConst (-300))⟩]⟩

def wideLiterals : ResolvedFunction :=
  ⟨⟨.int 8, "wrap", []⟩, #[⟨[.bin (.bin .xor (.int 8) (.intConst 257) (.intConst (-257)))],
    .ret (.ref (.inst 0))⟩]⟩

def reorderedPhi : ResolvedFunction :=
  ⟨loopSource.header, #[⟨[], .br 1⟩,
    ⟨[.phi (.int 32) [(1, .ref (.inst 1)), (0, .intConst 0)],
      .bin (.bin .xor (.int 32) (.ref (.inst 0)) (.intConst 1))], .br 1⟩]⟩

def noIncomingPhi : ResolvedFunction :=
  ⟨⟨.int 32, "unreachable_phi", []⟩, #[⟨[], .ret (.intConst 7)⟩,
    ⟨[.phi (.int 32) []], .ret (.ref (.inst 0))⟩]⟩

def booleanPhi : ResolvedFunction :=
  ⟨⟨.int 1, "boolean_phi", []⟩, #[⟨[], .condBr (.intConst (-1)) 1 1⟩,
    ⟨[.phi (.int 1) [(0, .intConst (-1)), (0, .intConst (-1))]], .ret (.ref (.inst 0))⟩]⟩

def cases : List (String × ResolvedModule) := [
  ("empty module", ⟨[]⟩), ("constant", ⟨[constantSource]⟩), ("identity", ⟨[identitySource]⟩),
  ("forward", ⟨[forwardSource]⟩), ("loop", ⟨[loopSource]⟩), ("cross block", ⟨[crossBlockSource]⟩),
  ("duplicate edges", ⟨[duplicateSource]⟩), ("unreachable", ⟨[unreachableSource]⟩),
  ("permissive types", ⟨[permissiveSource]⟩), ("i1", ⟨[booleanSource]⟩), ("zero width", ⟨[zeroWidth]⟩),
  ("wrapping literals", ⟨[wideLiterals]⟩), ("phi permutation", ⟨[reorderedPhi]⟩),
  ("phi without predecessors", ⟨[noIncomingPhi]⟩), ("i1 phi", ⟨[booleanPhi]⟩),
  ("duplicate functions and nonzero prefixes", ⟨[identitySource, loopSource, identitySource, duplicateSource]⟩)]

theorem selected_builder_readback (m : ValidatedModule) :
    ∃ result, reverseModule (lowerValidated m).1 (lowerValidated m).2 = .ok result ∧ result.Equiv m.val :=
  reverseModule_represents m (lowerValidated_represents m)

theorem i1_stored_one : storedValue (.int 1) (.intConst (-1)) = .intConst 1 := by decide
theorem i1_normalized_minus_one : (storedValue (.int 1) (.intConst (-1))).normalize (.int 1) = .intConst (-1) := by decide

def run : IO Unit := do
  for (name, source) in cases do
    let .ok valid := validate source | throw (IO.userError (name ++ ": unexpectedly rejected"))
    let (ctx, root) := lowerValidated valid
    let .ok output := reverseModule ctx root | throw (IO.userError (name ++ ": decoder failed"))
    unless decide (output.Equiv source) do throw (IO.userError (name ++ ": source equivalence failed"))
    if name == "i1" then
      let expected : ResolvedModule := ⟨[⟨booleanSource.header, #[⟨[
        .bin (.bin .or (.int 1) (.intConst 1) (.intConst 1))], .ret (.intConst 1)⟩]⟩]⟩
      unless output == expected do throw (IO.userError "i1 exact stored spelling failed")
    if name == "phi permutation" then
      unless output == (⟨[loopSource]⟩ : ResolvedModule) do
        throw (IO.userError "predecessor-order phi reconstruction failed")
    let .ok text := LLVMParser.printLLVM ctx root | throw (IO.userError (name ++ ": print failed"))
    let .ok (reparsed, reparsedRoot) := LLVMParser.parseAndLower text
      | throw (IO.userError (name ++ ": printed text was rejected"))
    unless LLVMParser.printLLVM reparsed reparsedRoot == .ok text do
      throw (IO.userError (name ++ ": print/import/print changed text"))
    IO.println ("READBACK_PASS " ++ name)
  IO.println ("DIRECT_READBACK_RUNTIME_OK " ++ toString cases.length)

#eval run
#print axioms selected_builder_readback
#print axioms i1_stored_one
#print axioms i1_normalized_minus_one
end Veir.LLVMReadback.Examples
