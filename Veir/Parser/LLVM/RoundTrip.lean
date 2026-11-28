import Veir.Parser.LLVM.Importer
import Veir.Parser.LLVM.Printer
import Veir.Parser.LLVM.Readback
import Veir.Parser.LLVM.PrintableSource

/-! Canonical validated source is recovered exactly by readback and resolution.
Graph round trips then follow from the importer representation contract. -/
namespace Veir.LLVMParser
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend Skeleton PrintableSource

variable {ctx : WfIRContext OpCode} {root : OperationPtr}

/-- A graph representing supported source whose retained global names can be printed.
Local names are regenerated and need no additional hypothesis. -/
def PrintableModule (ctx : WfIRContext OpCode) (root : OperationPtr) : Prop :=
  ∃ m : ValidatedModule, Represents ctx root (expand m) ∧ PrintableNames m.val

/-- Printing a represented module produces text that parses and resolves to
the exact validated source, independently of the graph construction algorithm. -/
theorem print_resolve (m : ValidatedModule) (h : Represents ctx root (expand m))
    (hn : PrintableNames m.val) :
    printLLVM ctx root = .ok (unresolveModule m.val).print ∧
      parse (unresolveModule m.val).print = .ok (unresolveModule m.val) ∧
      resolveModule (unresolveModule m.val) = some m.val := by
  have read := LLVMReadback.reverseModule_represents m h
  have nonempty : ∀ f ∈ m.val.funcs, 0 < f.blocks.size := by
    intro f hf
    obtain ⟨entry, hentry, _⟩ := (m.property.functions f hf).entry
    exact (Array.getElem?_eq_some_iff.mp hentry).1
  exact ⟨by simp [printLLVM, read, Except.map], unresolve_parse_print m.val hn nonempty,
    resolveModule_unresolve_of_canonical m.property.canonical (fun f hf => (m.property.functions f hf).references)⟩

/-- Printing and reparsing preserves the represented rooted graph. -/
theorem parseAndLower_printLLVM_round_trip (h : PrintableModule ctx root) :
    ∃ ctx' root', (printLLVM ctx root >>= parseAndLower) = .ok (ctx', root') ∧
      RootedIso ctx root ctx' root' := by
  obtain ⟨m, represented, names⟩ := h
  obtain ⟨hp, ht, hr⟩ := print_resolve m represented names
  have encoded : Encodes ctx root m.val.canonicalize := by
    rw [m.property.canonical]
    exact ⟨m.property, represented⟩
  obtain ⟨ctx', root', lowered, iso⟩ := lowerResolved_correct.mp encoded
  exact ⟨ctx', root', by
    simp [hp, parseAndLower, ht, hr, lowered, Except.mapError, bind, Except.bind], iso⟩

end Veir.LLVMParser
