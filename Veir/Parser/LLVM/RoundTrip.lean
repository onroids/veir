import Veir.Parser.LLVM.Importer
import Veir.Parser.LLVM.Printer
import Veir.Parser.LLVM.Readback
import Veir.Parser.LLVM.Equivalence
import Veir.Parser.LLVM.PrintableSource

/-! Graph round trips compose readback, source printing, name resolution and
expansion. Local names and phi-input order may change; literal values are canonical
and the rooted graph is preserved up to isomorphism. -/
namespace Veir.LLVMParser
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend Skeleton PrintableSource

variable {ctx : WfIRContext OpCode} {root : OperationPtr}

/-- A graph representing supported source whose retained global names can be printed.
Local names are regenerated and need no additional hypothesis. -/
def PrintableModule (ctx : WfIRContext OpCode) (root : OperationPtr) : Prop :=
  ∃ m : ValidatedModule, Represents ctx root (expand m) ∧ PrintableNames m.val

/-- Printing a represented module produces text that parses and resolves to
an equivalent source, without referring to the graph construction algorithm. -/
theorem print_resolve (m : ValidatedModule) (h : Represents ctx root (expand m))
    (hn : PrintableNames m.val) :
    ∃ ast : LLVMParserProp.Module, ∃ g : ResolvedModule,
      printLLVM ctx root = .ok ast.print ∧ parse ast.print = .ok ast ∧
      resolveModule ast = some g ∧ g.Equiv m.val := by
  obtain ⟨r, hr, he⟩ := LLVMReadback.reverseModule_represents m h
  have domain := LLVMSource.Equivalence.moduleDomain_transport m.property he
  have nonempty : ∀ f ∈ r.funcs, 0 < f.blocks.size := by
    intro f hf
    obtain ⟨entry, hentry, _⟩ := (domain.functions f hf).entry
    exact (Array.getElem?_eq_some_iff.mp hentry).1
  obtain ⟨g, hg, hge⟩ := resolve_round_trip_of_refs r (fun f hf => (domain.functions f hf).references)
  exact ⟨unresolveModule r, g, by simp [printLLVM, hr, Except.map],
    unresolve_parse_print r (printableNames_of_equiv he hn) nonempty,
    hg, LLVMSource.Equivalence.moduleEquiv_trans (by simpa only [domain.canonical] using hge) he⟩

/-- Printing and reparsing preserves the represented rooted graph. Canonical
literals make the decoded and re-resolved source agree exactly up to names and phis. -/
theorem parseAndLower_printLLVM_round_trip (h : PrintableModule ctx root) :
    ∃ ctx' root', (printLLVM ctx root >>= parseAndLower) = .ok (ctx', root') ∧
      RootedIso ctx root ctx' root' := by
  obtain ⟨m, represented, names⟩ := h
  obtain ⟨ast, g, hp, ht, hr, he⟩ := print_resolve m represented names
  have domain := LLVMSource.Equivalence.moduleDomain_transport m.property he
  obtain ⟨v, hv⟩ := (validate_accepts (m := g)).mpr (by simpa only [domain.canonical] using domain)
  have hs : v.val = g := (validate_preserves hv).trans domain.canonical
  have trees : expand v = expand m := LLVMFrontend.Equivalence.expand_eq_of_equiv v m
    (by simpa only [hs] using he)
  have rebuilt : Represents (lowerValidated v).1 (lowerValidated v).2 (expand m) := by
    simpa only [trees] using lowerValidated_represents v
  refine ⟨(lowerValidated v).1, (lowerValidated v).2, ?_,
    Uniqueness.represents_unique represented rebuilt⟩
  simp [hp, parseAndLower, ht, hr, lowerResolved, hv, Except.map, Except.mapError,
    bind, Except.bind]

end Veir.LLVMParser
