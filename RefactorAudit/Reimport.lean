import RefactorAudit.Equivalence.Bridge
import RefactorAudit.ExpansionEquivalence.Functions
import RefactorAudit.PrintableSource
import RefactorAudit.NormalizedPhi.Resolution
import RefactorAudit.DomainFacts
import Experiment.LLVM.Lowering

/-! External composition checkpoint for the selected direct-builder pipeline.
The migration bridge supplies the existing reverse-printer contract here; the
final production dependency plan must replace that bridge with a direct view. -/
namespace Veir.LLVMFrontend.RoundTrip

open LLVMParserProp NameResolutionSketch LLVMSource SkeletonPrototype
variable {ctx : WfIRContext OpCode} {root : OperationPtr}

def resolveText (source : String) : Except String ResolvedModule := do
  let parsed ← (parse source).mapError (fun e => s!"parse: {reprStr e}")
  let some resolved := resolveModule parsed | throw "resolveModule failed"
  return resolved

def parseLower (source : String) : Except String (WfIRContext OpCode × OperationPtr) := do
  let resolved ← resolveText source
  (lowerResolved resolved).mapError Diagnostic.render

theorem reverse_source_facts (m : ValidatedModule) {r : ResolvedModule} (he : r.Equiv m.val)
    (hn : RoundTripDomain.PrintableNames m.val) :
    RoundTripDomain.PrintableNames r ∧
      ∀ f ∈ r.funcs, ValidResolvedFunction f ∧ 0 < f.blocks.size := by
  refine ⟨RoundTripDomain.printableNames_of_equiv he hn, ?_⟩
  intro f hf
  obtain ⟨g, hg, hfg⟩ := ResolvesList.mem_left he hf
  have domain := m.property g hg
  refine ⟨RoundTripDomain.function_valid (RoundTripDomain.functionEquiv_symm hfg) domain.references, ?_⟩
  rw [RoundTripDomain.function_blocks_size hfg]
  obtain ⟨entry, hentry, _⟩ := domain.entry
  exact (Array.getElem?_eq_some_iff.mp hentry).1

/-- Printing a represented source produces text that parses and resolves to an
equivalent source. Acceptance by the graph lowerer is a separate source fact. -/
theorem print_resolve (m : ValidatedModule) (h : Represents ctx root (expand m))
    (hn : RoundTripDomain.PrintableNames m.val) :
    ∃ ast : LLVMParserProp.Module, ∃ g : ResolvedModule,
      LLVMParser.printLLVM ctx root = .ok ast.print ∧
      parse ast.print = .ok ast ∧ resolveModule ast = some g ∧ g.Equiv m.val := by
  obtain ⟨r, hr, he⟩ := RoundTripDomain.reverseModule_of_spec
    (LLVMGraphEquivalence.of_represents m.property h)
  obtain ⟨names, facts⟩ := reverse_source_facts m he hn
  obtain ⟨g, hg, hge⟩ := RoundTripDomain.resolve_round_trip_of_refs r (fun f hf => (facts f hf).1)
  exact ⟨unresolveModule r, g, by simp [LLVMParser.printLLVM, hr, Except.map],
    PrintableSource.unresolve_parse_print r names (fun f hf => (facts f hf).2),
    hg, RoundTripDomain.moduleEquiv_trans hge he⟩

/-- The printer's source re-resolves with normalized phis, so the exact validator
accepts it. Equivalent valid sources expand to the same skeleton, whose graph
representations are uniquely determined up to rooted isomorphism. -/
theorem print_parseLower_round_trip (m : ValidatedModule) (h : Represents ctx root (expand m))
    (hn : RoundTripDomain.PrintableNames m.val) :
    ∃ (ctx' : WfIRContext OpCode) (root' : OperationPtr),
      (LLVMParser.printLLVM ctx root >>= parseLower) = .ok (ctx', root') ∧
      RootedIso ctx root ctx' root' := by
  obtain ⟨ast, g, hp, ht, hr, he⟩ := print_resolve m h hn
  obtain ⟨v, hv⟩ := (validate_accepts (m := g)).mpr
    (NormalizedPhi.resolvedModule_domain m.property hr he)
  have hs : v.val = g := validate_preserves hv
  have trees : expand v = expand m := Equivalence.expand_eq_of_equiv v m (by simpa only [hs] using he)
  have represented : Represents (lowerValidated v).1 (lowerValidated v).2 (expand m) := by
    simpa only [trees] using lowerValidated_represents v
  refine ⟨(lowerValidated v).1, (lowerValidated v).2, ?_, Uniqueness.represents_unique h represented⟩
  rw [hp]
  change parseLower ast.print = .ok (lowerValidated v)
  have resolved : resolveText ast.print = .ok g := by
    simp [resolveText, ht, hr, Except.mapError, bind, Except.bind, pure, Except.pure]
  simp [parseLower, resolved, lowerResolved, hv, Except.map, Except.mapError, bind, Except.bind]

#print axioms print_resolve
#print axioms print_parseLower_round_trip

end Veir.LLVMFrontend.RoundTrip
