import RefactorAudit.Importer
import RefactorAudit.RoundTrip

namespace Veir.LLVMFrontend.Importer

open LLVMParserProp NameResolutionSketch SkeletonPrototype

/-- The independently specified public pipeline is the one used by the earlier
composition checkpoint; grouping parse/resolution does not change execution. -/
theorem parseLower_eq (text : String) : RoundTrip.parseLower text = parseAndLower text := by
  cases hp : parse text with
  | error =>
    simp [RoundTrip.parseLower, RoundTrip.resolveText, parseAndLower, hp,
      Except.mapError, bind, Except.bind]
  | ok ast =>
    cases hr : resolveModule ast <;>
      simp [RoundTrip.parseLower, RoundTrip.resolveText, parseAndLower, hp, hr,
        Except.mapError, bind, Except.bind, pure, Except.pure] <;> rfl

/-- Corrected supported-graph round trip for the independent text API.
This theorem still uses the external readback migration bridge. -/
theorem print_round_trip (h : RoundTrip.PrintableModule ctx root) :
    ∃ ctx' root',
      (LLVMParser.printLLVM ctx root >>= parseAndLower) = .ok (ctx', root') ∧
      RootedIso ctx root ctx' root' := by
  have same := funext parseLower_eq
  simpa only [same] using RoundTrip.printable_round_trip h

#print axioms parseLower_eq
#print axioms print_round_trip

end Veir.LLVMFrontend.Importer
