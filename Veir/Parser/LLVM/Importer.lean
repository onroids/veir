import Veir.Parser.LLVM.Lowering
import Veir.IR.Skeleton.Transport

/-! Text importer correctness using only source validation, pure expansion and
the generic graph representation. The graph contract is independent of its allocator. -/
namespace Veir.LLVMParser

open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend Skeleton

/-- The source is supported and its expansion describes the rooted graph. -/
def Encodes (ctx : WfIRContext OpCode) (root : OperationPtr) (m : ResolvedModule) : Prop :=
  ∃ h : ModuleDomain m, Represents ctx root (expand ⟨m, h⟩)

theorem lowerResolved_correct :
    Encodes ctx root m.normalizeLiterals ↔
      ∃ ctx' root', lowerResolved m = .ok (ctx', root') ∧ RootedIso ctx root ctx' root' := by
  constructor
  · rintro ⟨domain, represented⟩
    obtain ⟨valid, hv⟩ := validate_accepts.mpr domain
    have he : valid = ⟨m.normalizeLiterals, domain⟩ := Subtype.ext (validate_preserves hv)
    subst valid
    refine ⟨(lowerValidated ⟨m.normalizeLiterals, domain⟩).1, (lowerValidated ⟨m.normalizeLiterals, domain⟩).2, ?_,
      Uniqueness.represents_unique represented (lowerValidated_represents _)⟩
    simp [lowerResolved, hv, Except.map]
  · rintro ⟨ctx', root', run, iso⟩
    obtain ⟨valid, source, represented⟩ := lowerResolved_sound run
    have encoded : Encodes ctx root valid.val :=
      ⟨valid.property, Transport.represents_transport iso.symm represented⟩
    simpa only [source] using encoded

/-- Lex, parse, resolve names, then validate, expand and construct the graph. -/
def parseAndLower (src : String) : Except String (WfIRContext OpCode × OperationPtr) := do
  let ast ← (parse src).mapError (fun err => s!"parse: {reprStr err}")
  let some resolved := resolveModule ast | .error "resolveModule failed"
  (lowerResolved resolved).mapError Diagnostic.render

/-- The lexical/syntactic relation, name resolution and graph representation. -/
def ParsesModule (src : String) (ctx : WfIRContext OpCode) (root : OperationPtr) : Prop :=
  ∃ ast m, ParsesTo src.toList ast ∧ ResolvesModule ast m ∧ Encodes ctx root m

theorem parseAndLower_eq_ok_iff :
    parseAndLower src = .ok (ctx, root) ↔
      ∃ ast m, ParsesTo src.toList ast ∧ ResolvesModule ast m ∧
        lowerResolved m = .ok (ctx, root) := by
  simp only [parseAndLower, Except.bind_eq_ok, ← parse_correct, ← resolveModule_iff]
  constructor
  · rintro ⟨ast, parsed, lowered⟩
    cases hr : resolveModule ast with
    | none => simp [hr] at lowered
    | some m =>
      exact ⟨ast, m, Except.eq_ok_of_mapError_eq_ok parsed, hr,
        Except.eq_ok_of_mapError_eq_ok (by simpa [hr] using lowered)⟩
  · rintro ⟨ast, m, parsed, resolved, lowered⟩
    exact ⟨ast, by simp [parsed, Except.mapError], by simp [resolved, lowered, Except.mapError]⟩

theorem parseAndLower_correct :
    ParsesModule src ctx root ↔
      ∃ ctx' root', parseAndLower src = .ok (ctx', root') ∧ RootedIso ctx root ctx' root' := by
  constructor
  · rintro ⟨ast, m, parsed, resolved, encoded⟩
    have canonical := resolveModule_normalized ((resolveModule_iff _ _).mpr resolved)
    obtain ⟨ctx', root', run, iso⟩ := (lowerResolved_correct (m := m)).mp (by simpa only [canonical] using encoded)
    exact ⟨ctx', root', parseAndLower_eq_ok_iff.mpr ⟨ast, m, parsed, resolved, run⟩, iso⟩
  · rintro ⟨ctx', root', run, iso⟩
    obtain ⟨ast, m, parsed, resolved, lowered⟩ := parseAndLower_eq_ok_iff.mp run
    have canonical := resolveModule_normalized ((resolveModule_iff _ _).mpr resolved)
    exact ⟨ast, m, parsed, resolved, by
      simpa only [canonical] using lowerResolved_correct.mpr ⟨ctx', root', lowered, iso⟩⟩


end Veir.LLVMParser
