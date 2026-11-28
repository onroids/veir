# Skeleton importer and graph round trip

This branch preserves verification evidence for the proposed importer. It is an
audit branch, based on `experiment/skeleton-representation` at `38161baeba`.
Its migration proofs belong outside the maintained implementation.

The checked result: a graph representing a validated expansion with printable
global function names prints and reparses to a rooted-isomorphic graph. The
printer is unchanged. The new importer has a separate soundness/completeness
proof that imports no legacy lowerer or migration evidence.

## Start here

- [Importer.lean](Importer.lean): the text pipeline and independent correctness
  theorem. `Encodes` means source validity plus representation of its expansion.
- [Reimport.lean](Reimport.lean): the graph round-trip argument, assembled from
  source readback, parsing, normalization, expansion and graph uniqueness.
- [RoundTrip.lean](RoundTrip.lean): the supported graph domain, `PrintableModule`.
- [ImporterRoundTrip.lean](ImporterRoundTrip.lean): exact equality of the two
  pipeline presentations, and the round-trip theorem for the new text API.
- [Examples.lean](Examples.lean): parameters, duplicate function occurrences,
  a loop with forward SSA references, repeated CFG edges and an empty module.

Build the complete audit with the repository's pinned Lean toolchain:

```sh
lake build RefactorAudit
```

The library root also runs dependency and axiom audits. Its theorems use only
`propext`, `Classical.choice` and `Quot.sound`. Neither the admitted Boolean
isomorphism-checker correctness theorem nor the original admitted graph
round-trip statement is a dependency. The audit rejects an empty set of owned
declarations, so moving a module cannot silently disable its checks.

## The two boundaries

The source-to-graph relation does not mention execution:

```lean
Encodes ctx root m :=
  ∃ h : ModuleDomain m, Represents ctx root (expand ⟨m, h⟩)

lowerResolved_correct :
  Encodes ctx root m ↔
    ∃ ctx' root', lowerResolved m = .ok (ctx', root') ∧
      RootedIso ctx root ctx' root'
```

`ParsesModule` composes the lexical/syntactic relation, name resolution and
`Encodes`. `parseAndLower_correct` proves the corresponding execution/isomorphism
equivalence for text. The proof uses generic representation uniqueness and
transport; it needs no new LLVM-specific graph uniqueness proof.

The corrected printer domain is structural, with a lexical condition on names:

```lean
PrintableModule ctx root :=
  ∃ m : ValidatedModule,
    Represents ctx root (expand m) ∧ PrintableNames m.val

print_round_trip (h : PrintableModule ctx root) :
  ∃ ctx' root',
    (printLLVM ctx root >>= parseAndLower) = .ok (ctx', root') ∧
    RootedIso ctx root ctx' root'
```

This includes roots embedded in a larger context. It does not assume that the
printer succeeds, and it guarantees graph isomorphism rather than retention of
the original source spelling. It replaces the proposed header-only premise:
that premise also admits malformed function bodies and is insufficient.

The source domain is the current integer/control-flow fragment's accepted
boundary. It checks references, entry/successor restrictions, phi ordering,
predecessor multiplicities and agreement, phi types, and branch condition types.
It does not claim LLVM verifier correctness, dominance, positive widths,
binary/return type matching, or global symbol uniqueness.

## How the proof composes

1. [Equivalence/Bridge.lean](Equivalence/Bridge.lean) relates the original graph
   relation to the new representation. This lets the audit reuse the existing
   decoder correctness theorem.
2. [PrintableSource.lean](PrintableSource.lean) proves that the regenerated AST
   is printable and parses exactly, including its canonical local names.
3. [NormalizedPhi/Resolution.lean](NormalizedPhi/Resolution.lean) proves that
   successful name resolution normalizes phi values. Together with
   [Transport.lean](NormalizedPhi/Transport.lean), this preserves acceptance of
   the regenerated source. Equivalence alone is insufficient: repeated `i8`
   inputs `0/256` and `0/0` are equivalent after normalization but differ under
   raw phi agreement. The negative boundary remains checked in
   [Examples.lean](NormalizedPhi/Examples.lean).
4. [ExpansionEquivalence/Functions.lean](ExpansionEquivalence/Functions.lean)
   proves that equivalent validated sources expand to the same skeleton.
   Generic representation uniqueness then proves graph isomorphism.

No normalization step was inserted into validation and no printer behavior was
changed to make the theorem hold.

## What remains before replacing the default importer

The migration bridge's backward direction still uses the old allocator. The
round-trip proof therefore cannot be copied wholesale into production. Decoder
readback must instead be proved directly from `Represents`, preserving its
runtime while removing the old lowering predicates and allocation proofs.

The default importer has not switched on this branch. Production integration
must also consolidate shared source-equivalence lemmas rather than retain every
isolated proof checkpoint as a separate library. The small composition proof
is not the whole cost: all support proofs are included here, and the underlying
VeIR and selected builder sources remain dependencies.

[CostComparison.md](CostComparison.md) gives the original and selected source
inventories with consistent categories and explicit remaining costs.

This audit is based on existing source/decoder proofs plus the selected direct
builder. It is separate from LLVM differential testing; compilation and axiom
audits do not replace that external oracle.
