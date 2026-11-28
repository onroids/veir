The LLVM fragment parser separates source syntax, name resolution, LLVM
translation and VeIR graph construction. The public API is
[`Veir.LLVMParser`](../LLVMParser.lean): `parseAndLower` imports text and
`printLLVM` reconstructs text with regenerated local names.

```text
LLVM text
    │ lex, parse, resolve local names to definition and block IDs
    ▼
resolved source
    │ canonicalize source and validate the supported domain
    ▼
validated source
    │ expand operations, nesting and references
    ▼
ordered skeleton
    │ fill arena records and connect links
    ▼
well-formed VeIR graph
```

Start with [Lowering.lean](Lowering.lean). `lowerValidated` expands the source
and calls the generic builder; its proof composes their separate contracts.
The main boundaries are:

| Boundary | What a reviewer checks | Established contract |
| --- | --- | --- |
| [Source domain](Source/Domain.lean) | Canonical source and supported references, control flow, phi placement and types | Named `canonical` and `functions` clauses independent of validator execution and graph allocation |
| [Validator](Validator.lean) | Canonicalization, check order and located diagnostics | `validate m` succeeds exactly when `m.canonicalize` satisfies the domain; its result contains that canonical source |
| [Expansion](Expansion.lean) | LLVM-to-VeIR translation | [Every emitted reference has a definition](Closure.lean) |
| [Skeleton interpretation](../../IR/Skeleton/Schema.lean) | Ordered containment, operation data and reference targets | `Represents` describes the graph through an injective placement |
| [Generic builder](../../IR/Skeleton/Build.lean) | Arena records, ownership and use chains | Every closed skeleton builds a `WfIRContext` satisfying `Represents` |
| [Decoder](Readback/Runtime.lean) | Source IDs, constants, instructions and reconstructed phis | [Every represented module decodes to its exact validated source](Readback.lean) |
| [Text composition](RoundTrip.lean) | Printability and normalization at the source boundary | Printing and reparsing preserves the rooted graph up to isomorphism |

[Control-flow validation](Source/ControlFlow.lean) is implemented and proved
once. It reports a [named failure](Source/Failure.lean) with a block
and instruction position; the validator adds the function index and name.
It checks for an entry block and entry phis first, then all successor edges in
source order, then phis in block and instruction order. A phi's predecessor
mismatch takes priority over conflicting incoming values. Reference bounds,
phi types and condition types follow as separate passes. Duplicate edges retain
their multiplicity throughout these checks.

The skeleton is a tree of operations, regions and blocks. SSA operands and branch
destinations are paths into that tree, so cyclic references do not make the tree
recursive. A phi becomes a block argument; branches supply its incoming values.
Expansion computes definition positions before emitting uses. Literal operands
introduce constant operations at their use sites. Repeated edges and uses remain
distinct. The generic builder enumerates paths, assigns IDs, indexes uses and
fills the final records. Its core needs only `IsOpCode`; LLVM rules live above it.
Placement still uses list searches and has not been tuned for large wide graphs.

Three theorem statements connect the stages:

- [`parseAndLower_correct`](Importer.lean): a graph satisfies `ParsesModule`
  exactly when importing succeeds and returns a rooted-isomorphic graph.
- [`reverseModule_represents`](Readback.lean): decoding any represented,
  validated source succeeds and recovers that exact source module. This
  includes embedded roots and does not depend on the builder's allocation IDs.
- [`parseAndLower_printLLVM_round_trip`](RoundTrip.lean): for a `PrintableModule`,
  printing and importing succeeds and preserves its rooted graph.

`PrintableModule` requires the supported source/graph representation and printable
global function names. Internal well-formed links alone are insufficient: the
operation kinds and bodies must also belong to the supported fragment. Local
names are regenerated. [Canonicalization](Source/Canonical.lean) at validation
sorts phi incoming lists by predecessor ID, preserves duplicate edges, and names
parameters `arg0`, `arg1`, and so on. Function names, types, block order and
instruction order are retained. Resolution itself preserves the declared
parameter names and incoming-list order. Resolution and validation use
`IntegerAttr.normalizeValue`, matching the decoder's stored values: signless `i1`
uses `0` or `1`, other signless widths use signed values, and width zero uses `0`.
The decoder's existing predecessor enumeration and generated names recover this
normal form exactly. Resolution of the regenerated canonical source is exact too;
the graph round trip still concludes rooted isomorphism, since allocation IDs
may differ. No arbitrary-input text round trip is asserted.

The raw `ResolvedModule` API also canonicalizes **before** checking phi agreement.
Repeated incoming values `0` and `256` at `i8`, or `-1` and `1` at `i1`, therefore
agree and are accepted when the other clauses hold. At those widths, values `0`
and `1` still disagree. This deliberately changes the earlier raw API to match text resolution.
`validate_preserves` states that the returned value equals `m.canonicalize`,
not that it equals an arbitrary raw input `m`.

For semantic review, read `Lexes` in [LLVMLexer.lean](../LLVMLexer.lean),
`Module.Spells` in [LLVMAST.lean](../LLVMAST.lean), `ResolvesModule` in
[NameResolutionSketch.lean](../NameResolutionSketch.lean), then `ModuleDomain`,
`expand`, `Represents` and [`RootedIso`](../../IR/RootedIso.lean), together with
the three statements above. These definitions compose smaller token, syntax,
reference and graph relations; their short wrappers are not the entire
specification. The proofs establish the implementation's relation to this
model. Review of the model and comparison with LLVM remain separate checks.

The current fragment has integer parameters and returns, `and`, `or`, `xor`,
phi nodes, and unconditional/conditional branches. Its source domain checks phi
and condition types but leaves binary/return type equality, dominance, positive
integer widths and unique function names unrestricted. These structural policies
remain visible in `FunctionDomain`; normalization introduces no additional guards.

Run `lake build Veir UnitTest` to check the library and included diagnostics,
structural, normalization and decoder fixtures. The decoder fixtures exercise
16 concrete builder outputs, including loops, forward references, repeated
edges/functions, zero-width integers and phi input permutations. They also check
print/import/print stability. Canonical-source fixtures compare raw and textual
wrapping phis, actual disagreement, width zero and boolean spellings. The earlier
migration comparison covered 38 inputs;
all agreed on acceptance, and all 36 accepted cases agreed on rooted structure
and printed text. It shares this parser/resolver and is not an LLVM oracle.

The old/new graph-equivalence proof is retained separately on the
[`audit/skeleton-round-trip`](https://github.com/onroids/veir/tree/audit/skeleton-round-trip/RefactorAudit)
branch. It is migration evidence; the maintained parser, decoder and round-trip
proofs have no dependency on the removed implementation or that audit.
