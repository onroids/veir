# Canonical-order migration audit

This library is maintained only on the separate `audit/canonical-order` branch.
Production files are unchanged by the audit package.

| Revision | Validation boundary |
| --- | --- |
| `90deec44cd0b28f7cd6a25d7ed8a9566c8c10a86` | Canonical integer literals |
| `83662200deda40eddda93ad8c01f182c37ec0658` | Canonical literals, stable phi predecessor order and `arg{i}` parameter names |

## What is proved

`CanonicalFacts.canonical_check` compares the complete `Except Diagnostic`
result for **every raw resolved module**. The new full normalizer and the old
literal-only normalizer produce identical checker success or failure, including
the first failing clause, location and diagnostic fields. No validity premise is
required. Raw successful payloads may have different parameter spellings and
incoming-list order. Repeated edges retain their multiplicity.

`NewLinks.all_text` and `OldLinks.all_text` each identify the actual public
`parseAndLower` result, mapped to `Unit`, with the same extracted `frozenText`
function for **every `String`**. The separate checks establish identical text
success and exact error strings, including lexical, parsing, name-resolution and
validation failures. They do not equate successful allocated graph outputs.

`raw_input_expansion` in `CanonicalOrder/RawInput.lean` proves exact
expansion-tree equality for the two normalizers on the same raw
input whenever its literal-normalized functions satisfy `FunctionDomain`.
The raw input need not already be canonical.

The two `actual_range` theorems identify the old and new supported ranges with
the same independent literal-domain range. They preserve arbitrary predicates
on expansion trees and global signatures: function names, return types and
parameter types, in order. **Parameter spellings are excluded.**
`graph_range` and `printable_graph_range` specialize this equality at any fixed
`WfIRContext` and root using `Represents`; embedded roots are included. These
range claims are separate from the text-success/error observation. No pointwise
equality of allocated graphs or arbitrary full-header preservation is claimed.

Neither boundary adds dominance, positive-width or binary/return type-matching
requirements. The earlier literal policy already accepted wrapping phi agreement
such as i8 `[0, 256]`; this change preserves that behavior and rejection of actual
i8 `[0, 1]` disagreement.

## Source layout and accounting

The 17 common modules in `CanonicalOrder/` compile unchanged against both
versions. `CanonicalOrder/NewLinks.lean` uses only the new interfaces;
`OldSide/OldLinks.lean` uses only the old ones. Original declaration namespaces
are retained, chiefly `Veir.FullCanonicalAudit`, together with the explicitly
named migration definitions and helpers.

`Relations`, `RelationFacts` and the three `Expansion*` modules retain old
source-equivalence reasoning solely for this audit. `Resolver` and `Checker`
are executable extractions; `Extraction` proves their identities against each
actual implementation. `Canonical` copies the new normalizer and its pure proof
prefix. `Common`, `CFG` and `Passes` prove diagnostic preservation; `Text`,
`Range` and `RawInput` establish the observations above.

All 19 relocated Lean files preserve proof bodies and namespaces byte for byte;
only imports change. `PROVENANCE.json` records original/relocated hashes, source
revisions, extraction provenance, shared-definition hashes and complete costs.
Copied executable code, unused retained helpers, proof support, statements,
checks and scaffolding are all counted. The package's axiom-checking sources are
additional audit code, not production savings. Imported project dependencies
are recorded separately and overlap between the two checks; they are not
additional independent implementations. Lean, Std and Init use the repository's
pinned toolchain.

| Retained Lean source | Physical lines | Nonblank, noncomment lines |
| --- | ---: | ---: |
| Frozen audit, extracts and addendum, 19 files | 1,141 | 912 |
| Package roots and complete axiom checks, 4 files | 55 | 50 |
| **Total, 23 files** | **1,196** | **962** |

The reproduction shell script, this guide and the provenance manifest are
additional packaging files, outside the Lean counts.

## Reproduction

In this checkout, using its pinned toolchain and dependencies:

```sh
lake build Audit
```

This target excludes all old-side-only files. Prepare the old revision separately:

```sh
git worktree add --detach ../canonical-order-old 90deec44cd0b28f7cd6a25d7ed8a9566c8c10a86
(cd ../canonical-order-old && lake build Veir.Parser.LLVM.Importer Veir.Parser.LLVM.PrintableSource)
bash Audit/check-old.sh ../canonical-order-old
```

The script verifies the old revision and clean tracked files, clears inherited
object-search paths, and compiles the identical common audit sources followed
by the old links. Its outputs go to this checkout's `.lake/audit-old`. It does
not modify either source tree or mix old and new dependency objects.

Both audit roots check every declaration originating in the audit modules,
including helpers declared in production namespaces. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed. The checks reject dependencies
on the admitted Boolean graph checker, the legacy mutation lowerer and graph
round-trip theorems. Sources and provenance suffice to reproduce the package;
no private evidence path, retained log or precompiled audit object is needed.
