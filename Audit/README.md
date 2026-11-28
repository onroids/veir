# Canonical-source migration audit

This audit belongs on `audit/canonical-source`, separate from the production
parser branch. It compares these source revisions:

| Revision | Meaning |
| --- | --- |
| `58be3476799b6b41d6dbc36e7fdfd0e252297459` | Old resolver and validator |
| `90deec44cd0b28f7cd6a25d7ed8a9566c8c10a86` | Canonical literals at resolution and validation |

The production files are unchanged by this branch. The only build-configuration
addition is the explicitly selected `Audit` library.

## Claims and boundaries

For every parser AST, the new resolver returns the old resolver's result mapped
through `ResolvedModule.normalizeLiterals`. For every successful old resolution,
the new structural checker on the canonicalized source returns exactly the old
diagnostic result, including its clause, location and first-error priority.

For every input string, both public `parseAndLower` versions have the same
`Except String Unit` result after erasing the successful graph. The old and new
checks are compiled separately and identify their actual public parser with the
same extracted `OldFrontend.checkText`. This proves identical text acceptance
and identical rendered errors. It does **not** assert equality of successful
graph outputs.

The separate expansion audit proves that canonicalization leaves the expansion
tree exactly unchanged for arbitrary raw source. It also proves that canonical
validated witnesses have exactly the old structural expansion range, with any
predicate on the retained function headers. Instantiating the tree predicate
with graph representation and the header predicate with printable names gives
the corresponding graph and printable range claim. These claims do not depend
on the text-diagnostic theorem.

Raw resolved-source calls intentionally change: `validate m` checks and returns
`m.normalizeLiterals`. Thus a repeated-edge phi with i8 values `[0, 256]` now
accepts, as text resolution already did; `[0, 1]` still rejects. Stored i1 true is
`+1`, including source `-1`. No equivalence of arbitrary-raw old/new acceptance
is claimed. The executable examples in `CanonicalMigration/RawBoundary.lean`
check this boundary.

## Proof map

| Files | Role |
| --- | --- |
| `CanonicalMigration/OldResolver`, `OldValidator`, `OldFrontend` | Extracted old executable definitions |
| `CanonicalMigration/Resolver` | Resolver mapping for all ASTs |
| `CanonicalMigration/SignedPhis`, `Shape`, `Diagnostics` | Exact diagnostics on the old resolver's range |
| `CanonicalMigration/Frontend` | New public parser's erased result |
| `OldSide/ExtractionAudit`, `OldPublicComparison` | Old definition identities and public parser's erased result; old provider only |
| `CanonicalSource/Core`, `Link`, `Domain` | Normalization facts, definitional links, structural-domain preservation |
| `CanonicalSource/RawExpansion`, `Expansion` | Expansion identity and range preservation |
| `CanonicalSource/Checks`, `Checks`, `OldSide/Checks` | Dependency restrictions and standard-axiom checks |

Declaration namespaces remain `Veir.CanonicalMigration` and
`Veir.CanonicalSource`. The 21 relocated files preserve the frozen proof bodies
byte for byte; only their imports change. `PROVENANCE.json` records the original
and relocated hashes. `CanonicalSource/Core` deliberately retains the complete
99-line frozen normalization prototype, including its optional subtype,
equivalence and resolver helpers; those extra helpers are included in the audit
cost and are not proposed production additions. All audit support is charged,
including extracted executable definitions and the old-side checks.

| Retained Lean source | Physical lines | Nonblank, noncomment lines |
| --- | ---: | ---: |
| Frozen text audit, 14 files | 770 | 623 |
| Frozen expansion audit, 7 files, including its audit support | 432 | 342 |
| Package roots and complete axiom checks, 4 files | 40 | 35 |
| **Total, 25 files** | **1,242** | **1,000** |

The reproduction shell script, this guide and the hash manifest are additional
packaging files; they are not included in the Lean counts. No audit code is
counted as a production reduction.

## Reproduction

Use the repository's pinned Lean toolchain and dependencies. In this checkout:

```sh
lake build Audit
```

That target never imports the old-side identity files. To check the old half,
prepare a separate checkout at the old revision and build its importer:

```sh
git worktree add --detach ../canonical-source-old 58be3476799b6b41d6dbc36e7fdfd0e252297459
(cd ../canonical-source-old && lake build Veir.Parser.LLVM.Importer)
bash Audit/check-old.sh ../canonical-source-old
```

The script verifies the old revision and clean tracked source. It compiles the
same shared extraction files against old dependencies, putting audit objects in
this checkout's `.lake/audit-old`; it does not copy new-version objects into the
old environment or change either checkout's source. `RawExpansion.lean` is also
compiled against both revisions and links each actual expansion by `rfl`.
Both audit roots check every declaration in the audit namespaces for axioms:
only `propext`, `Classical.choice` and `Quot.sound` are permitted. The expansion
audit additionally rejects graph-building, decoder and importer proof imports.

The proof sources and provenance are sufficient to reproduce the audit; no
external evidence directories, precompiled audit objects or retained logs are
required.
