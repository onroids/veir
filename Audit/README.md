# Shared validation migration audit

This branch preserves external equivalence evidence for the source-validation
refactor from `83662200deda40eddda93ad8c01f182c37ec0658` to production
`5146ba0a30636c14c84fe2c52a6b3f7df111123b`. Production does not import `Audit`.

`SharedValidation/Frozen.lean` extracts the old plain and located checker bodies.
The old-only links identify those bodies with the actual old definitions.
`NewCFG.lean` proves exact correspondence with the new single source traversal,
including failure priority, clause and every diagnostic position, for all raw
inputs. No validity or successful-run premise is added.

`Reference.lean` retains old validation and importer control flow with an erased
`CheckerSound` certificate for subtype construction. Each side proves that
certificate and its existence. `Frozen.proof_independent` proves that all results
are independent of the certificate. The side headline theorems have no premises:

- `checkCFG_exact`, `checkFunction_exact`, `checkModule_exact`: complete diagnostics.
- `validate_exact`: complete validated source values, modulo proof irrelevance.
- `lowerResolved_exact`, `parseAndLower_exact`: complete `Except` results,
  including successful allocated contexts and root pointers.

The old and new links are compiled in separate environments against the same
reference bodies. Their only reference-term difference is an erased proof,
covered explicitly by `proof_independent`. Parsing, resolution, canonicalization,
independent domain clauses, expansion, graph schema and builder are unchanged.
The optional rendered-String comparison for the retired plain interface is not
asserted; no compatibility adapter is retained in production.

`Support.lean` audits all declarations originating in the retained audit modules,
including generated helpers. It allows only `propext`, `Classical.choice` and
`Quot.sound`; rejects legacy/admitted graph comparisons; and checks that extracted
checker dependencies do not reach the actual checker definitions. This prevents
a circular comparison of an implementation to itself. Lake may replay the
existing `rootedIso?_eq_true_iff` admission warning from its imported
module; that declaration is outside every audited dependency closure.

## Reproduce

With the repository's pinned Lean toolchain and dependencies prepared:

```sh
lake build Audit
```

Separately check the old links against a clean checkout at the exact old revision,
with its `Veir.Parser.LLVM.Importer` target already built:

```sh
python3 Audit/check-old.py /path/to/old-checkout
```

The old checker uses the matching installed compiler directly, performs no Lake
operation or download, writes only this audit checkout's `.lake/audit-old`, and
verifies that the old provider's source and artifact hashes/mtimes are unchanged.
Set `LEAN_BIN` if that compiler is installed outside the usual Elan path. Preserve
both checkouts and their pinned sources when reproducing the cross-version gate.

No old-only source is imported by the new `Audit` library root. No migration code
is imported by the maintained production library. [PROVENANCE.json](PROVENANCE.json) records source revisions, extraction ranges,
relocation hashes and dependency checks. [COSTS.json](COSTS.json) accounts for all
retained audit helpers and imported sources. These tracked records and the pinned
Git revisions suffice to identify the compared implementations.
