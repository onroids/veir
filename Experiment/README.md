This experiment separates LLVM translation from the mechanics of constructing a
VeIR graph. Its input is the existing `ResolvedModule`: parsing and name
resolution have already replaced local names with definition and block IDs.

```text
resolved LLVM source
        │ validate: check the supported source domain
        ▼
validated source
        │ expand: describe operations, nesting and references
        ▼
ordered skeleton
        │ build: fill records and connect their links
        ▼
well-formed VeIR graph
```

The composition is in [LLVM/Lowering.lean](LLVM/Lowering.lean). `lowerValidated`
expands the source and calls the generic builder; its proof follows directly
from their separate contracts. Start there, then read
the following boundaries.

| Boundary | What a reviewer checks | Established contract |
| --- | --- | --- |
| [Source domain](LLVM/Source/Domain.lean) | Which resolved programs are supported | Clauses for references, entry, successors, phi placement/inputs/types and branch conditions |
| [Validator](LLVM/Validator.lean) | Check order and located diagnostics | Success exactly when the source satisfies those clauses; the source itself is preserved |
| [Expansion](LLVM/Expansion.lean) | The intended LLVM-to-VeIR translation | [Every emitted reference has a definition in the tree](LLVM/Closure.lean) |
| [Skeleton interpretation](Skeleton/Schema.lean) | Which graph observations must agree | `Represents` specifies ordered containment, operation data and reference targets through an injective placement |
| [Generic builder](Skeleton/Build.lean) | How VeIR records and links are produced | Every closed skeleton produces a `WfIRContext` satisfying `Represents` |

The skeleton is a tree of operations, regions and blocks. SSA operands and branch
destinations are paths into that tree, so reference cycles do not make the tree
recursive. A loop's phi becomes a block argument; each branch supplies the
appropriate incoming value. Forward references work because expansion computes
definition positions before emitting uses. Literal operands introduce constant
operations at their use sites. Repeated edges and repeated uses remain distinct.

`Represents` observes the graph through those paths. It says nothing about which
numeric allocation IDs the builder chooses. VeIR's `WfIRContext` separately
certifies the internal parent, sibling and use-list links. The builder handles
general operation codes and arbitrary nested containment; LLVM rules live in
the source domain and expansion.

The builder enumerates structural paths, assigns IDs, indexes use occurrences,
and fills the final arena records. Its proofs read those records to establish
ownership, ordered containment and use chains, and valid references. The core
needs only `IsOpCode`. Placement still uses list searches, so construction has
not been tuned for large wide graphs.

The supported LLVM fragment currently has integer parameters and returns,
`and`, `or`, `xor`, phi nodes, and unconditional/conditional branches. Its source
domain preserves the existing lowerer's acceptance policy: it checks phi and
condition types but does not impose binary/return type equality, dominance,
positive integer widths or unique function names. These are deliberate limits
of the current contract, visible in the source-domain definition.

Run `lake build Experiment` to check the experimental library and its included
diagnostic and structural fixtures. It is separate from the default build
targets. The published composition was also compared with the existing importer
on 38 inputs: acceptance agreed on all; the 36 accepted cases passed graph
checks in both directions and printed identically. That comparison shares the
existing parser/resolver and is not differential testing against LLVM.

An external migration proof establishes that this representation and the existing
`LowersModule` relation describe exactly the same graphs, with the same source
domain. It permits embedded roots and repeated function occurrences. Migration
proofs are kept outside the production tree. Integration into the default importer
and a corrected graph printer/parser round-trip theorem remain separate work.
