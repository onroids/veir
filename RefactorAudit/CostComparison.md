# Original and selected source inventories

These are source snapshots, **not a finished replacement comparison**. The
original inventory includes the decoder and reverse proof. The selected snapshot
still excludes their replacement, the corrected round-trip proof and subsequent
source proofs. The old implementation remains in the tree.

Every number is a nonblank, noncomment source line (SLoC), read from the exact Git
objects. Each line is assigned once. Categories describe roles: whole theorem
statements and bodies count as proof; computable specifications and proof-support
definitions are classified by use. Such judgements affect columns, not totals.
Generated code, documentation and this audit branch are outside these snapshots.

## Original PR: `dcdb84fd3a3b0201a0a1bd8895356cc848ffe60a`

| Stage | Spec | Exec | Proof | Support | Checks | Scaffold | Total SLoC |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lexer | 114 | 124 | 356 | 0 | 30 | 5 | 629 |
| Parser + printer | 146 | 165 | 566 | 0 | 4 | 14 | 895 |
| Resolution + unresolution | 150 | 90 | 271 | 3 | 0 | 5 | 519 |
| Legacy lowering + proofs | 288 | 357 | 5228 | 75 | 0 | 193 | 6141 |
| Importer + graph printer | 16 | 7 | 35 | 0 | 0 | 5 | 63 |
| Rooted isomorphism | 57 | 92 | 89 | 3 | 0 | 17 | 258 |
| TOTAL | 771 | 835 | 6545 | 81 | 34 | 239 | 8505 |

The lowering row includes LLVMLowering and all eight original Lowering files,
including Allocation and Total. FunctionBody does not exist at this revision;
its predecessor is counted where defined. Parser+printer means AST text printing;
the graph decoder is included in lowering.

## Selected: `38161baeba51e64b4970c5e6919a02fdad17158d`

| Stage | Spec | Exec | Proof | Support | Checks | Scaffold | Total SLoC |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lexer | 114 | 124 | 356 | 0 | 30 | 5 | 629 |
| Parser + printer | 146 | 165 | 566 | 0 | 4 | 14 | 895 |
| Resolution + unresolution | 147 | 90 | 263 | 3 | 0 | 6 | 509 |
| Expansion + validator | 54 | 265 | 829 | 2 | 297 | 86 | 1533 |
| Skeleton foundation | 87 | 52 | 374 | 14 | 6 | 60 | 593 |
| Selected constructor | 11 | 92 | 1073 | 4 | 53 | 133 | 1366 |
| Integration root | 0 | 0 | 0 | 0 | 0 | 5 | 5 |
| Rooted isomorphism | 57 | 92 | 89 | 3 | 0 | 17 | 258 |
| Extracted ResolvesList | 3 | 0 | 155 | 0 | 0 | 7 | 165 |
| TOTAL | 619 | 880 | 3705 | 26 | 390 | 333 | 5953 |

The shared relation helpers were embedded in original resolution/lowering files;
their extraction must remain charged. RootedIso, the lexer and AST parser are
byte-identical between these revisions. The resolution change also includes the
intentional fix restricting boolean spellings to i1, so it is not solely a
behavior-preserving reduction.

## What these totals establish

The focused snapshots differ by 2,552 SLoC. This does not establish that the final
proof is half the size: pending production readback and new round-trip support
must be charged first. The selected tree retains another 5,507 SLoC of later
legacy implementation/helper files outside its selected dependency closure.
Those files have not been deleted.

Whole project import closures, counting each file once, are 62,018 SLoC for the
original and 39,068 for the selected pipeline. Their difference is 26,602 lines
in baseline-only imported files, offset by 3,662 in selected-only files and a
further 10-line reduction in resolution. The other 92 common files are identical.
This mostly reflects removal of mutation/rewriter imports; it does not imply
removal of generic facilities used elsewhere in VeIR.

Proof status is separate. The original focused inventory includes two admitted
statements: the graph round trip and Boolean isomorphism-checker correctness.
Their short statements count as proof source but are not completed proofs. This
branch's audits check that the new headline theorems use neither admission.
The independent importer and repaired round-trip proofs here are subsequent
work, excluded from both snapshot tables above.
