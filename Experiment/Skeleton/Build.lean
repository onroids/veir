import Experiment.Skeleton.Builder.Build
import Experiment.Skeleton.Transport

/-!
Build a well-formed VeIR graph directly from a finite ordered skeleton.

`Builder.build source valid` is computable. Its only premise is that every SSA
and CFG reference names a definition inside the source tree. Forward references,
cycles, repeated uses, and references between nested subtrees are allowed.
Dialect validity and dominance are separate concerns.

The constructor enumerates structural paths, assigns dense IDs, indexes use
occurrences, and fills the final arena records. The proof reads those records:
source membership characterizes every allocated object, ordered lists establish
containment and use chains, and reference bounds establish field validity.
`Builder.build_spec` proves the independent `Represents` relation from `Schema`.
The constructor and certificate need only `IsOpCode`. For standard `OpCode`, the
theorem below combines the certificate with representation uniqueness and transport.

Equivalence with the existing LLVM graph specification has been checked in
external migration evidence. Moving the default importer to this pipeline and
proving the graph print/parse round trip remain separate tasks.
-/

namespace Veir.SkeletonPrototype

theorem represents_iff_built {source : Operation OpCode}
    (valid : ReferencesInBounds source) {ctx : WfIRContext OpCode} {root : OperationPtr} :
    Represents ctx root source ↔
      RootedIso ctx root (Builder.build source valid).1 (Builder.build source valid).2 :=
  Transport.represents_iff_iso (Builder.build_spec source valid)

#print axioms Builder.wellFormed
#print axioms Builder.build_spec
#print axioms represents_iff_built

end Veir.SkeletonPrototype
