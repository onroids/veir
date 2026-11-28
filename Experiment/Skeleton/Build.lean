import Experiment.Skeleton.Builder.Build
import Experiment.Skeleton.Transport

/-!
Build a well-formed VeIR graph from a finite ordered skeleton.

`RecursiveMaterializer.buildTotal source valid` is computable and starts from an
empty context. Its only premise is that every SSA and CFG reference names a
definition inside the source tree. Forward references, cycles, repeated uses,
and references between nested subtrees are allowed. Dialect validity and
dominance are separate concerns.

The implementation first allocates the containment tree, then wires its
references. The first phase proves the ordered shape and fresh placement; the
second preserves that shape while installing operands and successors.
`buildTotal_spec` proves the independent `Represents` relation from `Schema`.
For VeIR's standard `OpCode`, the theorem below combines it with representation
uniqueness and transport: representations are exactly the graphs isomorphic to
the constructed graph. The builder itself works for any `HasOpInfo` instance.

This is an experimental construction, not yet a replacement for LLVM lowering.
Equivalence to the existing LLVM graph specification remains a separate task.
-/

namespace Veir.SkeletonPrototype

theorem represents_iff_built {source : Operation OpCode}
    (valid : ReferencesInBounds source) {ctx : WfIRContext OpCode} {root : OperationPtr} :
    Represents ctx root source ↔
      RootedIso ctx root (RecursiveMaterializer.buildTotal source valid).1
        (RecursiveMaterializer.buildTotal source valid).2 :=
  Transport.represents_iff_iso (RecursiveMaterializer.buildTotal_spec source valid)

#print axioms RecursiveMaterializer.build_spec
#print axioms RecursiveMaterializer.buildTotal_spec
#print axioms RecursiveMaterializer.buildTotal_run
#print axioms represents_iff_built

end Veir.SkeletonPrototype
