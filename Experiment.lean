import Experiment.Skeleton.Build
import Experiment.LLVM.Closure
import Experiment.LLVM.ExpansionTests

/-! Verified experimental components, checked with `lake build Experiment`.
The generic builder and LLVM expansion each have correctness proofs; equivalence
between their composition and the existing LLVM lowering is still pending. -/
