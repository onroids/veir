import Experiment.Skeleton.Build
import Experiment.LLVM.Lowering
import Experiment.LLVM.Tests.Diagnostics
import Experiment.LLVM.Tests.Structure

/-! Verified experimental source validation, total LLVM expansion and generic
graph construction, checked with `lake build Experiment`. Successful lowering
represents the expansion of the exact input source. Equivalence with the existing
LLVM graph specification remains a separate obligation. -/
