import Veir.Parser.LLVM.Readback.Runtime

namespace Veir.LLVMParser
open LLVMParserProp NameResolutionSketch

/-- Decode the supported graph fragment and print it with regenerated local names. -/
def printLLVM (ctx : WfIRContext OpCode) (root : OperationPtr) : Except String String :=
  (LLVMReadback.reverseModule ctx root).map fun m => (unresolveModule m).print

end Veir.LLVMParser
