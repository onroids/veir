import Audit.CanonicalSource.Core

namespace Veir.CanonicalSource
open LLVMParserProp NameResolutionSketch

/-- All six prototype maps are definitionally the maintained canonicalizer. -/
theorem production_value (ty : LLType) (v : ResolvedValue) : value ty v = v.normalize ty := rfl
theorem production_instruction (i : ResolvedInst) : instruction i = i.normalizeLiterals := rfl
theorem production_terminator (ret : LLType) (t : ResolvedTerminator) :
    terminator ret t = t.normalizeLiterals ret := rfl
theorem production_block (ret : LLType) (b : ResolvedBlock) : block ret b = b.normalizeLiterals ret := rfl
theorem production_function (f : ResolvedFunction) : function f = f.normalizeLiterals := rfl
theorem production_module (m : ResolvedModule) : module m = m.normalizeLiterals := rfl

end Veir.CanonicalSource
