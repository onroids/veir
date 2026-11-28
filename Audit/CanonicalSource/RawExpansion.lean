import Veir.Parser.LLVM.Expansion

namespace Veir.CanonicalSource
open NameResolutionSketch LLVMSource LLVMFrontend

/-- The unchanged pure module expansion body, without a domain witness. This
same file is compiled against both frozen M and the new maintained N provider. -/
def rawExpansion (m : ResolvedModule) : Op :=
  moduleOp (m.funcs.zipIdx.map fun (f, i) => rebase [⟨0, 0, i⟩] (LLVMFrontend.function f))

theorem expansion_link (m : ValidatedModule) : expand m = rawExpansion m.val := rfl

end Veir.CanonicalSource
