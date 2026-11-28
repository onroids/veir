import Veir.Parser.LLVM.Validator
import UnitTest.LLVM.Fixtures

namespace Veir.LLVMSource.CanonicalOrder.Examples
open LLVMParserProp NameResolutionSketch LLVMFrontend Fixtures

def reorderedLoop : ResolvedFunction :=
  ⟨loopSource.header, #[⟨[], .br 1⟩,
    ⟨[.phi (.int 32) [(1, .ref (.inst 1)), (0, .intConst 0)],
      .bin (.bin .xor (.int 32) (.ref (.inst 0)) (.intConst 1))], .br 1⟩]⟩

theorem canonical_loop : reorderedLoop.canonicalize = loopSource := by cbv

/-- Resolution still keeps the incoming order written by the source. -/
theorem resolver_preserves_order :
    resolveFunction (unresolveFunction reorderedLoop) = some reorderedLoop := by decide

theorem repeated_edges_preserved :
    PhiInputs.sort [(2, .intConst 7), (0, .intConst 0), (2, .intConst 7), (1, .intConst 3)] =
      [(0, .intConst 0), (1, .intConst 3), (2, .intConst 7), (2, .intConst 7)] := by cbv

/-- Sorting is stable even for invalid, disagreeing duplicates. -/
theorem disagreeing_order_stable :
    PhiInputs.sort [(1, .intConst 9), (0, .intConst 0), (1, .intConst 7)] =
      [(0, .intConst 0), (1, .intConst 9), (1, .intConst 7)] := by cbv

def run : IO Unit := do
  let text := "define i32 @named(i32 %original) { entry: ret i32 %original }"
  let .ok ast := parse text | throw (IO.userError "named source did not parse")
  let some resolved := resolveModule ast | throw (IO.userError "named source did not resolve")
  let [f] := resolved.funcs | throw (IO.userError "expected one resolved function")
  unless f.header.params.map (·.name) == ["original"] do
    throw (IO.userError "resolution changed the declared parameter name")
  let .ok valid := validate resolved | throw (IO.userError "named source was rejected")
  let [canonical] := valid.val.funcs | throw (IO.userError "expected one validated function")
  unless canonical.header.params.map (·.name) == ["arg0"] do
    throw (IO.userError "validation did not generate the decoder parameter name")
  let some entry := canonical.blocks[0]? | throw (IO.userError "expected an entry block")
  unless entry.terminator == .ret (.ref (.param 0)) do
    throw (IO.userError "parameter renaming changed its resolved reference")
  IO.println "CANONICAL_ORDER_PASS names at validation boundary"
  let .ok loop := validate ⟨[reorderedLoop]⟩ | throw (IO.userError "reordered loop was rejected")
  unless loop.val == (⟨[loopSource]⟩ : ResolvedModule) do
    throw (IO.userError "validation did not canonicalize the phi order")
  IO.println "CANONICAL_ORDER_PASS loop order at validation boundary"

#eval run
#print axioms canonical_loop
#print axioms resolver_preserves_order
#print axioms repeated_edges_preserved
#print axioms disagreeing_order_stable
end Veir.LLVMSource.CanonicalOrder.Examples
