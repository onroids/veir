import Veir.Rewriter.Creation
import Veir.Dialects.Test.OpInfo

open Veir

namespace CreationTest

/-- Exercise allocation with a standalone dialect and two regions. The duplicate
case violates the distinctness required by the generic construction theorem. -/
def createTwoRegions (duplicate : Bool) :
    Option (WfIRContext Test × OperationPtr × Array RegionPtr) := do
  let initial : WfIRContext Test := ⟨IRContext.empty Test, IRContext.empty_wellFormed⟩
  let (ctx, first) ← WfRewriter.createRegion initial
  let (ctx, second) ← WfRewriter.createRegion ctx
  let regions := if duplicate then #[first, first] else #[first, second]
  if hr : ∀ r ∈ regions, r.InBounds ctx.raw then
    let (out, op) ← WfRewriter.createOp ctx Test.test #[] #[] #[] regions () none
      (by simp) (by simp) hr (by simp)
    return (out, op, regions)
  else none

#eval show IO Unit from do
  let some (ctx, op, regions) := createTwoRegions false
    | throw (IO.userError "two distinct detached regions failed to attach")
  unless op.getRegions! ctx.raw == regions do
    throw (IO.userError "region order changed during construction")
  unless regions.all (fun r => r.getParent! ctx.raw == some op) do
    throw (IO.userError "constructed region has the wrong owner")
  unless (createTwoRegions true).isNone do
    throw (IO.userError "the same region was attached twice")

end CreationTest
