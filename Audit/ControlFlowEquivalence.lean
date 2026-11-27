import Veir.Parser.LLVMParser
import Veir.Parser.LoweringReverse

/- External executable-equivalence audit against 1c0c426efe4f9f30ff0fccd8df0938ccb5c1090c.
   Replacement: 2493985d013455a29b309d0d3794db25c55865a0.
   The old checker and its conversion proofs live outside parser/simplify. -/
open Veir Veir.LLVMParserProp Veir.NameResolutionSketch Veir.LLVMLowering
namespace LegacyControlFlow

def checkBlocks (f : ResolvedFunction) : Except LoweringError Unit := do
  let some entry := f.blocks[0]? | throw "function has no entry block"
  if entry.insts.any (·.phiType.isSome) then throw "phi in entry block"
  let mut preds := f.blocks.map fun _ => ([] : List BlockId)
  for (block, src) in f.blocks.toList.zipIdx do
    for dst in block.terminator.successors do
      if dst == 0 then throw "branch to the entry block"
      let some prev := preds[dst]? | throw "invalid branch destination"
      preds := preds.set! dst (src :: prev)
  for (block, id) in f.blocks.toList.zipIdx do
    checkPhi preds[id]! block.insts

theorem forIn_foldlM_yield (xs : List α) (a : β) (f : β → α → Except LoweringError β) :
    forIn xs a (fun x b => ForInStep.yield <$> f b x) = xs.foldlM f a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => cases h : f a x <;> simp [h] <;> exact ih _

theorem liftPredecessor_yield (p : Array (List BlockId)) (src dst : BlockId) :
    (do
      if dst == 0 then throw "branch to the entry block"
      let some prev := p[dst]? | do
        throw "invalid branch destination"
        return ForInStep.yield p
      return ForInStep.yield (p.set! dst (src :: prev))) =
      ForInStep.yield <$> addPredecessor src dst p := by
  by_cases hd : dst = 0 <;> cases hp : p[dst]? <;>
    simp [addPredecessor, hd, hp, Except.bind, Except.pure, pure, throw, throwThe, MonadExceptOf.throw, bind] <;> rfl

theorem collectBlockPredecessors_eq (xs : List (ResolvedBlock × BlockId)) (p : Array (List BlockId)) :
    (do
      let mut preds := p
      for (block, src) in xs do
        for dst in block.terminator.successors do
          if dst == 0 then throw "branch to the entry block"
          let some prev := preds[dst]? | throw "invalid branch destination"
          preds := preds.set! dst (src :: prev)
      pure preds) = collectBlockPredecessors xs p := by
  unfold collectBlockPredecessors
  rw [← forIn_foldlM_yield]
  simp only [bind_pure]
  congr 1
  funext x q; rcases x with ⟨block, src⟩
  rw [← forIn_foldlM_yield, map_eq_pure_bind]
  apply congrArg (fun m : Except LoweringError (Array (List BlockId)) => m >>= fun r => pure (ForInStep.yield r))
  exact congrArg (forIn block.terminator.successors q) (funext fun dst => funext fun p => liftPredecessor_yield p src dst)

theorem checkPhi_forM_eq (xs : List (ResolvedBlock × BlockId)) (p : Array (List BlockId)) :
    (do
      for (block, id) in xs do
        checkPhi p[id]! block.insts : Except LoweringError Unit) =
      xs.forM (fun (block, id) => checkPhi p[id]! block.insts) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨block, id⟩
    cases h : checkPhi p[id]! block.insts <;> simp [List.forM, Except.bind, Except.pure, pure, bind, h]
    exact ih

theorem checkBlocks_eq (f : ResolvedFunction) :
    checkBlocks f = (do
      let some entry := f.blocks[0]? | throw "function has no entry block"
      if entry.insts.any (·.phiType.isSome) then throw "phi in entry block"
      let preds ← collectBlockPredecessors f.blocks.toList.zipIdx (f.blocks.map fun _ => [])
      f.blocks.toList.zipIdx.forM fun (block, id) => checkPhi preds[id]! block.insts) := by
  unfold checkBlocks
  cases h : f.blocks[0]? with
  | none => rfl
  | some entry =>
    by_cases he : (entry.insts.any (·.phiType.isSome)) = true
    · simp [he]; rfl
    simp only [he, ← collectBlockPredecessors_eq, bind_assoc, pure_bind]
    exact bind_congr (fun preds => checkPhi_forM_eq _ preds)


theorem checker_eq (f : ResolvedFunction) : checkBlocks f = Veir.LLVMLowering.checkBlocks f := by
  exact checkBlocks_eq f

def lowerFunction (parent : BlockPtr) (f : ResolvedFunction) : LowerM OperationPtr := do
  StateT.lift (checkBlocks f)
  let inputs := f.header.params.toArray.map (lowerType ·.ty)
  let (region, entry) ← createBody inputs
  let tail ← f.blocks.toList.drop 1 |>.mapM fun b =>
    createBlock region (b.insts.filterMap (fun i => i.phiType.map lowerType)).toArray
  let blocks := (entry :: tail).toArray
  let body := f.blocks.toList.zip blocks.toList
  let plans := plansOf f blocks
  let lookup groups := lookupValue (functionValues f entry body groups)
  lowerBlocks plans lookup fun values p =>
    lowerTerminator f blocks values p.block p.index p.source.terminator
  emit .func #[] #[] #[region]
    { sym_name := ⟨f.header.name.toUTF8⟩
      function_type := { inputs := inputs.map Subtype.val, outputs := #[(lowerType f.header.retType).val] }
      extra := defaultFuncExtra } parent

def lowerModule (m : ResolvedModule) : Except LoweringError (WfIRContext OpCode × OperationPtr) := do
  let some (ctx, root) := createModule | throw "could not create module"
  let some block := (root.getRegion! ctx.raw 0).getFirstBlock! ctx.raw | throw "module has no body block"
  let (_, ctx') ← (m.funcs.forM fun f => do let _ ← lowerFunction block f).run ctx
  return (ctx', root)

def parseAndLower (src : String) : Except LoweringError (WfIRContext OpCode × OperationPtr) := do
  let m ← (parse src).mapError (fun err => s!"parse: {reprStr err}")
  let some resolved := resolveModule m | .error "resolveModule failed"
  lowerModule resolved

theorem lowerFunction_eq (parent : BlockPtr) (f : ResolvedFunction) :
    lowerFunction parent f = Veir.LLVMLowering.lowerFunction parent f := by
  simp only [lowerFunction, Veir.LLVMLowering.lowerFunction, checker_eq]

theorem lowerModule_eq (m : ResolvedModule) : lowerModule m = Veir.LLVMLowering.lowerModule m := by
  simp only [lowerModule, Veir.LLVMLowering.lowerModule, lowerFunction_eq]
  rfl

theorem parseAndLower_eq (src : String) : parseAndLower src = Veir.LLVMParser.parseAndLower src := by
  simp only [parseAndLower, Veir.LLVMParser.parseAndLower, lowerModule_eq]
  rfl

end LegacyControlFlow
#print axioms LegacyControlFlow.checker_eq
#print axioms LegacyControlFlow.parseAndLower_eq

/-- Exercise compiled execution as well as kernel-checked equality. -/
def fingerprint : Except LoweringError (WfIRContext OpCode × OperationPtr) → Except String String
  | .error e => .error e
  | .ok (ctx, root) => .ok (reprStr (ctx.raw, root))

def main (dirs : List String) : IO UInt32 := do
  let mut count := 0
  let mut accepted := 0
  for dir in dirs do
    let files := ((← System.FilePath.readDir dir).map (·.path)).filter (·.extension == some "ll")
    for path in files.qsort (·.toString < ·.toString) do
      let src ← IO.FS.readFile path
      let before := fingerprint (LegacyControlFlow.parseAndLower src)
      let after := fingerprint (Veir.LLVMParser.parseAndLower src)
      if before != after then
        IO.eprintln s!"MISMATCH: {path}"
        return 1
      if let .ok _ := after then accepted := accepted + 1
      count := count + 1
  IO.println s!"{count} identical results: {accepted} accepted, {count - accepted} rejected."
  return 0
