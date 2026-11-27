import Veir.Parser.LLVMParser
import Veir.Parser.LoweringReverse

/- External executable-equivalence audit against cbcb464719fb684827258b090a6814506641f7ce.
   Replacement: 6ef51bc7165eb7ef4b892c21bd2e40ff0223f396.
   Retained outside parser/simplify.
   Check proofs: lake env lean Audit/BlockPlanEquivalence.lean
   Run corpus: lake env lean --run Audit/BlockPlanEquivalence.lean Tools/llvm-parser-difftest/examples
-/
open Veir Veir.LLVMParserProp Veir.NameResolutionSketch Veir.LLVMLowering
namespace LegacyBlockPlans

structure BlockLoweringPlan (α : Type) where
  block : BlockPtr
  insts : List ResolvedBinary
  terminator : α

/-- Allocate function-wide results first, then wire each block and lower its terminator. -/
def lowerBlocks (plans : List (BlockLoweringPlan α))
    (lookup : List (List OperationPtr) → LookupValue)
    (terminate : LookupValue → BlockLoweringPlan α → LowerM Unit) : LowerM Unit := do
  let groups ← plans.mapM fun p => p.insts.mapM (lowerInst p.block)
  let values := lookup groups
  for (p, ops) in plans.zip groups do
    (p.insts.zip ops).forM (wireBinary values p.block)
    terminate values p

def lowerFunction (parent : BlockPtr) (f : ResolvedFunction) : LowerM OperationPtr := do
  StateT.lift (checkBlocks f)
  let inputs := f.header.params.toArray.map (lowerType ·.ty)
  let (region, entry) ← createBody inputs
  let tail ← f.blocks.toList.drop 1 |>.mapM fun b =>
    createBlock region (b.insts.filterMap (fun i => i.phiType.map lowerType)).toArray
  let blocks := (entry :: tail).toArray
  let body := f.blocks.toList.zip blocks.toList
  let plans := body.zipIdx.map fun ((b, block), id) =>
    ⟨block, b.insts.filterMap ResolvedInst.binary, (id, b.terminator)⟩
  let lookup groups := lookupValue (functionValues f entry body groups)
  lowerBlocks plans lookup fun values p =>
    lowerTerminator f blocks values p.block p.terminator.1 p.terminator.2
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

/-- Drop the source and offset information unused by the old implementation. -/
def erase (p : Veir.LLVMLowering.BlockLoweringPlan) : BlockLoweringPlan (BlockId × ResolvedTerminator) :=
  ⟨p.block, p.insts, (p.index, p.source.terminator)⟩

theorem erase_indexBlocks (body : List (ResolvedBlock × BlockPtr)) (index offset : Nat) :
    (indexBlocks body index offset).map erase =
      (body.zipIdx index).map fun ((b, block), i) =>
        ⟨block, b.insts.filterMap ResolvedInst.binary, (i, b.terminator)⟩ := by
  induction body generalizing index offset with
  | nil => rfl
  | cons pair body ih => obtain ⟨b, block⟩ := pair; simp [indexBlocks, erase, List.zipIdx_cons, ih]

theorem forIn_unit {xs : List α} (act : α → LowerM Unit) :
    forIn xs () (fun x _ => act x >>= fun _ => pure (.yield ())) = xs.forM act := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, List.forM_eq_forM, List.forM_cons]
    simp only [bind_assoc, pure_bind, ih, List.forM_eq_forM]

theorem lowerBlocks_erase (plans : List Veir.LLVMLowering.BlockLoweringPlan)
    (lookup : List (List OperationPtr) → LookupValue)
    (terminate : LookupValue → BlockLoweringPlan (BlockId × ResolvedTerminator) → LowerM Unit) :
    lowerBlocks (plans.map erase) lookup terminate =
      Veir.LLVMLowering.lowerBlocks plans lookup (fun v p => terminate v (erase p)) := by
  simp only [lowerBlocks, Veir.LLVMLowering.lowerBlocks, List.mapM_map]
  congr 1
  funext groups
  simp only [List.zip_map_left, List.forIn_map]
  have he : (fun (x : Veir.LLVMLowering.BlockLoweringPlan × List OperationPtr) (_ : Unit) => do
      let p := (Prod.map erase id x).1
      let ops := (Prod.map erase id x).2
      (p.insts.zip ops).forM (wireBinary (lookup groups) p.block)
      terminate (lookup groups) p
      pure (ForInStep.yield ())) =
      (fun x _ => wirePlan (lookup groups) (fun v p => terminate v (erase p)) x >>= fun _ => pure (.yield ())) := by
    funext x u; rcases x with ⟨_, _⟩; simp [wirePlan, erase]
  rw [he, forIn_unit]
  simp

theorem lowerFunction_eq (parent : BlockPtr) (f : ResolvedFunction) :
    lowerFunction parent f = Veir.LLVMLowering.lowerFunction parent f := by
  unfold lowerFunction Veir.LLVMLowering.lowerFunction
  simp only [plansOf, ← erase_indexBlocks _ 0 0, lowerBlocks_erase, erase]

theorem lowerModule_eq (m : ResolvedModule) : lowerModule m = Veir.LLVMLowering.lowerModule m := by
  simp only [lowerModule, Veir.LLVMLowering.lowerModule, lowerFunction_eq]
  rfl

theorem parseAndLower_eq (src : String) : parseAndLower src = Veir.LLVMParser.parseAndLower src := by
  simp only [parseAndLower, Veir.LLVMParser.parseAndLower, lowerModule_eq]
  rfl

end LegacyBlockPlans
#print axioms LegacyBlockPlans.lowerFunction_eq
#print axioms LegacyBlockPlans.lowerModule_eq
#print axioms LegacyBlockPlans.parseAndLower_eq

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
      let before := fingerprint (LegacyBlockPlans.parseAndLower src)
      let after := fingerprint (Veir.LLVMParser.parseAndLower src)
      if before != after then
        IO.eprintln s!"MISMATCH: {path}"
        return 1
      if let .ok _ := after then accepted := accepted + 1
      count := count + 1
  IO.println s!"{count} identical results: {accepted} accepted, {count - accepted} rejected."
  return 0
