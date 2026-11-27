import Veir.Parser.LLVMParser
import Veir.Parser.LoweringReverse

/- External executable-equivalence audit against
   2493985d013455a29b309d0d3794db25c55865a0.
   Replacement: d4270da4fa060c7276e724672f2a510a527bcedf. -/
open Veir Veir.LLVMParserProp Veir.NameResolutionSketch Veir.LLVMLowering
namespace LegacyTypedOperands

attribute [local simp] StateT.run StateT.bind StateT.get StateT.set StateT.pure StateT.lift
  bind pure get getThe MonadState.get MonadStateOf.get set MonadStateOf.set
  Except.pure Except.bind throw throwThe MonadExceptOf.throw

def lowerEdge (f : ResolvedFunction) (blocks : Array BlockPtr) (lookup : LookupValue)
    (block : BlockPtr) (src dst : BlockId) : LowerM (BlockPtr × Array ValuePtr) := do
  let some target := f.blocks[dst]? | throw "invalid branch destination"
  let some ptr := blocks[dst]? | throw "missing branch destination block"
  let some inputs := selectPhiInputs src target.insts | throw "missing phi incoming value"
  let args ← inputs.mapM fun (ty, input) => do
    let arg ← lowerOperand lookup block ty input
    let ctx ← get
    unless arg.getType! ctx.raw == lowerType ty do throw "phi incoming value has the wrong type"
    return arg
  return (ptr, args.toArray)

def lowerTerminator (f : ResolvedFunction) (blocks : Array BlockPtr) (lookup : LookupValue)
    (block : BlockPtr) (src : BlockId) : ResolvedTerminator → LowerM Unit
  | .ret value => do
    let _ ← lowerReturn lookup block f.header.retType value
  | .br dst => do
    let (b, args) ← lowerEdge f blocks lookup block src dst
    emitBranch .br args #[b] { loop_annotation := none } block
  | .condBr c yes no => do
    let x ← lowerOperand lookup block (.int 1) c
    let ctx ← get
    unless x.getType! ctx.raw == lowerType (.int 1) do throw "branch condition must be i1"
    let (y, ys) ← lowerEdge f blocks lookup block src yes
    let (n, ns) ← lowerEdge f blocks lookup block src no
    emitBranch .cond_br (#[x] ++ ys ++ ns) #[y, n]
      { branch_weights := ⟨.signless 32, #[]⟩
        loop_annotation := none
        operandSegmentSizes := ⟨.signless 32, #[1, Int.ofNat ys.size, Int.ofNat ns.size]⟩ } block

theorem lowerEdge_eq (f : ResolvedFunction) (blocks : Array BlockPtr) (lookup : LookupValue)
    (block : BlockPtr) (src dst : BlockId) :
    lowerEdge f blocks lookup block src dst = Veir.LLVMLowering.lowerEdge f blocks lookup block src dst := rfl

theorem lowerTerminator_condBr_eq {f : ResolvedFunction} {blocks : Array BlockPtr} {yes no : BlockId}
    {cond : ResolvedValue} :
    lowerTerminator f blocks lookup block src (.condBr cond yes no) = (do
      let x ← lowerTypedOperand lookup block "branch condition must be i1" (.int 1) cond
      let (y, ys) ← lowerEdge f blocks lookup block src yes
      let (n, ns) ← lowerEdge f blocks lookup block src no
      emitBranch .cond_br (#[x] ++ ys ++ ns) #[y, n]
        { branch_weights := ⟨.signless 32, #[]⟩
          loop_annotation := none
          operandSegmentSizes := ⟨.signless 32, #[1, Int.ofNat ys.size, Int.ofNat ns.size]⟩ } block) := by
  funext c
  cases he : lowerOperand lookup block (.int 1) cond c with
  | error => simp [lowerTerminator, lowerTypedOperand, he]
  | ok p =>
    rcases p with ⟨v, d⟩
    by_cases ht : v.getType! d.raw = lowerType (.int 1) <;>
      simp [lowerTerminator, lowerTypedOperand, he, ht]

theorem lowerTerminator_eq (f : ResolvedFunction) (blocks : Array BlockPtr) (lookup : LookupValue)
    (block : BlockPtr) (src : BlockId) (term : ResolvedTerminator) :
    lowerTerminator f blocks lookup block src term = Veir.LLVMLowering.lowerTerminator f blocks lookup block src term := by
  cases term with
  | ret => rfl
  | br => simp only [lowerTerminator, Veir.LLVMLowering.lowerTerminator, lowerEdge_eq]
  | condBr =>
    rw [lowerTerminator_condBr_eq]
    simp only [Veir.LLVMLowering.lowerTerminator, lowerEdge_eq]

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
  simp only [lowerFunction, Veir.LLVMLowering.lowerFunction, lowerTerminator_eq]

theorem lowerModule_eq (m : ResolvedModule) : lowerModule m = Veir.LLVMLowering.lowerModule m := by
  simp only [lowerModule, Veir.LLVMLowering.lowerModule, lowerFunction_eq]
  rfl

theorem parseAndLower_eq (src : String) : parseAndLower src = Veir.LLVMParser.parseAndLower src := by
  simp only [parseAndLower, Veir.LLVMParser.parseAndLower, lowerModule_eq]
  rfl

end LegacyTypedOperands
#print axioms LegacyTypedOperands.lowerTerminator_eq
#print axioms LegacyTypedOperands.parseAndLower_eq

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
      let before := fingerprint (LegacyTypedOperands.parseAndLower src)
      let after := fingerprint (Veir.LLVMParser.parseAndLower src)
      if before != after then
        IO.eprintln s!"MISMATCH: {path}"
        return 1
      if let .ok _ := after then accepted := accepted + 1
      count := count + 1
  IO.println s!"{count} identical results: {accepted} accepted, {count - accepted} rejected."
  return 0
