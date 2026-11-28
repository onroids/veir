import Veir.Parser.LLVM.Validator

namespace Veir.SharedValidationAudit.Frozen
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend

abbrev Error := String

/-! Raw phi agreement and predecessor checks. Duplicate edges retain multiplicity. -/

def checkPhi (preds : List BlockId) : List ResolvedInst → Except Error Unit
  | [] => .ok ()
  | .bin .. :: rest =>
    if rest.any (·.phiType.isSome) then .error "phi follows a non-phi instruction" else .ok ()
  | .phi _ incoming :: rest =>
    if (incoming.map Prod.fst).mergeSort = preds.mergeSort then
      if PhiInputsAgree incoming then checkPhi preds rest
      else .error "phi has different values for edges from the same predecessor"
    else .error "phi incoming blocks do not match the predecessor edges"

def addPredecessor (src dst : BlockId) (preds : Array (List BlockId)) :
    Except Error (Array (List BlockId)) := do
  if dst == 0 then throw "branch to the entry block"
  let some prev := preds[dst]? | throw "invalid branch destination"
  return preds.set! dst (src :: prev)

def collectBlockPredecessors (blocks : List (ResolvedBlock × BlockId)) (initial : Array (List BlockId)) :
    Except Error (Array (List BlockId)) :=
  blocks.foldlM (fun preds (block, src) => block.terminator.successors.foldlM (fun p dst =>
    addPredecessor src dst p) preds) initial

def checkBlocks (f : ResolvedFunction) : Except Error Unit := do
  let some entry := f.blocks[0]? | throw "function has no entry block"
  if entry.insts.any (·.phiType.isSome) then throw "phi in entry block"
  let preds ← collectBlockPredecessors f.blocks.toList.zipIdx (f.blocks.map fun _ => [])
  f.blocks.toList.zipIdx.forM fun (block, id) => checkPhi preds[id]! block.insts

/-! Complete source-level characterization of the control-flow checks. -/

def located (fi : Nat) (f : ResolvedFunction) (clause : Clause)
    (block instruction : Option Nat := none) : Diagnostic :=
  ⟨clause, fi, f.header.name, block, instruction⟩

/-- Direct phi-value tests in checkPhi order, with the failing phi's position.
The module validation boundary supplies canonical literals. -/

def checkPhis (site : Clause → Nat → Diagnostic) (preds : List BlockId) :
    List ResolvedInst → Nat → Except Diagnostic Unit
  | [], _ => .ok ()
  | .bin _ :: rest, next =>
    if rest.any (·.phiType.isSome) then
      .error (site .phiOrder (next + 1 + rest.findIdx (·.phiType.isSome)))
    else .ok ()
  | .phi _ incoming :: rest, next =>
    if (incoming.map Prod.fst).mergeSort = preds.mergeSort then
      if PhiInputsAgree incoming then checkPhis site preds rest (next + 1)
      else .error (site .phiAgreement next)
    else .error (site .phiPredecessors next)

def predecessors (fi : Nat) (f : ResolvedFunction) : Except Diagnostic (Array (List BlockId)) :=
  f.blocks.toList.zipIdx.foldlM (fun preds (block, src) =>
    block.terminator.successors.foldlM (fun p dst =>
      (addPredecessor src dst p).mapError fun _ =>
        located fi f (if dst == 0 then .entrySuccessor else .successorBounds)
          (some src) (some block.insts.length)) preds) (f.blocks.map fun _ => [])

def checkCFG (fi : Nat) (f : ResolvedFunction) : Except Diagnostic Unit := do
  let some entry := f.blocks[0]? | throw (located fi f .missingEntry)
  if entry.insts.any (·.phiType.isSome) then
    throw (located fi f .entryPhi (some 0) (some (entry.insts.findIdx (·.phiType.isSome))))
  let preds ← predecessors fi f
  f.blocks.toList.zipIdx.forM fun (block, id) =>
    checkPhis (fun clause inst => located fi f clause (some id) (some inst)) preds[id]! block.insts 0

def require (P : Prop) [Decidable P] (d : Diagnostic) : Except Diagnostic Unit :=
  if P then .ok () else .error d

def checkReferences (fi : Nat) (f : ResolvedFunction) : Except Diagnostic Unit :=
  let numParams := f.header.params.length
  let numInsts := (f.blocks.toList.flatMap (·.insts)).length
  f.blocks.toList.zipIdx.forM fun (block, b) => do
    block.insts.zipIdx.forM fun (inst, i) =>
      require (ValidResolvedInst numParams numInsts f.blocks.size inst)
        (located fi f .references (some b) (some i))
    require (ValidResolvedTerminator numParams numInsts f.blocks.size block.terminator)
      (located fi f .references (some b) (some block.insts.length))

def checkPhiTypes (fi : Nat) (f : ResolvedFunction) : Except Diagnostic Unit :=
  f.blocks.toList.zipIdx.forM fun (block, b) =>
    block.insts.zipIdx.forM fun (inst, i) =>
      require (PhiInstructionTyped f inst) (located fi f .phiTypes (some b) (some i))

def checkConditionTypes (fi : Nat) (f : ResolvedFunction) : Except Diagnostic Unit :=
  f.blocks.toList.zipIdx.forM fun (block, b) =>
    require (ConditionTyped f block.terminator)
      (located fi f .conditionTypes (some b) (some block.insts.length))

def checkFunction (fi : Nat) (f : ResolvedFunction) : Except Diagnostic Unit := do
  checkCFG fi f
  checkReferences fi f
  checkPhiTypes fi f
  checkConditionTypes fi f

def checkModule (m : ResolvedModule) : Except Diagnostic Unit :=
  m.funcs.zipIdx.forM fun (f, i) => checkFunction i f

end Veir.SharedValidationAudit.Frozen
