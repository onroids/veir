import Veir.Parser.LLVM.Source.Domain

/-! Located validation for the independent source domain. -/

namespace Veir.LLVMFrontend

open LLVMParserProp NameResolutionSketch LLVMSource

inductive Clause where
  | missingEntry | entryPhi | entrySuccessor | successorBounds
  | phiOrder | phiPredecessors | phiAgreement
  | references | phiTypes | conditionTypes
  deriving Repr, DecidableEq

/-- One mapping from named failures to existing, useful lowering messages. -/
def Clause.message : Clause → String
  | .missingEntry => "function has no entry block"
  | .entryPhi => "phi in entry block"
  | .entrySuccessor => "branch to the entry block"
  | .successorBounds => "invalid branch destination"
  | .phiOrder => "phi follows a non-phi instruction"
  | .phiPredecessors => "phi incoming blocks do not match the predecessor edges"
  | .phiAgreement => "phi has different values for edges from the same predecessor"
  | .references => "undefined value"
  | .phiTypes => "phi incoming value has the wrong type"
  | .conditionTypes => "branch condition must be i1"

/-- All positions are zero-based. Instruction position `insts.length` denotes the
terminator. Function index disambiguates repeated or empty function names. -/
structure Diagnostic where
  clause : Clause
  functionIndex : Nat
  functionName : String
  block : Option Nat := none
  instruction : Option Nat := none
  deriving Repr, DecidableEq

def Diagnostic.render (d : Diagnostic) : String :=
  let location := s!"function {d.functionIndex} ({d.functionName})" ++
    (d.block.map (s!", block {·}")).getD "" ++
    (d.instruction.map (s!", instruction {·}")).getD ""
  s!"{location}: {d.clause.message}"

private def located (fi : Nat) (f : ResolvedFunction) (clause : Clause)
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

theorem checkPhis_ok : checkPhis site preds insts next = .ok () ↔ checkPhi preds insts = .ok () := by
  induction insts generalizing next with
  | nil => simp [checkPhis, checkPhi]
  | cons inst rest ih =>
    cases inst with
    | bin => simp only [checkPhis, checkPhi]; split <;> simp
    | phi =>
      simp only [checkPhis, checkPhi]
      split
      · split <;> simp [ih]
      · simp

/-- Reuse the original predecessor accumulator, changing only error context. -/
def predecessors (fi : Nat) (f : ResolvedFunction) : Except Diagnostic (Array (List BlockId)) :=
  f.blocks.toList.zipIdx.foldlM (fun preds (block, src) =>
    block.terminator.successors.foldlM (fun p dst =>
      (addPredecessor src dst p).mapError fun _ =>
        located fi f (if dst == 0 then .entrySuccessor else .successorBounds)
          (some src) (some block.insts.length)) preds) (f.blocks.map fun _ => [])

private theorem mapError_ok (x : Except ε α) (f : ε → δ) :
    x.mapError f = .ok y ↔ x = .ok y := by cases x <;> simp [Except.mapError]

private theorem foldlM_ok {f : β → α → Except ε β} {g : β → α → Except δ β}
    (h : ∀ b x c, f b x = .ok c ↔ g b x = .ok c) (xs : List α) :
    xs.foldlM f initial = .ok final ↔ xs.foldlM g initial = .ok final := by
  induction xs generalizing initial with
  | nil => simp [List.foldlM, pure, Except.pure]
  | cons x xs ih => simp only [List.foldlM_cons, Except.bind_eq_ok, h, ih]

theorem predecessors_ok : predecessors fi f = .ok preds ↔
    collectBlockPredecessors f.blocks.toList.zipIdx (f.blocks.map fun _ => []) = .ok preds := by
  apply foldlM_ok
  intro p pair q
  apply foldlM_ok
  intro p dst q
  exact mapError_ok _ _

def checkCFG (fi : Nat) (f : ResolvedFunction) : Except Diagnostic Unit := do
  let some entry := f.blocks[0]? | throw (located fi f .missingEntry)
  if entry.insts.any (·.phiType.isSome) then
    throw (located fi f .entryPhi (some 0) (some (entry.insts.findIdx (·.phiType.isSome))))
  let preds ← predecessors fi f
  f.blocks.toList.zipIdx.forM fun (block, id) =>
    checkPhis (fun clause inst => located fi f clause (some id) (some inst)) preds[id]! block.insts 0

theorem checkCFG_ok : checkCFG fi f = .ok () ↔ checkBlocks f = .ok () := by
  unfold checkCFG checkBlocks
  cases he : f.blocks[0]? with
  | none => simp [throw, throwThe, MonadExceptOf.throw]
  | some entry =>
    by_cases hp : entry.insts.any (·.phiType.isSome)
    · simp [hp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    · simp only [hp, Bool.false_eq_true, ite_false, Except.bind_eq_ok]
      simp only [predecessors_ok, forM_except_ok, checkPhis_ok]

private def require (P : Prop) [Decidable P] (d : Diagnostic) : Except Diagnostic Unit :=
  if P then .ok () else .error d

private theorem require_ok [Decidable P] : require P d = .ok () ↔ P := by simp [require]

private theorem sequence_ok (x y : Except ε Unit) :
    (x >>= fun _ => y) = .ok () ↔ x = .ok () ∧ y = .ok () := by
  cases x with
  | error => simp [bind, Except.bind]
  | ok u => cases u; simp [bind, Except.bind]

private theorem forall_zipIdx {P : α → Prop} {xs : List α} :
    (∀ pair ∈ xs.zipIdx, P pair.1) ↔ ∀ x ∈ xs, P x := by
  constructor
  · intro h x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    exact h (x, i) (List.mk_mem_zipIdx_iff_getElem?.mpr hi)
  · intro h pair hp
    exact h pair.1 (List.fst_mem_of_mem_zipIdx hp)

/-- The reference pass checks bounds, not binary or return type equality. -/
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

theorem checkReferences_ok : checkReferences fi f = .ok () ↔ ValidResolvedFunction f := by
  simp only [checkReferences, forM_except_ok, sequence_ok, require_ok]
  simp only [forall_zipIdx]
  exact forall_zipIdx (P := fun b : ResolvedBlock =>
    (∀ i ∈ b.insts, ValidResolvedInst f.header.params.length
      (f.blocks.toList.flatMap (·.insts)).length f.blocks.size i) ∧
    ValidResolvedTerminator f.header.params.length
      (f.blocks.toList.flatMap (·.insts)).length f.blocks.size b.terminator)

theorem checkPhiTypes_ok : checkPhiTypes fi f = .ok () ↔ PhiTypes f := by
  simp only [checkPhiTypes, forM_except_ok, require_ok]
  simp only [forall_zipIdx]
  exact forall_zipIdx (P := fun b : ResolvedBlock => ∀ i ∈ b.insts, PhiInstructionTyped f i)

theorem checkConditionTypes_ok : checkConditionTypes fi f = .ok () ↔ ConditionTypes f := by
  simp only [checkConditionTypes, forM_except_ok, require_ok]
  exact forall_zipIdx (P := fun b : ResolvedBlock => ConditionTyped f b.terminator)

/-- Priority: CFG, reference bounds, phi types, condition types; source order within each pass. -/
def checkFunction (fi : Nat) (f : ResolvedFunction) : Except Diagnostic Unit := do
  checkCFG fi f
  checkReferences fi f
  checkPhiTypes fi f
  checkConditionTypes fi f

theorem checkFunction_ok : checkFunction fi f = .ok () ↔ FunctionDomain f := by
  rw [LLVMSource.functionDomain_iff]
  simp only [checkFunction, sequence_ok, checkCFG_ok, checkReferences_ok,
    checkPhiTypes_ok, checkConditionTypes_ok, FiniteChecks]
  exact and_left_comm

def checkModule (m : ResolvedModule) : Except Diagnostic Unit :=
  m.funcs.zipIdx.forM fun (f, i) => checkFunction i f

theorem checkModule_ok : checkModule m = .ok () ↔ ∀ f ∈ m.funcs, FunctionDomain f := by
  simp only [checkModule, forM_except_ok, checkFunction_ok]
  rw [forall_zipIdx]

/-- Canonicalize literals before validating, including repeated phi inputs.
The returned source carries its normal form and independent structural domain. -/
def validate (m : ResolvedModule) : Except Diagnostic {m // ModuleDomain m} :=
  match h : checkModule m.normalizeLiterals with
  | .error d => .error d
  | .ok () => .ok ⟨m.normalizeLiterals, ⟨m.normalizeLiterals_idem, checkModule_ok.mp h⟩⟩

theorem validate_accepts : (∃ valid, validate m = .ok valid) ↔ ModuleDomain m.normalizeLiterals := by
  have domain : ModuleDomain m.normalizeLiterals ↔ checkModule m.normalizeLiterals = .ok () :=
    ⟨fun h => checkModule_ok.mpr h.functions,
      fun h => ⟨m.normalizeLiterals_idem, checkModule_ok.mp h⟩⟩
  rw [domain]
  unfold validate
  split <;> simp_all

theorem validate_preserves (h : validate m = .ok valid) : valid.val = m.normalizeLiterals := by
  unfold validate at h
  split at h
  · contradiction
  · cases h; rfl

theorem validate_rejects (h : validate m = .error d) : ¬ ModuleDomain m.normalizeLiterals := by
  intro hm
  obtain ⟨valid, hv⟩ := validate_accepts.mpr hm
  rw [h] at hv
  contradiction

#print axioms checkCFG_ok
#print axioms checkFunction_ok
#print axioms validate_accepts
#print axioms validate_preserves
#print axioms validate_rejects

end Veir.LLVMFrontend
