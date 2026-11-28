import Veir.Parser.LLVM.Source.Domain

/-! Located validation for the independent source domain. -/

namespace Veir.LLVMFrontend

open LLVMParserProp NameResolutionSketch LLVMSource

private def located (fi : Nat) (f : ResolvedFunction) (clause : Clause)
    (block instruction : Option Nat := none) : Diagnostic :=
  ⟨clause, fi, f.header.name, block, instruction⟩

/-- The source checker supplies clause and local position; this boundary adds
function context without repeating the CFG traversal. -/
def checkCFG (fi : Nat) (f : ResolvedFunction) : Except Diagnostic Unit :=
  (checkBlocks f).mapError fun failure =>
    located fi f failure.clause failure.block failure.instruction

theorem checkCFG_ok : checkCFG fi f = .ok () ↔ checkBlocks f = .ok () :=
  mapError_ok _ _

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

/-- Canonicalize literals, phi incoming order and parameter names before validating.
The returned source carries its normal form and independent structural domain. -/
def validate (m : ResolvedModule) : Except Diagnostic {m // ModuleDomain m} :=
  match h : checkModule m.canonicalize with
  | .error d => .error d
  | .ok () => .ok ⟨m.canonicalize, ⟨m.canonicalize_idem, checkModule_ok.mp h⟩⟩

theorem validate_accepts : (∃ valid, validate m = .ok valid) ↔ ModuleDomain m.canonicalize := by
  have domain : ModuleDomain m.canonicalize ↔ checkModule m.canonicalize = .ok () :=
    ⟨fun h => checkModule_ok.mpr h.functions,
      fun h => ⟨m.canonicalize_idem, checkModule_ok.mp h⟩⟩
  rw [domain]
  unfold validate
  split <;> simp_all

theorem validate_preserves (h : validate m = .ok valid) : valid.val = m.canonicalize := by
  unfold validate at h
  split at h
  · contradiction
  · cases h; rfl

theorem validate_rejects (h : validate m = .error d) : ¬ ModuleDomain m.canonicalize := by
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
