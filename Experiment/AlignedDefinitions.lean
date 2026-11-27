import Veir.Parser.LLVMParser
import Veir.Parser.LoweringReverse

/-!
# Source-aligned SSA allocation experiment

Against `parser/simplify@56c984b254471d43ae2cea8f1768337ac16d209c`.

Keep one allocated SSA value per source instruction. Binary instructions produce
operation results; phis use their existing block arguments. The function value
table is the flattened definition list. This removes the reconstruction of
source positions from a list that omitted phis.

The prototype has direct allocation, wiring, and phi-correspondence proofs. The
migration lemmas establish exact equality of the complete frontend, including
errors and graph contents. They belong on this experimental branch, not in the
maintained implementation. Migrating the remaining soundness and completeness
proofs is still required before adopting the representation in `parser/simplify`.

After building `Veir.Parser.LLVMParser` and `Veir.Parser.LoweringReverse`, run:
`lake env lean --run Experiment/AlignedDefinitions.lean Tools/llvm-parser-difftest/examples`

This checks the formal proofs and compares compiled results on the example
corpus. It is an equivalence regression check, not an LLVM-conformance claim.
-/
namespace Veir.LLVMLowering.Aligned
open LLVMParserProp NameResolutionSketch

/-- Phi results are existing block arguments; binary results are freshly allocated. -/
def allocateDefinitions (block : BlockPtr) : List ResolvedInst → Nat → LowerM (List ValuePtr)
  | [], _ => pure []
  | .phi .. :: rest, arg => do
    return .blockArgument ⟨block, arg⟩ :: (← allocateDefinitions block rest (arg + 1))
  | .bin inst :: rest, arg => do
    let op ← lowerInst block inst
    return allocatedResult op :: (← allocateDefinitions block rest arg)

/-- The source and allocated definition lists have the same shape. -/
def wireDefinition (lookup : LookupValue) (block : BlockPtr) : ResolvedInst × ValuePtr → LowerM Unit
  | (.phi .., _) => pure ()
  | (.bin inst, .opResult result) => wireBinary lookup block (inst, result.op)
  | (.bin _, .blockArgument _) => throw "invalid allocated instruction"

def wirePlan (lookup : LookupValue) (terminate : LookupValue → BlockLoweringPlan → LowerM Unit)
    (entry : BlockLoweringPlan × List ValuePtr) : LowerM Unit := do
  let (p, defs) := entry
  (p.source.insts.zip defs).forM (wireDefinition lookup p.block)
  terminate lookup p

def lowerBlocks (plans : List BlockLoweringPlan)
    (lookup : List (List ValuePtr) → LookupValue)
    (terminate : LookupValue → BlockLoweringPlan → LowerM Unit) : LowerM Unit := do
  let groups ← plans.mapM fun p => allocateDefinitions p.block p.source.insts 0
  (plans.zip groups).forM (wirePlan (lookup groups) terminate)

def functionValues (f : ResolvedFunction) (entry : BlockPtr) (groups : List (List ValuePtr)) : ValueMap :=
  let defs := groups.flatten.toArray
  fun
    | .param i => if i < f.header.params.length then some (.blockArgument ⟨entry, i⟩) else none
    | .inst i => defs[i]?

def lowerFunction (parent : BlockPtr) (f : ResolvedFunction) : LowerM OperationPtr := do
  StateT.lift (checkBlocks f)
  let inputs := f.header.params.toArray.map (lowerType ·.ty)
  let (region, entry) ← createBody inputs
  let tail ← f.blocks.toList.drop 1 |>.mapM fun b =>
    createBlock region (b.insts.filterMap (fun i => i.phiType.map lowerType)).toArray
  let blocks := (entry :: tail).toArray
  lowerBlocks (plansOf f blocks) (fun groups => lookupValue (functionValues f entry groups)) fun values p =>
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

/-- Operations allocated for definitions; phi block arguments require no operation. -/
def definitionOps (defs : List ValuePtr) : List OperationPtr :=
  defs.filterMap fun v => match v with | .opResult r => some r.op | .blockArgument _ => none

/-- Every source instruction has one definition, with phis in block-argument order. -/
inductive DefinitionsAllocated (ctx : WfIRContext OpCode) (block : BlockPtr) :
    Nat → List ResolvedInst → List ValuePtr → Prop where
  | nil : DefinitionsAllocated ctx block arg [] []
  | phi : DefinitionsAllocated ctx block (arg + 1) rest defs →
      DefinitionsAllocated ctx block arg (.phi ty incoming :: rest) (.blockArgument ⟨block, arg⟩ :: defs)
  | bin : BinaryAllocated ctx inst op → DefinitionsAllocated ctx block arg rest defs →
      DefinitionsAllocated ctx block arg (.bin inst :: rest) (allocatedResult op :: defs)

theorem DefinitionsAllocated.length (h : DefinitionsAllocated ctx block arg insts defs) :
    defs.length = insts.length := by induction h <;> simp_all

theorem DefinitionsAllocated.frame (h : DefinitionsAllocated ctx block arg insts defs)
    (hf : LoweringFrame ctx ctx' ws ins ex) (hn : ∀ o ∈ definitionOps defs, o ∉ ws) :
    DefinitionsAllocated ctx' block arg insts defs := by
  induction h with
  | nil => exact .nil
  | phi _ ih => exact .phi (ih (by simpa [definitionOps] using hn))
  | @bin inst op arg rest defs ha ht ih =>
    exact .bin (ha.frame hf (hn op (by simp [definitionOps, allocatedResult, OperationPtr.getResult])))
      (ih fun o ho => hn o (by simp [definitionOps, allocatedResult, OperationPtr.getResult] at ho ⊢; exact .inr ho))

/-- Allocation preserves existing observations and gives distinct, fresh binary results. -/
theorem allocateDefinitions_spec {insts : List ResolvedInst}
    (h : (allocateDefinitions block insts arg).run ctx = .ok (defs, ctx')) :
    LoweringFrame ctx ctx' [] [] [] ∧ DefinitionsAllocated ctx' block arg insts defs ∧
      (definitionOps defs).Nodup ∧ ∀ op ∈ definitionOps defs, ¬op.InBounds ctx.raw := by
  induction insts generalizing arg ctx defs with
  | nil => cases h; exact ⟨LoweringFrame.refl, .nil, List.nodup_nil, by simp [definitionOps]⟩
  | cons inst rest ih =>
    cases inst with
    | phi =>
      simp only [allocateDefinitions, lowerM_bind_ok, lowerM_pure_ok, Prod.mk.injEq] at h
      obtain ⟨tail, c, ht, rfl, rfl⟩ := h
      obtain ⟨hf, ha, hn, hnew⟩ := ih ht
      exact ⟨hf, .phi ha, hn, hnew⟩
    | bin inst =>
      simp only [allocateDefinitions, lowerM_bind_ok, lowerM_pure_ok, Prod.mk.injEq] at h
      obtain ⟨op, c, ho, tail, d, ht, rfl, rfl⟩ := h
      obtain ⟨hf, ha, hnew⟩ := lowerInst_spec ho
      obtain ⟨hg, ht, hn, hfresh⟩ := ih ht
      refine ⟨hf.trans hg, .bin (ha.frame hg (by simp)) ht, ?_, ?_⟩
      · simpa [definitionOps, allocatedResult, OperationPtr.getResult] using
          List.nodup_cons.mpr ⟨fun hm => hfresh op hm ha.inBounds, hn⟩
      · simp only [definitionOps, List.filterMap_cons, allocatedResult, OperationPtr.getResult, List.forall_mem_cons]
        exact ⟨hnew, fun o ho hi => hfresh o ho (hf.bounds (.operation o) hi)⟩

theorem DefinitionsAllocated.detached (h : DefinitionsAllocated ctx block arg insts defs)
    (ho : op ∈ definitionOps defs) : op.getParent! ctx.raw = none := by
  induction h with
  | nil => simp [definitionOps] at ho
  | phi _ ih => exact ih ho
  | @bin inst fresh _ _ tail ha _ ih =>
    have hm : op = fresh ∨ op ∈ definitionOps tail := by
      simpa [definitionOps, allocatedResult, OperationPtr.getResult] using ho
    rcases hm with rfl | hm
    · cases inst; exact ha.2
    · exact ih hm

/-- Wiring produces a tile for every instruction directly, including empty phi tiles. -/
theorem wireDefinitions_spec {insts : List ResolvedInst}
    (h : ((insts.zip defs).forM (wireDefinition (lookupValue values) block)).run ctx = .ok ((), ctx'))
    (ha : DefinitionsAllocated ctx block arg insts defs)
    (hkeys : ∀ j v, defs[j]? = some v → values (.inst (offset + j)) = some v)
    (hn : (definitionOps defs).Nodup) (hc : block.OpChain ctx.raw os)
    (hv : ∀ id v, values id = some v → v.InBounds ctx.raw) :
    LoweringFrame ctx ctx' (definitionOps defs) [block] [] ∧ ∃ tiles,
      ResolvesList (LowersResolvedInstTile ctx' values) (insts.zipIdx offset) tiles ∧
      block.OpChain ctx'.raw (os ++ tiles.flatten.toArray) := by
  induction insts generalizing ctx arg defs offset os with
  | nil =>
    cases ha; cases h
    exact ⟨LoweringFrame.refl.mono (by simp) (by simp) (by simp), [], .nil, by simpa using hc⟩
  | cons inst rest ih =>
    cases inst with
    | phi ty incoming =>
      cases ha with
      | phi htail =>
        change ((rest.zip _).forM (wireDefinition (lookupValue values) block)).run ctx = _ at h
        obtain ⟨hf, tiles, ht, hc⟩ := ih (offset := offset + 1) h htail
          (fun j v he => by simpa [Nat.add_assoc, Nat.add_comm j 1] using hkeys (j + 1) v he) hn hc hv
        exact ⟨hf, [] :: tiles, .cons rfl ht, by simpa using hc⟩
    | bin inst =>
      cases ha with
      | @bin _ op _ _ tail hop htail =>
        change (wireBinary (lookupValue values) block (inst, op) >>= fun _ =>
          (rest.zip tail).forM (wireDefinition (lookupValue values) block)).run ctx = _ at h
        obtain ⟨_, c, hw, hr⟩ := lowerM_bind_ok.mp h
        have ⟨hne, hnd⟩ := List.nodup_cons.mp
          (show (op :: definitionOps tail).Nodup from hn)
        obtain ⟨hf, tile, ht, hc'⟩ := wireBinary_spec hw hop hc (by simpa [allocatedResult] using hkeys 0 _ rfl) hv
        have htail' := htail.frame hf fun o ho he => hne (List.mem_singleton.mp he ▸ ho)
        obtain ⟨hg, tiles, htiles, hchain⟩  := ih (offset := offset + 1) hr htail'
          (fun j v he => by simpa [Nat.add_assoc, Nat.add_comm j 1] using hkeys (j + 1) v he) hnd hc'
          (fun id v he => hf.bounds (.value v) (hv id v he))
        have ht' := ht.frame_avoiding hg fun o ho hm =>
          not_mem_ops_of_detached hc' (htail'.detached hm) (by simp [ho])
        refine ⟨(hf.trans hg).mono (fun _ ho => .inl ho)
          (by simp) (by simp), tile :: tiles, .cons ht' htiles, ?_⟩
        simpa [Array.append_assoc] using hchain

theorem DefinitionsAllocated.phiArgs {insts : List ResolvedInst} {block : BlockPtr} {values : ValueMap}
    (ha : DefinitionsAllocated ctx block arg insts defs)
    (hvalues : ∀ (j : Nat) v, defs[j]? = some v →
      values (.inst (offset + j)) = some v)
    (htypes : ∀ (j : Nat) ty, (insts.filterMap ResolvedInst.phiType)[j]? = some ty →
      typeOf raw (block.getArgument (arg + j)) = lowerType ty)
    (hphi : ∀ ty incoming, .phi ty incoming ∈ insts →
      PhiInputsAgree incoming ∧ HasPredEdges f dst (incoming.map Prod.fst)) :
    ResolvesList (fun (inst, i) v => ∃ ty incoming, inst = .phi ty incoming ∧
      typeOf raw v = lowerType ty ∧ values (.inst i) = some v ∧ PhiInputsAgree incoming ∧
      ∀ src, incoming.countP (fun pair => pair.1 = src) =
        ((f.blocks[src]?.map (·.terminator.successors)).getD []).count dst)
      ((insts.zipIdx offset).filter fun i => i.1.phiType ≠ none)
      ((List.range' arg (insts.filterMap ResolvedInst.phiType).length).map
        (fun j => ValuePtr.blockArgument (block.getArgument j))) := by
  induction ha generalizing offset with
  | nil => exact .nil
  | @bin inst op arg rest defs hop htail ih =>
    simpa [List.zipIdx_cons, List.filter_cons, List.filterMap_cons, ResolvedInst.phiType] using
      ih (offset := offset + 1)
        (fun j v h => by simpa [Nat.add_assoc, Nat.add_comm j 1] using hvalues (j + 1) v h)
        htypes (fun ty incoming h => hphi ty incoming (List.mem_cons_of_mem _ h))
  | @phi arg rest defs ty incoming htail ih =>
    have hr := ih (offset := offset + 1)
      (fun j v h => by simpa [Nat.add_assoc, Nat.add_comm j 1] using hvalues (j + 1) v h)
      (fun j t h => by simpa [Nat.add_assoc, Nat.add_comm j 1] using htypes (j + 1) t h)
      (fun t ins h => hphi t ins (List.mem_cons_of_mem _ h))
    have ⟨hp, hc⟩ := hphi ty incoming List.mem_cons_self
    have he src : incoming.countP (fun pair => pair.1 = src) =
        ((f.blocks[src]?.map (·.terminator.successors)).getD []).count dst := by
      cases hh : f.blocks[src]? <;>
        simpa [hh, List.count_eq_countP, Bool.beq_eq_decide_eq, Function.comp_def] using hc src
    simp only [List.zipIdx_cons, List.filter_cons, ResolvedInst.phiType, List.filterMap_cons]
    exact .cons ⟨ty, incoming, rfl, htypes 0 ty rfl, hvalues 0 _ rfl, hp, he⟩ hr

/- Migration lemmas below remain outside the maintained branch. -/
def definitionGroups (plans : List BlockLoweringPlan) (groups : List (List OperationPtr)) : List (List ValuePtr) :=
  (plans.zip groups).map fun (p, ops) => blockDefinitions p.block 0 p.source.insts ops

theorem allocateDefinitions_eq (block : BlockPtr) (insts : List ResolvedInst) (arg : Nat) :
    allocateDefinitions block insts arg = (do
      let ops ← (insts.filterMap ResolvedInst.binary).mapM (lowerInst block)
      pure (blockDefinitions block arg insts ops)) := by
  induction insts generalizing arg with
  | nil => rfl
  | cons inst rest ih =>
    cases inst <;> simp [allocateDefinitions, ih, ResolvedInst.binary, List.mapM_cons, List.filterMap_cons, blockDefinitions, allocatedResult]

theorem wireDefinitions_eq {insts : List ResolvedInst} {ops : List OperationPtr}
    (hlen : ops.length = (insts.filterMap ResolvedInst.binary).length) :
    (insts.zip (blockDefinitions block arg insts ops)).forM (wireDefinition lookup block) =
      ((insts.filterMap ResolvedInst.binary).zip ops).forM (wireBinary lookup block) := by
  induction insts generalizing arg ops with
  | nil => rfl
  | cons inst rest ih =>
    cases inst with
    | phi => simpa [blockDefinitions, wireDefinition, ResolvedInst.binary, List.filterMap_cons, List.forM_cons] using ih (arg := arg + 1) hlen
    | bin inst =>
      cases ops with
      | nil => simp [ResolvedInst.binary] at hlen
      | cons op ops =>
        have ht : ops.length = (rest.filterMap ResolvedInst.binary).length := by simpa [ResolvedInst.binary] using hlen
        simpa [blockDefinitions, wireDefinition, ResolvedInst.binary, List.filterMap_cons,
          List.forM_cons, OperationPtr.getResult] using
          congrArg (fun tail : LowerM Unit => do wireBinary lookup block (inst, op); tail) (ih (arg := arg) ht)


theorem allocateGroups_eq (plans : List BlockLoweringPlan) :
    (plans.mapM fun p => allocateDefinitions p.block p.source.insts 0) = (do
      let groups ← plans.mapM fun p => p.insts.mapM (lowerInst p.block)
      pure (definitionGroups plans groups)) := by
  induction plans with
  | nil => rfl
  | cons p plans ih =>
    simp only [List.mapM_cons]
    rw [ih, allocateDefinitions_eq]
    simp [definitionGroups]

theorem wireGroups_eq {plans : List BlockLoweringPlan} {groups : List (List OperationPtr)}
    (h : ResolvesList (fun p ops => ops.length = p.insts.length) plans groups) :
    (plans.zip (definitionGroups plans groups)).forM (wirePlan lookup terminate) =
      (plans.zip groups).forM (Veir.LLVMLowering.wirePlan lookup terminate) := by
  induction h with
  | nil => rfl
  | @cons p ops plans groups hs ht ih =>
    have hp : wirePlan lookup terminate (p, blockDefinitions p.block 0 p.source.insts ops) =
        Veir.LLVMLowering.wirePlan lookup terminate (p, ops) := by
      dsimp only [wirePlan, Veir.LLVMLowering.wirePlan]
      rw [wireDefinitions_eq hs]
    simpa [definitionGroups, List.forM_cons, hp, List.forM_eq_forM] using
      congrArg (fun tail : LowerM Unit => do Veir.LLVMLowering.wirePlan lookup terminate (p, ops); tail) ih

theorem lowerBlocks_eq (plans : List BlockLoweringPlan)
    (newLookup : List (List ValuePtr) → LookupValue) (oldLookup : List (List OperationPtr) → LookupValue)
    (terminate : LookupValue → BlockLoweringPlan → LowerM Unit)
    (hl : ∀ groups, newLookup (definitionGroups plans groups) = oldLookup groups) :
    lowerBlocks plans newLookup terminate = Veir.LLVMLowering.lowerBlocks plans oldLookup terminate := by
  simp only [lowerBlocks, allocateGroups_eq, bind_assoc, pure_bind, hl, Veir.LLVMLowering.lowerBlocks]
  funext ctx
  cases h : (plans.mapM fun (p : BlockLoweringPlan) => p.insts.mapM (lowerInst p.block)).run ctx with
  | error e => simp only [StateT.run] at h; simp [bind, StateT.bind, Except.bind, h]
  | ok pair =>
    rcases pair with ⟨groups, c⟩
    have hr := (Complete.allocGroups_spec h).2.1
    have hw := wireGroups_eq (lookup := oldLookup groups) (terminate := terminate)
      (hr.imp fun _ _ _ ha => ha.length_eq.symm)
    simp only [StateT.run] at h
    simpa only [bind, StateT.bind, StateT.run, Except.bind, h] using congrFun hw c

theorem definitionGroups_indexBlocks (body : List (ResolvedBlock × BlockPtr)) (groups : List (List OperationPtr)) :
    definitionGroups (indexBlocks body start offset) groups =
      (body.zip groups).map (fun ((b, block), ops) => blockDefinitions block 0 b.insts ops) := by
  induction body generalizing groups start offset with
  | nil => rfl
  | cons p body ih =>
    rcases p with ⟨b, block⟩
    cases groups with
    | nil => rfl
    | cons head tail =>
      simp only [definitionGroups, indexBlocks, List.zip_cons_cons, List.map_cons]
      congr 1
      exact ih tail

theorem functionValues_eq (f : ResolvedFunction) (entry : BlockPtr) (body : List (ResolvedBlock × BlockPtr))
    (groups : List (List OperationPtr)) :
    functionValues f entry (definitionGroups (indexBlocks body 0 0) groups) =
      Veir.LLVMLowering.functionValues f entry body groups := by
  funext id
  cases id <;> simp [functionValues, Veir.LLVMLowering.functionValues, definitionGroups_indexBlocks, List.flatMap_def]

theorem lowerFunction_eq (parent : BlockPtr) (f : ResolvedFunction) :
    lowerFunction parent f = Veir.LLVMLowering.lowerFunction parent f := by
  simp only [lowerFunction, Veir.LLVMLowering.lowerFunction]
  congr 1
  funext _
  congr 1
  funext body
  congr 1
  funext tail
  rw [lowerBlocks_eq (oldLookup := fun groups => lookupValue
    (Veir.LLVMLowering.functionValues f body.2 (f.blocks.toList.zip (body.2 :: tail).toArray.toList) groups))]
  intro groups
  rw [plansOf, functionValues_eq]

theorem lowerModule_eq (m : ResolvedModule) : lowerModule m = Veir.LLVMLowering.lowerModule m := by
  simp only [lowerModule, Veir.LLVMLowering.lowerModule, lowerFunction_eq]
  rfl

theorem parseAndLower_eq (src : String) : parseAndLower src = Veir.LLVMParser.parseAndLower src := by
  simp only [parseAndLower, Veir.LLVMParser.parseAndLower, lowerModule_eq]
  rfl

#print axioms allocateDefinitions_spec
#print axioms wireDefinitions_spec
#print axioms DefinitionsAllocated.phiArgs
#print axioms lowerFunction_eq
#print axioms parseAndLower_eq
end Veir.LLVMLowering.Aligned

open Veir Veir.LLVMLowering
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
      let before := fingerprint (Veir.LLVMLowering.Aligned.parseAndLower src)
      let after := fingerprint (Veir.LLVMParser.parseAndLower src)
      if before != after then
        IO.eprintln s!"MISMATCH: {path}"
        return 1
      if let .ok _ := after then accepted := accepted + 1
      count := count + 1
  IO.println s!"{count} identical results: {accepted} accepted, {count - accepted} rejected."
  return 0
