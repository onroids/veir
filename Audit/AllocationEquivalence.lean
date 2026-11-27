import Veir.Parser.LLVMParser
import Veir.Parser.LoweringReverse

/-! Exact equivalence to the executable at parser/simplify@56c984b254471d43ae2cea8f1768337ac16d209c.
The maintained implementation is pinned at 65b1ab0c4999af8431afcf625605da864bc09e37.
Old executable definitions and migration-only proofs are retained solely on this audit branch.

The Legacy executable definitions are copied verbatim from the old revision; their
unchanged dependencies are imported from the maintained implementation. The proofs
establish equality of lowerFunction, lowerModule, and parseAndLower for every input,
including errors and full graph contents. No acceptance-only or graph-isomorphism
approximation is used.

Build Veir.Parser.LLVMParser and Veir.Parser.LoweringReverse, then run:
`lake env lean --run Audit/AllocationEquivalence.lean Tools/llvm-parser-difftest/examples`

The executable comparison supplements the proof. It is an equivalence regression
check, not a claim that this fragment accepts exactly LLVM's language. -/
namespace Veir.LLVMLowering
open LLVMParserProp NameResolutionSketch
namespace Legacy

def wirePlan (lookup : LookupValue) (terminate : LookupValue → BlockLoweringPlan → LowerM Unit)
    (entry : BlockLoweringPlan × List OperationPtr) : LowerM Unit := do
  let (p, ops) := entry
  (p.insts.zip ops).forM (wireBinary lookup p.block)
  terminate lookup p

def lowerBlocks (plans : List BlockLoweringPlan)
    (lookup : List (List OperationPtr) → LookupValue)
    (terminate : LookupValue → BlockLoweringPlan → LowerM Unit) : LowerM Unit := do
  let groups ← plans.mapM fun p => p.insts.mapM (lowerInst p.block)
  (plans.zip groups).forM (wirePlan (lookup groups) terminate)

def blockDefinitions (block : BlockPtr) (arg : Nat) :
    List ResolvedInst → List OperationPtr → List ValuePtr
  | [], _ => []
  | .phi .. :: rest, ops =>
    .blockArgument { block, index := arg } :: blockDefinitions block (arg + 1) rest ops
  | .bin _ :: rest, op :: ops =>
    .opResult (op.getResult 0) :: blockDefinitions block arg rest ops
  | .bin .. :: _, [] => []

def functionValues (f : ResolvedFunction) (entry : BlockPtr)
    (blocks : List (ResolvedBlock × BlockPtr)) (groups : List (List OperationPtr)) : ValueMap :=
  let defs := ((blocks.zip groups).flatMap fun ((b, block), ops) =>
    blockDefinitions block 0 b.insts ops).toArray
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

theorem allocateBinaryList_spec {insts : List ResolvedBinary}
    (h : (insts.mapM (lowerInst block)).run ctx = .ok (ops, ctx')) :
    LoweringFrame ctx ctx' [] [] [] ∧ ResolvesList (BinaryAllocated ctx') insts ops ∧ ops.Nodup ∧
      ∀ op ∈ ops, ¬op.InBounds ctx.raw := by
  induction insts generalizing ctx ops with
  | nil => cases h; exact ⟨LoweringFrame.refl, .nil, List.nodup_nil, by simp⟩
  | cons inst insts ih =>
    simp only [List.mapM_cons, lowerM_bind_ok, lowerM_pure_ok, Prod.mk.injEq] at h
    obtain ⟨o, c, ho, tail, d, hd, rfl, rfl⟩ := h
    obtain ⟨hf, ha, hn⟩ := lowerInst_spec ho
    obtain ⟨hg, hs, hnodup, hnew⟩ := ih hd
    exact ⟨hf.trans hg, .cons (ha.frame hg (by simp)) hs,
      List.nodup_cons.mpr ⟨fun hm => hnew o hm ha.inBounds, hnodup⟩,
      List.forall_mem_cons.mpr ⟨hn, fun p hp hi => hnew p hp (hf.bounds (.operation p) hi)⟩⟩

theorem allocGroups_spec {plans : List BlockLoweringPlan} {groups : List (List OperationPtr)}
    (h : (plans.mapM fun (p : BlockLoweringPlan) => p.insts.mapM (lowerInst p.block)).run ctx = .ok (groups, ctx')) :
    LoweringFrame ctx ctx' [] [] [] ∧
      ResolvesList (fun p ops => ResolvesList (BinaryAllocated ctx') p.insts ops) plans groups ∧
      groups.flatten.Nodup ∧ ∀ op ∈ groups.flatten, ¬op.InBounds ctx.raw := by
  induction plans generalizing ctx groups with
  | nil => cases h; exact ⟨LoweringFrame.refl, .nil, List.nodup_nil, by simp⟩
  | cons p plans ih =>
    simp only [List.mapM_cons, lowerM_bind_ok, lowerM_pure_ok, Prod.mk.injEq] at h
    obtain ⟨ops, c, ho, tail, d, hd, rfl, rfl⟩ := h
    obtain ⟨hf, ha, hn, hnew⟩ := allocateBinaryList_spec ho
    obtain ⟨hg, hs, hnodup, hnew'⟩ := ih hd
    have hin o (hm : o ∈ ops) : o.InBounds c.raw := (ResolvesList.mem_right ha hm).choose_spec.2.inBounds
    refine ⟨hf.trans hg, .cons (ResolvesList.imp_right ha fun _ _ _ h => h.frame hg (by simp)) hs,
      List.nodup_append.mpr ⟨hn, hnodup, fun a ha b hb he => hnew' b hb (he ▸ hin a ha)⟩, ?_⟩
    simp only [List.flatten_cons, List.mem_append]
    exact fun o ho => ho.elim (hnew o) fun hm hi => hnew' o hm (hf.bounds (.operation o) hi)

end Legacy
namespace AllocationAudit
open Legacy (blockDefinitions)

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
      (plans.zip groups).forM (Legacy.wirePlan lookup terminate) := by
  induction h with
  | nil => rfl
  | @cons p ops plans groups hs ht ih =>
    have hp : wirePlan lookup terminate (p, blockDefinitions p.block 0 p.source.insts ops) =
        Legacy.wirePlan lookup terminate (p, ops) := by
      dsimp only [wirePlan, Legacy.wirePlan]
      rw [wireDefinitions_eq hs]
    simpa [definitionGroups, List.forM_cons, hp, List.forM_eq_forM] using
      congrArg (fun tail : LowerM Unit => do Legacy.wirePlan lookup terminate (p, ops); tail) ih

theorem lowerBlocks_eq (plans : List BlockLoweringPlan)
    (newLookup : List (List ValuePtr) → LookupValue) (oldLookup : List (List OperationPtr) → LookupValue)
    (terminate : LookupValue → BlockLoweringPlan → LowerM Unit)
    (hl : ∀ groups, newLookup (definitionGroups plans groups) = oldLookup groups) :
    lowerBlocks plans newLookup terminate = Legacy.lowerBlocks plans oldLookup terminate := by
  simp only [lowerBlocks, allocateGroups_eq, bind_assoc, pure_bind, hl, Legacy.lowerBlocks]
  funext ctx
  cases h : (plans.mapM fun (p : BlockLoweringPlan) => p.insts.mapM (lowerInst p.block)).run ctx with
  | error e => simp only [StateT.run] at h; simp [bind, StateT.bind, Except.bind, h]
  | ok pair =>
    rcases pair with ⟨groups, c⟩
    have hr := (Legacy.allocGroups_spec h).2.1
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
      Legacy.functionValues f entry body groups := by
  funext id
  cases id <;> simp [functionValues, Legacy.functionValues, definitionGroups_indexBlocks, List.flatMap_def]

theorem lowerFunction_eq (parent : BlockPtr) (f : ResolvedFunction) :
    lowerFunction parent f = Legacy.lowerFunction parent f := by
  simp only [lowerFunction, Legacy.lowerFunction]
  congr 1
  funext _
  congr 1
  funext body
  congr 1
  funext tail
  rw [lowerBlocks_eq (oldLookup := fun groups => lookupValue
    (Legacy.functionValues f body.2 (f.blocks.toList.zip (body.2 :: tail).toArray.toList) groups))]
  intro groups
  rw [plansOf, functionValues_eq]

theorem lowerModule_eq (m : ResolvedModule) : lowerModule m = Legacy.lowerModule m := by
  simp only [lowerModule, Legacy.lowerModule, lowerFunction_eq]
  rfl

theorem parseAndLower_eq (src : String) : Veir.LLVMParser.parseAndLower src = Legacy.parseAndLower src := by
  simp only [Veir.LLVMParser.parseAndLower, Legacy.parseAndLower, lowerModule_eq]
  rfl



#print axioms lowerFunction_eq
#print axioms parseAndLower_eq
end AllocationAudit
end Veir.LLVMLowering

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
      let before := fingerprint (Veir.LLVMLowering.Legacy.parseAndLower src)
      let after := fingerprint (Veir.LLVMParser.parseAndLower src)
      if before != after then
        IO.eprintln s!"MISMATCH: {path}"
        return 1
      if let .ok _ := after then accepted := accepted + 1
      count := count + 1
  IO.println s!"{count} identical results: {accepted} accepted, {count - accepted} rejected."
  return 0
