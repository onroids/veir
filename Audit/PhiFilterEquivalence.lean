import Veir.Parser.LLVMParser
import Veir.Parser.LoweringReverse

/-!
Migration evidence for the phi-filter simplification of VeIR PR #1828.

Original specification: b32e2767aa36ff7452863aa80633ec2aa1b39856.
Replacement: 96220d08f0ceb13b8736c2381f3a70941e0bafc6.
This audit branch is based on 9d5880257f9491a042f210bbbcc2398608f96a1a,
which additionally imports the reverse-lowering proof from the library root.

The definitions in `Legacy` reproduce the original lowering specification.
The equivalence is lifted from phi selection to the complete `ParsesModule`
relation. Executable parser and lowering definitions were not changed.

This file and the legacy definitions belong only on the audit branch.
To check it from that branch:

    lake build Veir.Parser.LLVMParser Veir.Parser.LoweringReverse
    lake env lean Audit/PhiFilterEquivalence.lean

The final axiom checks should contain no `sorryAx`.
-/
open Veir Veir.LLVMParserProp Veir.NameResolutionSketch Veir.LLVMLowering

namespace Legacy
inductive FilterRel {α β : Type} (rel : α → β → Prop) :
    List α → List β → Prop where
  | nil : FilterRel rel [] []
  | keep : rel x y → FilterRel rel xs ys → FilterRel rel (x :: xs) (y :: ys)
  | drop : (¬ ∃ y, rel x y) → FilterRel rel xs ys → FilterRel rel (x :: xs) ys

theorem filterRel_iff {xs ys : List α} {P : α → Prop} [DecidablePred P] :
    FilterRel (fun x y => x = y ∧ P x) xs ys ↔
      ys = xs.filter (fun x => decide (P x)) := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | keep hm _ ih => obtain ⟨rfl, hp⟩ := hm; simp [hp, ih]
    | @drop x xs ys hn _ ih =>
      have hp : ¬P x := fun h => hn ⟨x, rfl, h⟩
      simp [hp, ih]
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      by_cases hp : P x
      · simpa [hp] using FilterRel.keep ⟨rfl, hp⟩ ih
      · simpa [hp] using FilterRel.drop (by simpa using hp) ih

def LowersEdge (ctx : WfIRContext OpCode) (f : ResolvedFunction)
    (blocks : BlockMap) (values : ValueMap) (src dst : BlockId)
    (b : BlockPtr) (args : List ArgTile) : Prop :=
  dst ≠ 0 ∧ blocks dst = some b ∧ ∃ block phis, f.blocks[dst]? = some block ∧
    FilterRel (fun inst phi => inst = phi ∧ inst.phiType ≠ none) block.insts phis ∧
    ResolvesList (fun phi arg => PhiPassesArg ctx values src phi arg ∧
      phi.phiType.map lowerType = some (typeOf ctx.raw arg.1)) phis args

def LowersTerminatorTile (ctx : WfIRContext OpCode) (f : ResolvedFunction)
    (blocks : BlockMap) (values : ValueMap) (src : BlockId) :
    ResolvedTerminator → List OperationPtr → Prop
  | .ret v, tile => ∃ x cs op,
      OperandTile ctx values f.header.retType v x cs ∧
      MatchesTermOp ctx op .return #[x] #[] () ∧ tile = cs ++ [op]
  | .br dst, tile => ∃ b args op,
      LowersEdge ctx f blocks values src dst b args ∧
      MatchesTermOp ctx op .br (argPtrs args) #[b] { loop_annotation := none } ∧
      tile = argOps args ++ [op]
  | .condBr c yes no, tile => ∃ x cs y n ys ns op,
      OperandTile ctx values (.int 1) c x cs ∧
      typeOf ctx.raw x = lowerType (.int 1) ∧
      LowersEdge ctx f blocks values src yes y ys ∧
      LowersEdge ctx f blocks values src no n ns ∧
      MatchesTermOp ctx op .cond_br (#[x] ++ argPtrs ys ++ argPtrs ns) #[y, n]
        { branch_weights := ⟨.signless 32, #[]⟩
          loop_annotation := none
          operandSegmentSizes := ⟨.signless 32, #[1, Int.ofNat ys.length, Int.ofNat ns.length]⟩ } ∧
      tile = cs ++ argOps ys ++ argOps ns ++ [op]

def LowersBlockArgs (ctx : IRContext OpCode) (values : ValueMap)
    (f : ResolvedFunction) (id : BlockId) (insts : List (ResolvedInst × Nat)) (dst : BlockPtr) : Prop :=
  ∃ phis, FilterRel (fun inst phi => inst = phi ∧ inst.1.phiType ≠ none) insts phis ∧
    ResolvesList (fun (inst, i) arg => ∃ ty incoming, inst = .phi ty incoming ∧
      typeOf ctx arg = lowerType ty ∧ values (.inst i) = some arg ∧
      PhiInputsAgree incoming ∧
      ∀ src, incoming.countP (fun pair => pair.1 = src) =
        ((f.blocks[src]?.map (·.terminator.successors)).getD []).count id)
      phis (dst.getArguments! ctx).toList

def LowersBlock (ctx : WfIRContext OpCode) (f : ResolvedFunction)
    (blocks : BlockMap) (values : ValueMap)
    (id : BlockId) (dst : BlockPtr) : Prop :=
  let offset := ((f.blocks.toList.take id).map (·.insts.length)).sum
  ∃ src instTiles termTile,
    f.blocks[id]? = some src ∧
    blocks id = some dst ∧
    src.insts.Pairwise (fun earlier later => later.phiType ≠ none → earlier.phiType ≠ none) ∧
    LowersBlockArgs ctx.raw values f id (src.insts.zipIdx offset) dst ∧
    ResolvesList (LowersResolvedInstTile ctx values) (src.insts.zipIdx offset) instTiles ∧
    LowersTerminatorTile ctx f blocks values id src.terminator termTile ∧
    dst.OpChain ctx.raw (instTiles.flatten ++ termTile).toArray

def LowersEntry (ctx : WfIRContext OpCode) (f : ResolvedFunction)
    (blocks : BlockMap) (values : ValueMap) (dst : BlockPtr) : Prop :=
  ∃ src instTiles termTile,
    f.blocks[0]? = some src ∧ blocks 0 = some dst ∧
    dst.getArgumentTypes! ctx.raw = f.header.params.toArray.map (lowerType ·.ty) ∧
    (∀ i, values (.param i) = (dst.getArguments! ctx.raw)[i]?) ∧
    (∀ inst ∈ src.insts, inst.phiType = none) ∧
    ResolvesList (LowersResolvedInstTile ctx values) src.insts.zipIdx instTiles ∧
    LowersTerminatorTile ctx f blocks values 0 src.terminator termTile ∧
    dst.OpChain ctx.raw (instTiles.flatten ++ termTile).toArray

def LowersFunction (ctx : WfIRContext OpCode) (f : ResolvedFunction) (op : OperationPtr) : Prop :=
  ValidResolvedFunction f ∧
  ∃ (region : RegionPtr) (body : Array BlockPtr) (entry : BlockPtr) (values : ValueMap),
    MatchesOp ctx op Llvm.func #[] #[] #[region]
      (LLVMFuncProperties.mk ⟨f.header.name.toUTF8⟩
        { inputs := f.header.params.toArray.map (fun p => (lowerType p.ty).val)
          outputs := #[(lowerType f.header.retType).val] } defaultFuncExtra) ∧
    region.BlockChain ctx.raw body ∧ body.size = f.blocks.size ∧
    body[0]? = some entry ∧ LowersEntry ctx f (fun i => body[i]?) values entry ∧
    ∀ i dst, i ≠ 0 → body[i]? = some dst → LowersBlock ctx f (fun j => body[j]?) values i dst

def LowersModule (ctx : WfIRContext OpCode) (m : ResolvedModule) (root : OperationPtr) : Prop :=
  ∃ (region : RegionPtr) (block : BlockPtr) (funcs : List OperationPtr),
    MatchesOp ctx root Builtin.module #[] #[] #[region] default defaultModuleAttrs ∧
    region.BlockChain ctx.raw #[block] ∧ block.OpChain ctx.raw funcs.toArray ∧
    block.getArgumentTypes! ctx.raw = #[] ∧ ResolvesList (LowersFunction ctx) m.funcs funcs

@[simp] theorem lowersEdge_iff :
    LowersEdge ctx f blocks values src dst b args ↔
      Veir.LLVMLowering.LowersEdge ctx f blocks values src dst b args := by
  simp only [LowersEdge, Veir.LLVMLowering.LowersEdge, filterRel_iff]
  constructor
  · rintro ⟨hn, hb, block, phis, hs, rfl, hr⟩
    exact ⟨hn, hb, block, hs, hr⟩
  · rintro ⟨hn, hb, block, hs, hr⟩
    exact ⟨hn, hb, block, _, hs, rfl, hr⟩

@[simp] theorem lowersBlockArgs_iff {id : BlockId} :
    LowersBlockArgs ctx values f id insts dst ↔
      Veir.LLVMLowering.LowersBlockArgs ctx values f id insts dst := by
  simp [LowersBlockArgs, Veir.LLVMLowering.LowersBlockArgs, filterRel_iff]

@[simp] theorem lowersTerminatorTile_iff {term : ResolvedTerminator} :
    LowersTerminatorTile ctx f blocks values src term tile ↔
      Veir.LLVMLowering.LowersTerminatorTile ctx f blocks values src term tile := by
  cases term <;> simp only [LowersTerminatorTile, Veir.LLVMLowering.LowersTerminatorTile, lowersEdge_iff]

@[simp] theorem lowersBlock_iff {id : BlockId} :
    LowersBlock ctx f blocks values id dst ↔
      Veir.LLVMLowering.LowersBlock ctx f blocks values id dst := by
  simp only [LowersBlock, Veir.LLVMLowering.LowersBlock, lowersBlockArgs_iff, lowersTerminatorTile_iff]

@[simp] theorem lowersEntry_iff :
    LowersEntry ctx f blocks values dst ↔ Veir.LLVMLowering.LowersEntry ctx f blocks values dst := by
  simp only [LowersEntry, Veir.LLVMLowering.LowersEntry, lowersTerminatorTile_iff]

@[simp] theorem lowersFunction_iff :
    LowersFunction ctx f op ↔ Veir.LLVMLowering.LowersFunction ctx f op := by
  simp only [LowersFunction, Veir.LLVMLowering.LowersFunction, lowersEntry_iff, lowersBlock_iff]

theorem lowersModule_iff :
    LowersModule ctx m root ↔ Veir.LLVMLowering.LowersModule ctx m root := by
  have hf : LowersFunction ctx = Veir.LLVMLowering.LowersFunction ctx := by
    funext f op; exact propext lowersFunction_iff
  simp only [LowersModule, Veir.LLVMLowering.LowersModule, hf]

def ParsesModule (src : String) (ctx : WfIRContext OpCode) (root : OperationPtr) : Prop :=
  ∃ m r, ParsesTo src.toList m ∧ ResolvesModule m r ∧ LowersModule ctx r root

theorem parsesModule_iff : ParsesModule src ctx root ↔ Veir.LLVMParser.ParsesModule src ctx root := by
  simp only [ParsesModule, Veir.LLVMParser.ParsesModule, lowersModule_iff]

end Legacy
#print axioms Legacy.filterRel_iff
#print axioms Legacy.lowersModule_iff
#print axioms Legacy.parsesModule_iff
