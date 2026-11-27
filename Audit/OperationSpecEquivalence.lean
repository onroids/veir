import Veir.Parser.LLVMParser
import Veir.Parser.LoweringReverse

/- External equivalence audit; baseline 7d9c4304b6dbc64d0f8278e21815c448101fd247.
   Replacement: cbcb464719fb684827258b090a6814506641f7ce.
   The legacy specification is retained here only, outside parser/simplify.
   Check after building the parser: lake env lean Audit/OperationSpecEquivalence.lean -/
open Veir Veir.LLVMParserProp Veir.NameResolutionSketch Veir.LLVMLowering
namespace LegacyOperation


def MatchesOp (ctx : WfIRContext OpCode) (op : OperationPtr)
    {Dialect : Type} [HasOpInfo Dialect] [HasDialect OpCode Dialect]
    (opcode : Dialect) (types : Array TypeAttr) (operands : Array ValuePtr)
    (regions : Array RegionPtr) (properties : propertiesOf opcode) (attrs : DictionaryAttr := .empty) : Prop :=
  op.InBounds ctx.raw ∧ op.getProperties! ctx.raw opcode = properties ∧
  (op.getOpType! ctx.raw, op.getResultTypes! ctx.raw, op.getOperands! ctx.raw,
    op.getRegions! ctx.raw, op.getNumSuccessors! ctx.raw, op.getAttributes! ctx.raw) =
  (ofDialect OpCode opcode, types, operands, regions, 0, attrs)

def OperandTile (ctx : WfIRContext OpCode) (values : ValueMap) : LLType → ResolvedValue → ValuePtr → List OperationPtr → Prop
  | _, .ref id, v, cs => values id = some v ∧ cs = []
  | .int w, .intConst n, v, cs => ∃ c, cs = [c] ∧ v = .opResult (c.getResult 0) ∧
      MatchesOp ctx c Llvm.mlir__constant #[lowerType (.int w)] #[] #[]
        (LLVMConstantProperties.mk (.integer (IntegerAttr.ofInt n (.signless w))))

def LowersInstTile (ctx : WfIRContext OpCode) (values : ValueMap) (id : ValueId) : ResolvedBinary → List OperationPtr → Prop
  | .bin opc ty l r, tile => ∃ vl vr cl cr op, tile = cl ++ cr ++ [op] ∧
      OperandTile ctx values ty l vl cl ∧ OperandTile ctx values ty r vr cr ∧
      values id = some (.opResult (op.getResult 0)) ∧
      MatchesOp ctx op (binOpcode opc) #[lowerType ty] #[vl, vr] #[] default

def MatchesTermOp (ctx : WfIRContext OpCode) (op : OperationPtr) (code : Llvm)
    (args : Array ValuePtr) (successors : Array BlockPtr) (props : propertiesOf code) : Prop :=
  op.InBounds ctx.raw ∧ op.getProperties! ctx.raw code = props ∧
  (op.getOpType! ctx.raw, op.getResultTypes! ctx.raw, op.getOperands! ctx.raw,
    op.getRegions! ctx.raw, op.getSuccessors! ctx.raw, op.getAttributes! ctx.raw) =
    (ofDialect OpCode code, #[], args, #[], successors, .empty)

def LowersResolvedInstTile (ctx : WfIRContext OpCode) (values : ValueMap) :
    ResolvedInst × Nat → List OperationPtr → Prop
  | (.bin inst, i), tile => LowersInstTile ctx values (.inst i) inst tile
  | (.phi .., _), tile => tile = []

def PhiPassesArg (ctx : WfIRContext OpCode) (values : ValueMap)
    (src : BlockId) : ResolvedInst → ArgTile → Prop
  | .phi ty incoming, (v, cs) =>
      ∃ input, (src, input) ∈ incoming ∧ OperandTile ctx values ty input v cs
  | _, _ => False

def LowersEdge (ctx : WfIRContext OpCode) (f : ResolvedFunction)
    (blocks : BlockMap) (values : ValueMap) (src dst : BlockId)
    (b : BlockPtr) (args : List ArgTile) : Prop :=
  dst ≠ 0 ∧ blocks dst = some b ∧ ∃ block, f.blocks[dst]? = some block ∧
    ResolvesList (fun phi arg => PhiPassesArg ctx values src phi arg ∧
      phi.phiType.map lowerType = some (typeOf ctx.raw arg.1))
      (block.insts.filter fun inst => inst.phiType ≠ none) args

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

@[simp] theorem matchesOp_iff {D : Type} [HasOpInfo D] [HasDialect OpCode D] {code : D}
    {props : propertiesOf code} :
    MatchesOp ctx op code types operands regions props attrs ↔
      Veir.LLVMLowering.MatchesOp ctx op code types operands regions props attrs := by
  simp only [MatchesOp, Veir.LLVMLowering.MatchesOp, Prod.mk.injEq,
    Array.eq_empty_iff_size_eq_zero, OperationPtr.getSuccessors!.size_eq_getNumSuccessors!]

@[simp] theorem matchesTermOp_iff {code : Llvm} {props : propertiesOf code} :
    MatchesTermOp ctx op code args succs props ↔
      Veir.LLVMLowering.MatchesTermOp ctx op code args succs props := Iff.rfl

@[simp] theorem operandTile_eq : OperandTile ctx values = Veir.LLVMLowering.OperandTile ctx values := by
  funext ty value v cs
  apply propext
  cases value with
  | ref => rfl
  | intConst => cases ty; simp only [OperandTile, Veir.LLVMLowering.OperandTile, MatchesOp, Veir.LLVMLowering.MatchesOp, Prod.mk.injEq,
    Array.eq_empty_iff_size_eq_zero, OperationPtr.getSuccessors!.size_eq_getNumSuccessors!]

@[simp] theorem lowersInstTile_eq {id : ValueId} :
    LowersInstTile ctx values id = Veir.LLVMLowering.LowersInstTile ctx values id := by
  funext inst tile
  apply propext
  cases inst
  simp only [LowersInstTile, Veir.LLVMLowering.LowersInstTile, operandTile_eq, MatchesOp, Veir.LLVMLowering.MatchesOp, Prod.mk.injEq,
    Array.eq_empty_iff_size_eq_zero, OperationPtr.getSuccessors!.size_eq_getNumSuccessors!]

@[simp] theorem lowersResolvedInstTile_eq :
    LowersResolvedInstTile ctx values = Veir.LLVMLowering.LowersResolvedInstTile ctx values := by
  funext x tile
  rcases x with ⟨inst, i⟩
  cases inst <;> simp only [LowersResolvedInstTile, Veir.LLVMLowering.LowersResolvedInstTile, lowersInstTile_eq]

@[simp] theorem phiPassesArg_eq :
    PhiPassesArg ctx values src = Veir.LLVMLowering.PhiPassesArg ctx values src := by
  funext inst arg
  cases inst <;> cases arg <;> simp only [PhiPassesArg, Veir.LLVMLowering.PhiPassesArg, operandTile_eq]

@[simp] theorem lowersEdge_eq :
    LowersEdge ctx f blocks values src dst b args = Veir.LLVMLowering.LowersEdge ctx f blocks values src dst b args := by
  simp only [LowersEdge, Veir.LLVMLowering.LowersEdge, phiPassesArg_eq]

@[simp] theorem lowersTerminatorTile_eq :
    LowersTerminatorTile ctx f blocks values src = Veir.LLVMLowering.LowersTerminatorTile ctx f blocks values src := by
  funext term tile
  apply propext
  cases term <;> simp only [LowersTerminatorTile, Veir.LLVMLowering.LowersTerminatorTile,
    operandTile_eq, MatchesTermOp, Veir.LLVMLowering.MatchesTermOp, Veir.LLVMLowering.MatchesOp, lowersEdge_eq]

@[simp] theorem lowersBlock_eq {id : BlockId} :
    LowersBlock ctx f blocks values id dst = Veir.LLVMLowering.LowersBlock ctx f blocks values id dst := by
  simp only [LowersBlock, Veir.LLVMLowering.LowersBlock, lowersResolvedInstTile_eq, lowersTerminatorTile_eq]

@[simp] theorem lowersEntry_eq :
    LowersEntry ctx f blocks values dst = Veir.LLVMLowering.LowersEntry ctx f blocks values dst := by
  simp only [LowersEntry, Veir.LLVMLowering.LowersEntry, lowersResolvedInstTile_eq, lowersTerminatorTile_eq]

@[simp] theorem lowersFunction_eq : LowersFunction ctx = Veir.LLVMLowering.LowersFunction ctx := by
  funext f op
  apply propext
  simp only [LowersFunction, Veir.LLVMLowering.LowersFunction, MatchesOp, Veir.LLVMLowering.MatchesOp, Prod.mk.injEq,
    Array.eq_empty_iff_size_eq_zero, OperationPtr.getSuccessors!.size_eq_getNumSuccessors!, lowersEntry_eq, lowersBlock_eq]

theorem lowersModule_eq : LowersModule ctx = Veir.LLVMLowering.LowersModule ctx := by
  funext m root
  apply propext
  simp only [LowersModule, Veir.LLVMLowering.LowersModule, MatchesOp, Veir.LLVMLowering.MatchesOp, Prod.mk.injEq,
    Array.eq_empty_iff_size_eq_zero, OperationPtr.getSuccessors!.size_eq_getNumSuccessors!, lowersFunction_eq]

def ParsesModule (src : String) (ctx : WfIRContext OpCode) (root : OperationPtr) : Prop :=
  ∃ m r, ParsesTo src.toList m ∧ ResolvesModule m r ∧ LowersModule ctx r root

theorem parsesModule_iff : ParsesModule src ctx root ↔ Veir.LLVMParser.ParsesModule src ctx root := by
  simp only [ParsesModule, Veir.LLVMParser.ParsesModule, lowersModule_eq]
end LegacyOperation
#print axioms LegacyOperation.lowersModule_eq
#print axioms LegacyOperation.parsesModule_iff
