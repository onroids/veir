import Veir.Parser.LLVMParser
import Veir.Parser.LoweringReverse

/-! Specification equivalence for named operation observations.
Legacy relations are copied from parser/simplify@8c8e71e46ae4d042c8462f6c9262dda7734c030a.
The new relations come from parser/simplify@91557d262dc01b21e94d218a2cde0fa65e6ee535.
This audit belongs outside the maintained source tree.

Run `lake build Veir.Parser.LLVMParser Veir.Parser.LoweringReverse`, then
`lake env lean Audit/NamedOperationEquivalence.lean` on this audit branch.
The equalities below cover all inputs, including the predicates used in the
upstream, still-admitted print/parse round-trip theorem. They do not use that
theorem. No executable definition changes in this migration. -/
namespace Veir.LLVMLowering
open LLVMParserProp NameResolutionSketch
namespace Legacy
variable (ctx : WfIRContext OpCode)

def MatchesOp (op : OperationPtr)
    {Dialect : Type} [HasOpInfo Dialect] [HasDialect OpCode Dialect]
    (opcode : Dialect) (types : Array TypeAttr) (operands : Array ValuePtr)
    (regions : Array RegionPtr) (properties : propertiesOf opcode) (attrs : DictionaryAttr := .empty)
    (successors : Array BlockPtr := #[]) : Prop :=
  op.InBounds ctx.raw ∧ op.getProperties! ctx.raw opcode = properties ∧
  (op.getOpType! ctx.raw, op.getResultTypes! ctx.raw, op.getOperands! ctx.raw,
    op.getRegions! ctx.raw, op.getSuccessors! ctx.raw, op.getAttributes! ctx.raw) =
  (ofDialect OpCode opcode, types, operands, regions, successors, attrs)

def OperandTile (values : ValueMap) : LLType → ResolvedValue → ValuePtr → List OperationPtr → Prop
  | _, .ref id, v, cs => values id = some v ∧ cs = []
  | .int w, .intConst n, v, cs => ∃ c, cs = [c] ∧ v = .opResult (c.getResult 0) ∧
      MatchesOp ctx c Llvm.mlir__constant #[lowerType (.int w)] #[] #[]
        (LLVMConstantProperties.mk (.integer (IntegerAttr.ofInt n (.signless w))))

def LowersInstTile (values : ValueMap) (id : ValueId) : ResolvedBinary → List OperationPtr → Prop
  | .bin opc ty l r, tile => ∃ vl vr cl cr op, tile = cl ++ cr ++ [op] ∧
      OperandTile ctx values ty l vl cl ∧ OperandTile ctx values ty r vr cr ∧
      values id = some (.opResult (op.getResult 0)) ∧
      MatchesOp ctx op (binOpcode opc) #[lowerType ty] #[vl, vr] #[] default

abbrev MatchesTermOp (ctx : WfIRContext OpCode) (op : OperationPtr) (code : Llvm)
    (args : Array ValuePtr) (successors : Array BlockPtr) (props : propertiesOf code) : Prop :=
  MatchesOp ctx op code #[] args #[] props .empty successors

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

def ParsesModule (src : String) (ctx : WfIRContext OpCode) (root : OperationPtr) : Prop :=
  ∃ m r, ParsesTo src.toList m ∧ ResolvesModule m r ∧ LowersModule ctx r root

def FunctionLayout (ctx : WfIRContext OpCode) (op : OperationPtr) : Prop :=
  ∃ (name : String) (ret : TypeAttr) (region : RegionPtr),
    bareName name ∧
    MatchesOp ctx op Llvm.func #[] #[] #[region]
      (LLVMFuncProperties.mk ⟨name.toUTF8⟩
        { inputs := #[] ,
          outputs := #[ret.val] } defaultFuncExtra)

def Module.isValid (ctx : WfIRContext OpCode) (root : OperationPtr) : Prop :=
  ∃ (region : RegionPtr) (body : BlockPtr) (funcs : List OperationPtr),
    MatchesOp ctx root Builtin.module #[] #[] #[region] default defaultModuleAttrs ∧
    region.BlockChain ctx.raw #[body] ∧
    body.OpChain ctx.raw funcs.toArray ∧
    body.getArgumentTypes! ctx.raw = #[] ∧
    ∀ op ∈ funcs, FunctionLayout ctx op

end Legacy
namespace NamedOperationAudit
variable {ctx : WfIRContext OpCode} {D : Type} [HasOpInfo D] [HasDialect OpCode D]
variable {code : D} {props : propertiesOf code}

@[simp] theorem matches_iff :
    Legacy.MatchesOp ctx op code types operands regions props attrs successors ↔
      MatchesOp ctx op code types operands regions props attrs successors := by
  simp only [Legacy.MatchesOp, Prod.mk.injEq]
  constructor
  · rintro ⟨hi, hp, ht, hr, ho, hg, hs, ha⟩
    exact ⟨hi, hp, ht, hr, ho, hg, hs, ha⟩
  · intro h
    exact ⟨h.inBounds, h.properties_eq, h.opcode_eq, h.resultTypes_eq,
      h.operands_eq, h.regions_eq, h.successors_eq, h.attributes_eq⟩

@[simp] theorem matches_eq : @Legacy.MatchesOp = @MatchesOp := by
  funext ctx op D info dialect code types operands regions props attrs successors
  exact propext matches_iff

theorem operandTile_eq : Legacy.OperandTile = OperandTile := by
  funext ctx values ty value v cs
  apply propext
  cases value <;> cases ty <;> simp [Legacy.OperandTile, OperandTile]

theorem instTile_eq : Legacy.LowersInstTile = LowersInstTile := by
  funext ctx values id inst tile
  apply propext
  cases inst
  simp [Legacy.LowersInstTile, LowersInstTile, operandTile_eq]

theorem resolvedInstTile_eq : Legacy.LowersResolvedInstTile = LowersResolvedInstTile := by
  funext ctx values inst tile
  rcases inst with ⟨inst, i⟩
  cases inst <;> simp only [Legacy.LowersResolvedInstTile, LowersResolvedInstTile, instTile_eq]

theorem phiPassesArg_eq : Legacy.PhiPassesArg = PhiPassesArg := by
  funext ctx values src phi arg
  cases phi <;> cases arg <;> simp only [Legacy.PhiPassesArg, PhiPassesArg, operandTile_eq]

theorem edge_eq : Legacy.LowersEdge = LowersEdge := by
  funext ctx f blocks values src dst b args
  simp only [Legacy.LowersEdge, LowersEdge, phiPassesArg_eq]

theorem termTile_eq : Legacy.LowersTerminatorTile = LowersTerminatorTile := by
  funext ctx f blocks values src term tile
  apply propext
  cases term <;> simp [Legacy.LowersTerminatorTile, LowersTerminatorTile,
    Legacy.MatchesTermOp, MatchesTermOp, operandTile_eq, edge_eq]

theorem block_eq : Legacy.LowersBlock = LowersBlock := by
  funext ctx f blocks values id dst
  simp only [Legacy.LowersBlock, LowersBlock, resolvedInstTile_eq, termTile_eq]

theorem entry_eq : Legacy.LowersEntry = LowersEntry := by
  funext ctx f blocks values dst
  simp only [Legacy.LowersEntry, LowersEntry, resolvedInstTile_eq, termTile_eq]

theorem function_eq : Legacy.LowersFunction = LowersFunction := by
  funext ctx f op
  apply propext
  simp only [Legacy.LowersFunction, LowersFunction, matches_eq, entry_eq, block_eq]

theorem module_eq : Legacy.LowersModule = LowersModule := by
  funext ctx m root
  apply propext
  simp only [Legacy.LowersModule, LowersModule, matches_eq, function_eq]

theorem parsesModule_eq : Legacy.ParsesModule = LLVMParser.ParsesModule := by
  funext src ctx root
  simp only [Legacy.ParsesModule, LLVMParser.ParsesModule, module_eq]

theorem functionLayout_eq : Legacy.FunctionLayout = LLVMParser.FunctionLayout := by
  funext ctx op
  apply propext
  simp only [Legacy.FunctionLayout, LLVMParser.FunctionLayout, matches_eq]

theorem moduleValid_eq : Legacy.Module.isValid = LLVMParser.Module.isValid := by
  funext ctx root
  apply propext
  simp only [Legacy.Module.isValid, LLVMParser.Module.isValid, matches_eq, functionLayout_eq]

#print axioms matches_iff
#print axioms module_eq
#print axioms parsesModule_eq
#print axioms moduleValid_eq
end NamedOperationAudit
end Veir.LLVMLowering
