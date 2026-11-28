import Veir.Parser.NameResolutionSketch

namespace Veir.CanonicalMigration.Old
open LLVMParserProp NameResolutionSketch

def bindings (header : FuncHeader) (insts : List Instruction) : List (String × ValueId) :=
  header.params.zipIdx.map (fun (p, i) => (p.name, .param i)) ++
    insts.zipIdx.map (fun (inst, i) => (inst.name, .inst i))

def resolveValue (env : NameEnv) (ty : LLType) : Value → Option ResolvedValue
  | .localIdent name => (env name).map .ref
  | .intConst value => some (.intConst value)
  | .boolConst b => if ty == .int 1 then some (.intConst (if b then 1 else 0)) else none

def resolveBinInst (env : NameEnv) (inst : BinInst) : Option ResolvedBinary := do
  let lhs ← resolveValue env inst.ty inst.lhs
  let rhs ← resolveValue env inst.ty inst.rhs
  return .bin inst.op inst.ty lhs rhs

def signedPhiNormalize (ty : LLType) : ResolvedValue → ResolvedValue
  | .ref id => .ref id
  | .intConst n => match ty with
    | .int w => .intConst (BitVec.ofInt w n).toInt

def resolveIncoming (labels : LabelEnv) (values : NameEnv) (ty : LLType) (input : PhiIncoming) :
    Option (BlockId × ResolvedValue) := do
  return (← labels input.predecessor, signedPhiNormalize ty (← resolveValue values ty input.value))

def resolveInst (labels : LabelEnv) (values : NameEnv) : Inst → Option ResolvedInst
  | .bin bin => ResolvedInst.bin <$> resolveBinInst values bin
  | .phi ty incoming => ResolvedInst.phi ty <$> incoming.mapM (resolveIncoming labels values ty)

def resolveTerminator (labels : LabelEnv) (values : NameEnv) (retType : LLType) :
    Terminator → Option ResolvedTerminator
  | .ret tv => do
    guard (tv.ty == retType)
    return .ret (← resolveValue values retType tv.val)
  | .br dst => return .br (← labels dst)
  | .condBr c yes no => return .condBr (← resolveValue values (.int 1) c) (← labels yes) (← labels no)

def resolveBlock (labels : LabelEnv) (values : NameEnv) (retType : LLType) (b : BasicBlock) :
    Option ResolvedBlock := do
  return ⟨← b.insts.mapM (fun i => resolveInst labels values i.inst),
    ← resolveTerminator labels values retType b.term⟩

def labelBindings (f : FuncDef) : List (String × BlockId) :=
  f.blocks.zipIdx.map fun (b, id) => (b.label, id)

def valueBindings (f : FuncDef) : List (String × ValueId) :=
  bindings f.header (f.blocks.flatMap (·.insts))

def resolveFunction (f : FuncDef) : Option ResolvedFunction := do
  let labelEntries := labelBindings f
  let valueEntries := valueBindings f
  guard (((labelEntries.map Prod.fst) ++ (valueEntries.map Prod.fst)).Nodup)
  let labels : LabelEnv := (labelEntries.lookup ·)
  let values : NameEnv := (valueEntries.lookup ·)
  let blocks ← f.blocks.mapM (resolveBlock labels values f.header.retType)
  return ⟨f.header, blocks.toArray⟩

def resolveModule (m : Module) : Option ResolvedModule :=
  ResolvedModule.mk <$> m.funcs.mapM resolveFunction

end Veir.CanonicalMigration.Old
