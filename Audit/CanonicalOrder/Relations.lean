import Veir.Parser.LLVM.Source.Attributes

namespace Veir.NameResolutionSketch
open LLVMParserProp

def ResolvedFunction.migrationEraseLocalNames (f : ResolvedFunction) : ResolvedFunction :=
  { f with header := { f.header with params := f.header.params.map fun p => { p with name := "" } } }

def ResolvedInst.migrationEquiv : ResolvedInst → ResolvedInst → Prop
  | .phi ty xs, .phi ty' ys => ty = ty' ∧ xs.Perm ys
  | i, j => i = j

def ResolvedBlock.migrationEquiv (b c : ResolvedBlock) : Prop :=
  ResolvesList ResolvedInst.migrationEquiv b.insts c.insts ∧ b.terminator = c.terminator

def ResolvedFunction.migrationEquiv (f g : ResolvedFunction) : Prop :=
  f.migrationEraseLocalNames.header = g.migrationEraseLocalNames.header ∧
    ResolvesList ResolvedBlock.migrationEquiv f.blocks.toList g.blocks.toList

def ResolvedModule.migrationEquiv (m m' : ResolvedModule) : Prop :=
  ResolvesList ResolvedFunction.migrationEquiv m.funcs m'.funcs

def ResolvedFunction.migrationNormalizeLiterals (f : ResolvedFunction) : ResolvedFunction :=
  { f with blocks := f.blocks.map (·.normalizeLiterals f.header.retType) }

def ResolvedModule.migrationNormalizeLiterals (m : ResolvedModule) : ResolvedModule :=
  ⟨m.funcs.map ResolvedFunction.migrationNormalizeLiterals⟩

end Veir.NameResolutionSketch
