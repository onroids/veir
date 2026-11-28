import Audit.CanonicalMigration.Common

namespace Veir.CanonicalMigration
open LLVMParserProp NameResolutionSketch

def InstSigned : ResolvedInst → Prop
  | .bin _ => True
  | .phi ty incoming => ∀ e ∈ incoming, Old.signedPhiNormalize ty e.2 = e.2

def BlockSigned (b : ResolvedBlock) : Prop := ∀ i ∈ b.insts, InstSigned i
def FunctionSigned (f : ResolvedFunction) : Prop := ∀ b ∈ f.blocks.toList, BlockSigned b
def ModuleSigned (m : ResolvedModule) : Prop := ∀ f ∈ m.funcs, FunctionSigned f

theorem oldIncoming_signed (h : Old.resolveIncoming labels values ty input = some edge) :
    Old.signedPhiNormalize ty edge.2 = edge.2 := by
  change (labels input.predecessor).bind (fun pred =>
    (Old.resolveValue values ty input.value).bind (fun v => some (pred, Old.signedPhiNormalize ty v))) = some edge at h
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨pred, _, value, _, rfl⟩ := h
  exact signed_idem ty value

theorem oldInst_signed (h : Old.resolveInst labels values input = some output) : InstSigned output := by
  cases input with
  | bin b =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    trivial
  | phi ty inputs =>
    obtain ⟨incoming, hi, rfl⟩ := Option.map_eq_some_iff.mp h
    exact mapM_all hi (fun _ _ h => oldIncoming_signed h)

theorem oldBlock_signed (h : Old.resolveBlock labels values ret input = some output) : BlockSigned output := by
  change (input.insts.mapM fun i => Old.resolveInst labels values i.inst).bind (fun insts =>
    (Old.resolveTerminator labels values ret input.term).bind (fun term => some ⟨insts, term⟩)) = some output at h
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨insts, hi, term, _, rfl⟩ := h
  exact mapM_all hi (fun _ _ h => oldInst_signed h)

theorem oldFunction_signed (h : Old.resolveFunction ast = some output) : FunctionSigned output := by
  let labels : LabelEnv := fun name => List.lookup name (Old.labelBindings ast)
  let values : NameEnv := fun name => List.lookup name (Old.valueBindings ast)
  let unique := ((Old.labelBindings ast).map Prod.fst ++ (Old.valueBindings ast).map Prod.fst).Nodup
  change (guard unique : Option Unit).bind
    (fun _ => (ast.blocks.mapM (Old.resolveBlock labels values ast.header.retType)).bind
      (fun blocks => some ⟨ast.header, blocks.toArray⟩)) = some output at h
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, _, blocks, hb, rfl⟩ := h
  simpa [FunctionSigned] using mapM_all hb (fun _ _ h => oldBlock_signed h)

theorem oldModule_signed (h : Old.resolveModule ast = some output) : ModuleSigned output := by
  obtain ⟨functions, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  exact mapM_all hf (fun _ _ h => oldFunction_signed h)

theorem phiAgreement_normalize {ty : LLType} {incoming : List (BlockId × ResolvedValue)}
    (h : ∀ e ∈ incoming, Old.signedPhiNormalize ty e.2 = e.2) :
    PhiInputsAgree (incoming.map fun e => (e.1, e.2.normalize ty)) ↔ PhiInputsAgree incoming := by
  constructor
  · intro agree a ha b hb equal
    apply (normalize_injective_on_signed (h a ha) (h b hb)).mp
    exact agree _ (List.mem_map.mpr ⟨a, ha, rfl⟩) _ (List.mem_map.mpr ⟨b, hb, rfl⟩) equal
  · intro agree a ha b hb equal
    obtain ⟨rawA, hrawA, rfl⟩ := List.mem_map.mp ha
    obtain ⟨rawB, hrawB, rfl⟩ := List.mem_map.mp hb
    exact congrArg (·.normalize ty) (agree rawA hrawA rawB hrawB equal)

#print axioms oldModule_signed
#print axioms phiAgreement_normalize

end Veir.CanonicalMigration
