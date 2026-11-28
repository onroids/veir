import Audit.CanonicalMigration.Shape
import Audit.CanonicalMigration.SignedPhis
import Audit.CanonicalMigration.CheckerIdentity

namespace Veir.CanonicalMigration
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend Shape

theorem checkPhis_normalize (h : ∀ i ∈ insts, InstSigned i) :
    Old.checkPhis site preds (insts.map ResolvedInst.normalizeLiterals) next =
      Old.checkPhis site preds insts next := by
  induction insts generalizing next with
  | nil => rfl
  | cons inst rest ih =>
    have tail : ∀ i ∈ rest, InstSigned i := fun i hi => h i (List.mem_cons_of_mem _ hi)
    cases inst with
    | bin b =>
      cases b with
      | bin op ty lhs rhs =>
        change Old.checkPhis site preds
          (.bin (.bin op ty (lhs.normalize ty) (rhs.normalize ty)) :: rest.map ResolvedInst.normalizeLiterals) next =
          Old.checkPhis site preds (.bin (.bin op ty lhs rhs) :: rest) next
        simp only [Old.checkPhis, List.any_map, List.findIdx_map, Function.comp_def, Shape.phiType]
    | phi ty incoming =>
      have head : ∀ e ∈ incoming, Old.signedPhiNormalize ty e.2 = e.2 := h _ (List.mem_cons_self ..)
      simp [ResolvedInst.normalizeLiterals, Old.checkPhis, List.map_map, Function.comp_def,
        phiAgreement_normalize head, ih tail]

theorem predecessors_normalize (fi : Nat) (f : ResolvedFunction) :
    Old.predecessors fi f.normalizeLiterals = Old.predecessors fi f := by
  simp [Old.predecessors, blocks, Array.toList_map, List.zipIdx_map, List.foldlM_map,
    ResolvedBlock.normalizeLiterals, Old.located, Array.map_map, Function.comp_def]

theorem checkReferences_normalize (fi : Nat) (f : ResolvedFunction) :
    Old.checkReferences fi f.normalizeLiterals = Old.checkReferences fi f := by
  simp only [Old.checkReferences, flatten_length, header]
  simp [blocks, Array.toList_map, List.zipIdx_map, List.forM_map,
    ResolvedBlock.normalizeLiterals, Old.require, Old.located]

theorem checkPhiTypes_normalize (fi : Nat) (f : ResolvedFunction) :
    Old.checkPhiTypes fi f.normalizeLiterals = Old.checkPhiTypes fi f := by
  simp [Old.checkPhiTypes, blocks, Array.toList_map, List.zipIdx_map, List.forM_map,
    ResolvedBlock.normalizeLiterals, Old.require, Old.located]

theorem checkConditionTypes_normalize (fi : Nat) (f : ResolvedFunction) :
    Old.checkConditionTypes fi f.normalizeLiterals = Old.checkConditionTypes fi f := by
  simp [Old.checkConditionTypes, blocks, Array.toList_map, List.zipIdx_map, List.forM_map,
    ResolvedBlock.normalizeLiterals, Old.require, Old.located]

theorem checkCFG_normalize (fi : Nat) (f : ResolvedFunction) (h : FunctionSigned f) :
    Old.checkCFG fi f.normalizeLiterals = Old.checkCFG fi f := by
  have body (preds : Array (List BlockId)) :
      f.normalizeLiterals.blocks.toList.zipIdx.forM (fun (b, i) =>
        Old.checkPhis (fun clause inst => Old.located fi f.normalizeLiterals clause (some i) (some inst)) preds[i]! b.insts 0) =
      f.blocks.toList.zipIdx.forM (fun (b, i) =>
        Old.checkPhis (fun clause inst => Old.located fi f clause (some i) (some inst)) preds[i]! b.insts 0) := by
    simp only [blocks, Array.toList_map, List.zipIdx_map, forM_map_result]
    apply forM_congr_mem
    rintro ⟨b, i⟩ hi
    exact checkPhis_normalize (h b (List.fst_mem_of_mem_zipIdx hi))
  have entry : f.normalizeLiterals.blocks[0]? =
      (f.blocks[0]?).map (·.normalizeLiterals f.header.retType) := by simp only [blocks, Array.getElem?_map]
  simp only [Old.checkCFG, entry, predecessors_normalize, body]
  cases f.blocks[0]? <;>
    simp [ResolvedBlock.normalizeLiterals, List.any_map, List.findIdx_map, Function.comp_def, Old.located]

theorem checkFunction_normalize (fi : Nat) (f : ResolvedFunction) (h : FunctionSigned f) :
    Old.checkFunction fi f.normalizeLiterals = Old.checkFunction fi f := by
  simp only [Old.checkFunction, checkCFG_normalize fi f h, checkReferences_normalize,
    checkPhiTypes_normalize, checkConditionTypes_normalize]

theorem checkModule_normalize (m : ResolvedModule) (h : ModuleSigned m) :
    Old.checkModule m.normalizeLiterals = Old.checkModule m := by
  simp only [Old.checkModule, ResolvedModule.normalizeLiterals, List.zipIdx_map, forM_map_result]
  apply forM_congr_mem
  rintro ⟨f, i⟩ hi
  exact checkFunction_normalize i f (h f (List.fst_mem_of_mem_zipIdx hi))

/-- Every diagnostic field, error priority and source location is preserved. -/
theorem checkFunction_resolved (fi : Nat) (h : Old.resolveFunction ast = some f) :
    LLVMFrontend.checkFunction fi f.normalizeLiterals = Old.checkFunction fi f := by
  rw [← CheckerIdentity.checkFunction_exact]
  exact checkFunction_normalize fi f (oldFunction_signed h)

theorem checkModule_resolved (h : Old.resolveModule ast = some m) :
    LLVMFrontend.checkModule m.normalizeLiterals = Old.checkModule m := by
  rw [← CheckerIdentity.checkModule_exact]
  exact checkModule_normalize m (oldModule_signed h)

#print axioms checkFunction_resolved
#print axioms checkModule_resolved

end Veir.CanonicalMigration
