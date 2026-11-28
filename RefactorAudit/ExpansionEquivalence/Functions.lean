import RefactorAudit.ExpansionEquivalence.Tiles

namespace Veir.LLVMFrontend.Equivalence

open LLVMParserProp NameResolutionSketch LLVMSource SkeletonPrototype
variable {f g : ResolvedFunction}

theorem definitions_eq (h : f.Equiv g) : definitionLocations f = definitionLocations g := by
  have rows := map_indexed_eq (function_blocks h)
    (fun b i => blockDefinitions (bodyBlock [] i) b.insts 0 0)
    (fun b i => blockDefinitions (bodyBlock [] i) b.insts 0 0)
    (fun _ _ _ hb => blockDefinitions_eq hb.1)
  simpa only [definitionLocations, List.flatMap_def] using congrArg (fun rows => rows.flatten.toArray) rows

theorem edgeInputs_eq (hf : FunctionDomain f) (hg : FunctionDomain g) (he : f.Equiv g) :
    (edgeInputs f src dst).map normInput = (edgeInputs g src dst).map normInput := by
  have blocks := function_blocks he
  have size : f.blocks.size = g.blocks.size := by simpa using blocks.length_eq
  cases ha : f.blocks[dst]? <;> cases hb : g.blocks[dst]?
  · simp [edgeInputs, ha, hb]
  · have hn := Array.getElem?_eq_none_iff.mp ha
    have hs := (Array.getElem?_eq_some_iff.mp hb).1
    omega
  · have hn := Array.getElem?_eq_none_iff.mp hb
    have hs := (Array.getElem?_eq_some_iff.mp ha).1
    omega
  · rename_i a b
    have paired := blocks.getElem? (by simpa using ha) (by simpa using hb)
    have selected := selectPhiInputs_eq paired.1
      (fun ty inputs hi => domain_phi_agrees hf (LLVMSource.mem_of_get ha) hi)
      (fun ty inputs hi => domain_phi_agrees hg (LLVMSource.mem_of_get hb) hi) (src := src)
    cases hx : selectPhiInputs src a.insts <;> cases hy : selectPhiInputs src b.insts <;>
      simp_all only [edgeInputs, Option.bind_some, Option.map_none,
        Option.map_some, Option.some.injEq, reduceCtorEq, Option.getD_none, Option.getD_some]

theorem terminatorOps_eq {a b : ResolvedTerminator} (hf : FunctionDomain f) (hg : FunctionDomain g) (he : f.Equiv g)
    (ht : a.normalizeLiterals f.header.retType = b.normalizeLiterals f.header.retType) :
    terminatorOps f defs src next a = terminatorOps g defs src next b := by
  have operands (dst next) := operands_eq (defs := defs) (block := bodyBlock [] src) (next := next) (edgeInputs_eq hf hg he (src := src) (dst := dst))
  cases a <;> cases b <;> simp only [ResolvedTerminator.normalizeLiterals,
    ResolvedTerminator.ret.injEq, ResolvedTerminator.br.injEq, ResolvedTerminator.condBr.injEq, reduceCtorEq] at ht
  · obtain ⟨_, hr, hl⟩ := value_fields ht defs (bodyBlock [] src) next
    simp only [terminatorOps, ← function_ret_eq he, hr, hl]
  · cases ht; simp only [terminatorOps, operands]
  · obtain ⟨hv, rfl, rfl⟩ := ht
    obtain ⟨hc, hr, hl⟩ := value_fields hv defs (bodyBlock [] src) next
    simp only [terminatorOps, hc, hr, hl, operands]

theorem parameterTypes_eq (h : f.Equiv g) :
    f.header.params.toArray.map (lowerType ·.ty) = g.header.params.toArray.map (lowerType ·.ty) := by
  simpa only [ResolvedFunction.normalizeLiterals, ResolvedFunction.eraseLocalNames,
    List.map_toArray, Array.map_map, List.map_map, Function.comp_def] using
    congrArg (fun header : FuncHeader => header.params.toArray.map (lowerType ·.ty)) h.1

theorem functionOp_eq (h : f.Equiv g) (blocks : List (SkeletonPrototype.Block Op)) :
    functionOp f.header blocks = functionOp g.header blocks := by
  simpa only [ResolvedFunction.normalizeLiterals, ResolvedFunction.eraseLocalNames,
    functionOp, List.map_toArray, Array.map_map, List.map_map, Function.comp_def] using
    congrArg (fun header => functionOp header blocks) h.1

/-- Equality is proved after raw validation on both sides. In particular, source
equivalence is not used to transfer acceptance across differently spelled phis. -/
theorem function_eq_of_equiv (hf : FunctionDomain f) (hg : FunctionDomain g) (he : f.Equiv g) :
    function f = function g := by
  unfold function
  rw [definitions_eq he, functionOp_eq he]
  apply congrArg (functionOp g.header)
  apply map_indexed_eq (function_blocks he)
  intro a b i hb
  simp only [block, instructions_eq hb.1, parameterTypes_eq he, phiArguments_eq hb.1,
    terminatorOps_eq hf hg he hb.2]

theorem expand_eq_of_equiv (m n : ValidatedModule) (he : m.val.Equiv n.val) : expand m = expand n := by
  have paired := he.imp fun f g hmem hfg => function_eq_of_equiv
    (m.property f (List.of_mem_zip hmem).1) (n.property g (List.of_mem_zip hmem).2) hfg
  unfold expand
  apply congrArg moduleOp
  exact map_indexed_eq paired (fun f i => rebase [⟨0, 0, i⟩] (function f))
    (fun g i => rebase [⟨0, 0, i⟩] (function g)) (fun _ _ i h => congrArg (rebase [⟨0, 0, i⟩]) h)

#print axioms function_eq_of_equiv
#print axioms expand_eq_of_equiv

end Veir.LLVMFrontend.Equivalence
