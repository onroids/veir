import Audit.CanonicalOrder.ExpansionTiles

namespace Veir.LLVMFrontend.MigrationEquivalence

open LLVMParserProp NameResolutionSketch LLVMSource LLVMSource.MigrationEquivalence Skeleton
variable {f g : ResolvedFunction}

theorem definitions_eq (h : f.migrationEquiv g) : definitionLocations f = definitionLocations g := by
  have rows := map_indexed_eq h.2
    (fun b i => blockDefinitions (bodyBlock [] i) b.insts 0 0)
    (fun b i => blockDefinitions (bodyBlock [] i) b.insts 0 0)
    (fun _ _ _ hb => blockDefinitions_eq hb.1)
  simpa only [definitionLocations, List.flatMap_def] using congrArg (fun rows => rows.flatten.toArray) rows

theorem edgeInputs_eq (hf : FunctionDomain f) (hg : FunctionDomain g) (he : f.migrationEquiv g) :
    edgeInputs f src dst = edgeInputs g src dst := by
  have blocks := he.2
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
    simp only [edgeInputs, ha, hb, Option.bind_some, selected]

theorem terminatorOps_eq {a b : ResolvedTerminator} (hf : FunctionDomain f) (hg : FunctionDomain g) (he : f.migrationEquiv g)
    (ht : a = b) :
    terminatorOps f defs src next a = terminatorOps g defs src next b := by
  subst b
  cases a <;> simp only [terminatorOps, ← function_ret_eq he, edgeInputs_eq hf hg he]

theorem parameterTypes_eq (h : f.migrationEquiv g) :
    f.header.params.toArray.map (lowerType ·.ty) = g.header.params.toArray.map (lowerType ·.ty) := by
  simpa only [ResolvedFunction.migrationEraseLocalNames,
    List.map_toArray, Array.map_map, List.map_map, Function.comp_def] using
    congrArg (fun header : FuncHeader => header.params.toArray.map (lowerType ·.ty)) h.1

theorem functionOp_eq (h : f.migrationEquiv g) (blocks : List (Skeleton.Block Op)) :
    functionOp f.header blocks = functionOp g.header blocks := by
  simpa only [ResolvedFunction.migrationEraseLocalNames,
    functionOp, List.map_toArray, Array.map_map, List.map_map, Function.comp_def] using
    congrArg (fun header => functionOp header blocks) h.1

/-- Exact values and agreeing phi permutations produce the same ordered skeleton. -/
theorem function_eq_of_equiv (hf : FunctionDomain f) (hg : FunctionDomain g) (he : f.migrationEquiv g) :
    function f = function g := by
  unfold function
  rw [definitions_eq he, functionOp_eq he]
  apply congrArg (functionOp g.header)
  apply map_indexed_eq he.2
  intro a b i hb
  simp only [block, instructions_eq hb.1, parameterTypes_eq he, phiArguments_eq hb.1,
    terminatorOps_eq hf hg he hb.2]

theorem expand_eq_of_equiv (m n : ValidatedModule) (he : m.val.migrationEquiv n.val) : expand m = expand n := by
  have paired := he.imp fun f g hmem hfg => function_eq_of_equiv
    (m.property.functions f (List.of_mem_zip hmem).1) (n.property.functions g (List.of_mem_zip hmem).2) hfg
  unfold expand
  apply congrArg moduleOp
  exact map_indexed_eq paired (fun f i => rebase [⟨0, 0, i⟩] (function f))
    (fun g i => rebase [⟨0, 0, i⟩] (function g)) (fun _ _ i h => congrArg (rebase [⟨0, 0, i⟩]) h)


end Veir.LLVMFrontend.MigrationEquivalence
