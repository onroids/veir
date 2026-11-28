import RefactorAudit.Representation.Function
import Experiment.Skeleton.Uniqueness

namespace Veir.SkeletonPrototype.LLVMGraphBridge

open LLVMParserProp NameResolutionSketch LLVMLowering LLVMLowering.Unique
open LLVMFrontend (bodyBlock rebase)

private abbrev slot (i : Nat) : OpPath := [⟨0, 0, i⟩]

/-- The module's existing function chain supplies the outer index; each child
uses the same chain-derived function placement already proved above. -/
noncomputable def modulePlacement (ctx : WfIRContext OpCode) (root : OperationPtr)
    (region : RegionPtr) (block : BlockPtr) (funcs : List OperationPtr) : Placement where
  operation path := match path with
    | [] => root
    | step :: rest => (functionPlacement ctx funcs[step.operation]!).operation rest
  region path := match path.owner with
    | [] => region
    | step :: rest => (functionPlacement ctx funcs[step.operation]!).region ⟨rest, path.index⟩
  block path := match path.region.owner with
    | [] => block
    | step :: rest => (functionPlacement ctx funcs[step.operation]!).block ⟨⟨rest, path.region.index⟩, path.index⟩

variable {ctx : WfIRContext OpCode} {root : OperationPtr} {region : RegionPtr} {block : BlockPtr}
  {funcs : List OperationPtr} {i : Nat} {ptr : OperationPtr}

@[simp] theorem module_operation (h : funcs[i]? = some ptr) (path : OpPath) :
    (modulePlacement ctx root region block funcs).operation (⟨0, 0, i⟩ :: path) =
      (functionPlacement ctx ptr).operation path := by
  simp [modulePlacement, List.getElem!_eq_getElem?_getD, h]

@[simp] theorem module_region (h : funcs[i]? = some ptr) (owner : OpPath) (index : Nat) :
    (modulePlacement ctx root region block funcs).region ⟨⟨0, 0, i⟩ :: owner, index⟩ =
      (functionPlacement ctx ptr).region ⟨owner, index⟩ := by
  simp [modulePlacement, List.getElem!_eq_getElem?_getD, h]

@[simp] theorem module_block (h : funcs[i]? = some ptr) (owner : OpPath) (ri bi : Nat) :
    (modulePlacement ctx root region block funcs).block ⟨⟨⟨0, 0, i⟩ :: owner, ri⟩, bi⟩ =
      (functionPlacement ctx ptr).block ⟨⟨owner, ri⟩, bi⟩ := by
  simp [modulePlacement, List.getElem!_eq_getElem?_getD, h]

@[simp] theorem module_value (h : funcs[i]? = some ptr) (value : ValueRef) :
    (modulePlacement ctx root region block funcs).value (value.prefixed (slot i)) =
      (functionPlacement ctx ptr).value value := by
  cases value <;> simp [Placement.value, ValueRef.prefixed, BlockPath.prefixed, h]

theorem LowersModule.domain (h : LowersModule ctx m root) : LLVMSource.ModuleDomain m := by
  obtain ⟨_, _, _, _, _, _, _, functions⟩ := h
  intro f hf
  obtain ⟨ptr, _, hp⟩ := ResolvesList.mem_left functions hf
  exact LowersFunction.domain hp

private theorem rebase_regionAt (pre : OpPath) (tree : LLVMFrontend.Op) (path : RegionPath) :
    (rebase pre tree).regionAt path = (tree.regionAt path).map
      (fun r => ⟨r.blocks.map (fun b => ⟨b.arguments, b.operations.map (rebase pre)⟩)⟩) := by
  unfold Operation.regionAt
  rw [LLVMFrontend.rebase_at]
  cases ho : tree.at path.owner with
  | none => simp
  | some op => cases op; simp [LLVMFrontend.rebase_mk, Operation.regions]

theorem module_path_shape (m : LLVMSource.ValidatedModule)
    (hp : (LLVMFrontend.expand m).at path = some node) : path = [] ∨
      ∃ i f tail child, m.val.funcs[i]? = some f ∧ path = slot i ++ tail ∧
        (LLVMFrontend.function f).at tail = some child ∧ node = rebase (slot i) child := by
  cases path with
  | nil => exact Or.inl rfl
  | cons step tail =>
    obtain ⟨r, b, i⟩ := step
    cases r with
    | succ => simp [LLVMFrontend.expand, LLVMFrontend.moduleOp, Operation.at, Operation.regions] at hp
    | zero => cases b with
      | succ => simp [LLVMFrontend.expand, LLVMFrontend.moduleOp, Operation.at, Operation.regions] at hp
      | zero =>
        cases hs : m.val.funcs[i]? with
        | none => simp [LLVMFrontend.expand, LLVMFrontend.moduleOp, Operation.at, Operation.regions, hs] at hp
        | some f =>
          have hh : ((LLVMFrontend.function f).at tail).map (rebase (slot i)) = some node := by
            simpa [LLVMFrontend.expand, LLVMFrontend.moduleOp, Operation.at, Operation.regions,
              hs, LLVMFrontend.rebase_at] using hp
          obtain ⟨child, hc, rfl⟩ := Option.map_eq_some_iff.mp hh
          exact Or.inr ⟨i, f, tail, child, hs, rfl, hc, rfl⟩

private theorem module_child (m : LLVMSource.ValidatedModule) (hf : m.val.funcs[i]? = some f) :
    (LLVMFrontend.expand m).at (slot i) = some (rebase (slot i) (LLVMFrontend.function f)) := by
  simp [LLVMFrontend.expand, LLVMFrontend.moduleOp, Operation.at, Operation.regions, hf]

private theorem operation_rebased (hp : funcs[i]? = some ptr)
    (h : OperationRealizes ctx (functionPlacement ctx ptr) path node) :
    OperationRealizes ctx (modulePlacement ctx root region block funcs) (slot i ++ path) (rebase (slot i) node) := by
  cases node with
  | mk label regions =>
    rw [LLVMFrontend.rebase_mk]
    constructor
    · simpa [hp] using h.inBounds
    · simpa [hp, LLVMFrontend.rebase_mk, Operation.label] using h.code
    · simpa [hp, LLVMFrontend.rebase_mk, Operation.label] using h.properties
    · simpa [hp, LLVMFrontend.rebase_mk, Operation.label] using h.attributes
    · simpa [hp, LLVMFrontend.rebase_mk, Operation.label] using h.results
    · simpa [hp, Operation.label, Array.map_map, Function.comp_def] using h.operands
    · simpa [hp, Operation.label, Array.map_map, Function.comp_def, BlockPath.prefixed] using h.successors
    · simpa [hp, LLVMFrontend.rebase_mk, Operation.regions] using h.regions

private theorem region_rebased (hp : funcs[i]? = some ptr)
    (h : RegionRealizes ctx (functionPlacement ctx ptr) path node) :
    RegionRealizes ctx (modulePlacement ctx root region block funcs) ⟨slot i ++ path.owner, path.index⟩
      ⟨node.blocks.map (fun b => ⟨b.arguments, b.operations.map (rebase (slot i))⟩)⟩ := by
  constructor
  · simpa [hp] using h.inBounds
  · simpa [hp] using h.parent
  · simpa [hp] using h.blocks

private theorem block_rebased (hp : funcs[i]? = some ptr)
    (h : BlockRealizes ctx (functionPlacement ctx ptr) path node) :
    BlockRealizes ctx (modulePlacement ctx root region block funcs) (path.prefixed (slot i))
      ⟨node.arguments, node.operations.map (rebase (slot i))⟩ := by
  constructor
  · simpa [hp, BlockPath.prefixed] using h.inBounds
  · simpa [hp, BlockPath.prefixed] using h.parent
  · simpa [hp, BlockPath.prefixed] using h.arguments
  · simpa [hp, BlockPath.prefixed, BlockPath.child] using h.operations

private theorem function_at_index (functions : ResolvesList (LowersFunction ctx) fs funcs)
    (hs : fs[i]? = some f) : ∃ ptr, funcs[i]? = some ptr ∧ LowersFunction ctx f ptr := by
  have hi : i < funcs.length := functions.length_eq ▸ (List.getElem?_eq_some_iff.mp hs).1
  exact ⟨funcs[i], List.getElem?_eq_getElem hi, functions.getElem? hs (List.getElem?_eq_getElem hi)⟩

private theorem module_observations (m : LLVMSource.ValidatedModule)
    (hm : MatchesOp ctx root Builtin.module #[] #[] #[region] default defaultModuleAttrs)
    (hr : region.BlockChain ctx.raw #[block]) (hb : block.OpChain ctx.raw funcs.toArray)
    (ht : block.getArgumentTypes! ctx.raw = #[])
    (functions : ResolvesList (LowersFunction ctx) m.val.funcs funcs) :
    let p := modulePlacement ctx root region block funcs
    (∀ path node, (LLVMFrontend.expand m).at path = some node → OperationRealizes ctx p path node) ∧
    (∀ path node, (LLVMFrontend.expand m).regionAt path = some node → RegionRealizes ctx p path node) ∧
    (∀ path node, (LLVMFrontend.expand m).blockAt path = some node → BlockRealizes ctx p path node) := by
  have root_fields : OperationRealizes ctx (modulePlacement ctx root region block funcs) [] (LLVMFrontend.expand m) := by
    refine ⟨hm.inBounds, hm.opcode_eq, ?_, hm.attributes_eq, hm.resultTypes_eq, ?_, ?_, ?_⟩
    · change root.getProperties! ctx.raw (ofDialect OpCode Builtin.module) =
        HasDialect.ofDialectProperties OpCode Builtin.module default
      have hc := hm.opcode_eq
      have hp := hm.properties_eq
      unfold OperationPtr.getOpType! at hc
      unfold OperationPtr.getProperties! at *
      simp only [ofDialect_hasDialectRefl, hc, dite_true] at hp ⊢
      exact (congrArg (HasDialect.ofDialectProperties OpCode Builtin.module) hp).symm.trans
        (HasDialect.ofDialectProperties_toDialectProperties ..) |>.symm
    · simpa [LLVMFrontend.expand, LLVMFrontend.moduleOp, Operation.label, modulePlacement] using hm.operands_eq
    · simpa [LLVMFrontend.expand, LLVMFrontend.moduleOp, Operation.label, modulePlacement] using hm.successors_eq
    · simpa [LLVMFrontend.expand, LLVMFrontend.moduleOp, Operation.regions, modulePlacement] using hm.regions_eq
  have body_fields : RegionRealizes ctx (modulePlacement ctx root region block funcs) ⟨[], 0⟩
      ⟨[⟨#[], m.val.funcs.zipIdx.map (fun (f, i) => rebase (slot i) (LLVMFrontend.function f))⟩]⟩ := by
    exact ⟨hr.inBounds, hm.singletonRegion_parent hr.inBounds, by simpa [modulePlacement] using hr⟩
  have block_fields : BlockRealizes ctx (modulePlacement ctx root region block funcs) (bodyBlock [] 0)
      ⟨#[], m.val.funcs.zipIdx.map (fun (f, i) => rebase (slot i) (LLVMFrontend.function f))⟩ := by
    have reads : (List.range m.val.funcs.length).toArray.map
        (fun i => (modulePlacement ctx root region block funcs).operation (slot i)) = funcs.toArray := by
      rw [functions.length_eq]
      apply Array.ext_getElem?
      intro j
      by_cases hj : j < funcs.length
      · simp [modulePlacement, functionPlacement, List.getElem!_eq_getElem?_getD, hj]
      · simp [modulePlacement, functionPlacement, hj]
    refine ⟨hb.blockInBounds, ?_, ht, ?_⟩
    · exact hr.opParent (bl := block) (by simp)
    · simp only [List.length_map, List.length_zipIdx]
      change block.OpChain ctx.raw ((List.range m.val.funcs.length).toArray.map
        (fun i => (modulePlacement ctx root region block funcs).operation (slot i)))
      rw [reads]
      exact hb
  refine ⟨?_, ?_, ?_⟩
  · intro path node hp
    rcases module_path_shape m hp with rfl | ⟨i, f, tail, child, hs, rfl, hc, rfl⟩
    · cases hp; exact root_fields
    · obtain ⟨ptr, hp, hf⟩ := function_at_index functions hs
      exact operation_rebased hp ((LowersFunction_observations hf).1 _ _ hc)
  · rintro ⟨owner, index⟩ node hp
    obtain ⟨op, ho, hr⟩ := Option.bind_eq_some_iff.mp hp
    rcases module_path_shape m ho with rfl | ⟨i, f, tail, child, hs, rfl, hc, rfl⟩
    · cases ho
      cases index with
      | zero => cases hr; exact body_fields
      | succ => simp [LLVMFrontend.expand, LLVMFrontend.moduleOp, Operation.regions] at hr
    · have hh : (rebase (slot i) (LLVMFrontend.function f)).regionAt ⟨tail, index⟩ = some node := by
        simpa [Operation.regionAt, LLVMFrontend.rebase_at, hc] using hr
      rw [rebase_regionAt] at hh
      obtain ⟨source, hsource, rfl⟩ := Option.map_eq_some_iff.mp hh
      obtain ⟨ptr, hp, hf⟩ := function_at_index functions hs
      exact region_rebased hp ((LowersFunction_observations hf).2.1 _ _ hsource)
  · rintro ⟨⟨owner, ri⟩, bi⟩ node hp
    obtain ⟨r, hr, hb'⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨op, ho, hr⟩ := Option.bind_eq_some_iff.mp hr
    rcases module_path_shape m ho with rfl | ⟨i, f, tail, child, hs, rfl, hc, rfl⟩
    · cases ho
      cases ri with
      | succ => simp [LLVMFrontend.expand, LLVMFrontend.moduleOp, Operation.regions] at hr
      | zero => cases hr; cases bi with
        | zero => cases hb'; exact block_fields
        | succ => simp at hb'
    · have hh : (rebase (slot i) (LLVMFrontend.function f)).blockAt ⟨⟨tail, ri⟩, bi⟩ = some node := by
        simp [Operation.blockAt, Operation.regionAt, LLVMFrontend.rebase_at, hc, hr, hb']
      rw [LLVMFrontend.rebase_blockAt] at hh
      obtain ⟨source, hsource, rfl⟩ := Option.map_eq_some_iff.mp hh
      obtain ⟨ptr, hp, hf⟩ := function_at_index functions hs
      exact block_rebased hp ((LowersFunction_observations hf).2.2 _ _ hsource)

theorem module_region_shape (m : LLVMSource.ValidatedModule)
    (hr : (LLVMFrontend.expand m).regionAt path = some node) :
    path = ⟨[], 0⟩ ∨ ∃ i f, m.val.funcs[i]? = some f ∧ path = ⟨slot i, 0⟩ := by
  obtain ⟨owner, index⟩ := path
  obtain ⟨op, ho, hr⟩ := Option.bind_eq_some_iff.mp hr
  rcases module_path_shape m ho with rfl | ⟨i, f, tail, child, hs, rfl, hc, rfl⟩
  · cases ho
    cases index with
    | zero => exact Or.inl rfl
    | succ => simp [LLVMFrontend.expand, LLVMFrontend.moduleOp, Operation.regions] at hr
  · have hh : (rebase (slot i) (LLVMFrontend.function f)).regionAt ⟨tail, index⟩ = some node := by
      simpa [Operation.regionAt, LLVMFrontend.rebase_at, hc] using hr
    rw [rebase_regionAt] at hh
    obtain ⟨source, hsource, _⟩ := Option.map_eq_some_iff.mp hh
    have he := function_region_shape (m.property f (List.mem_of_getElem? hs)) hsource
    cases he
    exact Or.inr ⟨i, f, hs, rfl⟩

/-- Every old module represents the total expansion on its independently derived domain. -/
theorem LowersModule_represents (h : LowersModule ctx m root) :
    ∃ hd : LLVMSource.ModuleDomain m, Represents ctx root (LLVMFrontend.expand ⟨m, hd⟩) := by
  have hd := LowersModule.domain h
  let validated : LLVMSource.ValidatedModule := ⟨m, hd⟩
  obtain ⟨region, block, funcs, hm, hr, functionChain, ht, functions⟩ := h
  let p := modulePlacement ctx root region block funcs
  obtain ⟨operations, regions, blocks⟩ := module_observations validated hm hr functionChain ht functions
  have root_ne (path node) (hp : (LLVMFrontend.expand validated).at path = some node)
      (hne : path ≠ []) : p.operation [] ≠ p.operation path := by
    intro he
    rcases module_path_shape validated hp with hz | ⟨i, f, tail, child, hs, rfl, hc, rfl⟩
    · exact hne hz
    · obtain ⟨ptr, hptr, hf⟩ := function_at_index functions hs
      have eqptr : root = (functionPlacement ctx ptr).operation tail := by simpa [p, hptr, modulePlacement] using he
      have fields := (LowersFunction_observations hf).1 _ _ hc
      rcases function_path_shape (LowersFunction.domain hf) hc with rfl | ⟨_, _, _, _, _, _, leaf⟩
      · cases hc
        have codes := congrArg (OperationPtr.getOpType! · ctx.raw) eqptr
        rw [hm.opcode_eq, fields.code] at codes
        cases codes
      · have rs := fields.regions
        rw [← eqptr, hm.regions_eq, leaf] at rs
        simp at rs
  have region_inj (a b : RegionPath) (ha : ((LLVMFrontend.expand validated).regionAt a).isSome)
      (hb : ((LLVMFrontend.expand validated).regionAt b).isSome) (he : p.region a = p.region b) : a = b := by
    obtain ⟨ra, ha⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨rb, hb⟩ := Option.isSome_iff_exists.mp hb
    have owners : p.operation a.owner = p.operation b.owner := Option.some.inj
      ((regions _ _ ha).parent.symm.trans ((congrArg (RegionPtr.getParent! · ctx.raw) he).trans (regions _ _ hb).parent))
    rcases module_region_shape validated ha with rfl | ⟨i, f, hi, rfl⟩
    · rcases module_region_shape validated hb with rfl | ⟨j, g, hj, rfl⟩
      · rfl
      · exact (root_ne _ _ (module_child validated hj) (by simp) owners).elim
    · rcases module_region_shape validated hb with rfl | ⟨j, g, hj, rfl⟩
      · exact (root_ne _ _ (module_child validated hi) (by simp) owners.symm).elim
      · obtain ⟨pi, hpi, _⟩ := function_at_index functions hi
        obtain ⟨pj, hpj, _⟩ := function_at_index functions hj
        have eqptr : pi = pj := by simpa [p, hpi, hpj, functionPlacement] using owners
        have ij := opChain_index functionChain (by simpa using hpi) (by simpa [eqptr] using hpj)
        rw [ij]
  have block_inj (a b : BlockPath) (ha : ((LLVMFrontend.expand validated).blockAt a).isSome)
      (hb : ((LLVMFrontend.expand validated).blockAt b).isSome) (he : p.block a = p.block b) : a = b := by
    obtain ⟨ba, ha⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨bb, hb⟩ := Option.isSome_iff_exists.mp hb
    obtain ⟨ra, har, hai⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨rb, hbr, hbi⟩ := Option.bind_eq_some_iff.mp hb
    have parents : p.region a.region = p.region b.region := Option.some.inj
      ((blocks _ _ ha).parent.symm.trans ((congrArg (BlockPtr.getParent! · ctx.raw) he).trans (blocks _ _ hb).parent))
    have er := region_inj _ _ (by simp [har]) (by simp [hbr]) parents
    obtain ⟨ar, ai⟩ := a
    obtain ⟨br, bi⟩ := b
    cases er
    cases har.symm.trans hbr
    have chain := (regions _ _ har).blocks
    have ij : ai = bi := blockChain_index (b := p.block ⟨ar, ai⟩) chain
      (by simp [p, (List.getElem?_eq_some_iff.mp hai).1])
      (by simpa [p, (List.getElem?_eq_some_iff.mp hbi).1] using he.symm)
    rw [ij]
  have operation_inj (a b : OpPath) (ha : ((LLVMFrontend.expand validated).at a).isSome)
      (hb : ((LLVMFrontend.expand validated).at b).isSome) (he : p.operation a = p.operation b) : a = b := by
    obtain ⟨oa, ha⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨ob, hb⟩ := Option.isSome_iff_exists.mp hb
    by_cases az : a = []
    · subst a
      by_cases bz : b = []
      · exact bz.symm
      · exact (root_ne _ _ hb bz he).elim
    · by_cases bz : b = []
      · subst b; exact (root_ne _ _ ha az he.symm).elim
      · obtain ⟨ab, ba, ai, hab, hai, ea⟩ := Uniqueness.owning_block ha az
        obtain ⟨bb, bbnode, bi, hbb, hbi, eb⟩ := Uniqueness.owning_block hb bz
        have ca := (blocks _ _ hab).operations
        have cb := (blocks _ _ hbb).operations
        have pa := ca.opParent (op := p.operation a)
          (Array.mem_map.mpr ⟨ai, by simpa using (List.getElem?_eq_some_iff.mp hai).1, congrArg p.operation ea⟩)
        have pb := cb.opParent (op := p.operation b)
          (Array.mem_map.mpr ⟨bi, by simpa using (List.getElem?_eq_some_iff.mp hbi).1, congrArg p.operation eb⟩)
        have parents : p.block ab = p.block bb := Option.some.inj
          (pa.symm.trans ((congrArg (OperationPtr.getParent! · ctx.raw) he).trans pb))
        have be := block_inj _ _ (by simp [hab]) (by simp [hbb]) parents
        cases be
        cases hab.symm.trans hbb
        have ij : ai = bi := opChain_index (op := p.operation a) ca
          (by simp [p, (List.getElem?_eq_some_iff.mp hai).1, ea])
          (by simpa [p, (List.getElem?_eq_some_iff.mp hbi).1, eb] using he.symm)
        rw [← ea, ← eb, ij]
  exact ⟨hd, LLVMFrontend.expand_closed validated, p, rfl,
    ⟨operation_inj, region_inj, block_inj⟩, operations, regions, blocks⟩

#print axioms LowersModule.domain
#print axioms LowersModule_represents

end Veir.SkeletonPrototype.LLVMGraphBridge
