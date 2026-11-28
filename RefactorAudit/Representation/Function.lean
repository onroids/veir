import RefactorAudit.Bridge.Observations
import Experiment.LLVM.Closure

namespace Veir.SkeletonPrototype.LLVMGraphBridge

open LLVMParserProp NameResolutionSketch LLVMLowering LLVMLowering.Unique
open LLVMFrontend (bodyBlock)

/-- The old relation entails precisely the independent source domain. -/
theorem LowersFunction.domain (h : LowersFunction ctx f root) : LLVMSource.FunctionDomain f := by
  obtain ⟨entry, successors, phis⟩ := checkBlocks_accepts_iff.mp h.checkBlocks
  obtain ⟨phiTypes, conditionTypes⟩ := Complete.LowersFunction.typed h
  exact ⟨h.1, entry, successors, phis, phiTypes, conditionTypes⟩

/-- In a supported function, every non-root operation is a leaf at one step. -/
theorem function_path_shape (hd : LLVMSource.FunctionDomain f)
    (hp : (LLVMFrontend.function f).at path = some node) :
    path = [] ∨ ∃ i j source,
      path = [⟨0, i, j⟩] ∧ f.blocks[i]? = some source ∧
      (LLVMFrontend.block f (LLVMFrontend.definitionLocations f) source i).operations[j]? = some node ∧
      node.regions = [] := by
  cases path with
  | nil => exact Or.inl rfl
  | cons step rest =>
    obtain ⟨r, i, j⟩ := step
    cases r with
    | succ r => simp [LLVMFrontend.function, LLVMFrontend.functionOp, Operation.at, Operation.regions] at hp
    | zero =>
      cases hs : f.blocks[i]? with
      | none => simp [LLVMFrontend.function, LLVMFrontend.functionOp, Operation.at, Operation.regions, hs] at hp
      | some source =>
        have hh : ((LLVMFrontend.block f (LLVMFrontend.definitionLocations f) source i).operations[j]?).bind
            (fun child => child.at rest) = some node := by
          simpa [LLVMFrontend.function, LLVMFrontend.functionOp, Operation.at, Operation.regions, hs] using hp
        obtain ⟨child, hc, hr⟩ := Option.bind_eq_some_iff.mp hh
        have leaf := (LLVMFrontend.block_safe hd hs child (List.mem_of_getElem? hc)).1
        cases rest with
        | nil => cases hr; exact Or.inr ⟨i, j, source, rfl, hs, hc, leaf⟩
        | cons step rest => simp [Operation.at, leaf] at hr

theorem function_region_shape (hd : LLVMSource.FunctionDomain f)
    (hr : (LLVMFrontend.function f).regionAt path = some region) : path = ⟨[], 0⟩ := by
  obtain ⟨owner, index⟩ := path
  obtain ⟨node, hp, hr⟩ := Option.bind_eq_some_iff.mp hr
  rcases function_path_shape hd hp with rfl | ⟨_, _, _, _, _, _, leaf⟩
  · cases hp
    cases index with
    | zero => rfl
    | succ => simp [LLVMFrontend.function, LLVMFrontend.functionOp, Operation.regions] at hr
  · simp [leaf] at hr

theorem function_block_shape (hd : LLVMSource.FunctionDomain f)
    (hb : (LLVMFrontend.function f).blockAt path = some block) :
    ∃ source, path = bodyBlock [] path.index ∧ f.blocks[path.index]? = some source ∧
      block = LLVMFrontend.block f (LLVMFrontend.definitionLocations f) source path.index := by
  obtain ⟨region, hr, hb⟩ := Option.bind_eq_some_iff.mp hb
  have he := function_region_shape hd hr
  obtain ⟨rp, i⟩ := path
  cases he
  have hr' : region = ⟨f.blocks.toList.zipIdx.map
      (fun (b, i) => LLVMFrontend.block f (LLVMFrontend.definitionLocations f) b i)⟩ := by
    simpa [LLVMFrontend.function, LLVMFrontend.functionOp, Operation.regionAt, Operation.at, Operation.regions]
      using hr.symm
  subst region
  cases hs : f.blocks[i]? with
  | none => simp [hs] at hb
  | some source => exact ⟨source, rfl, rfl, by simpa [hs] using hb.symm⟩

theorem opChain_index {ctx : IRContext OpCode} {b : BlockPtr} {xs : Array OperationPtr} {i j : Nat}
    (h : b.OpChain ctx xs) (hi : xs[i]? = some op) (hj : xs[j]? = some op) : i = j := by
  obtain ⟨hi, ei⟩ := Array.getElem?_eq_some_iff.mp hi
  obtain ⟨hj, ej⟩ := Array.getElem?_eq_some_iff.mp hj
  exact Classical.byContradiction fun hn => BlockPtr.OpChain_array_injective h i j hi hj hn (ei.trans ej.symm)

theorem blockChain_index {ctx : IRContext OpCode} {r : RegionPtr} {xs : Array BlockPtr} {i j : Nat}
    (h : r.BlockChain ctx xs) (hi : xs[i]? = some b) (hj : xs[j]? = some b) : i = j := by
  obtain ⟨hi, ei⟩ := Array.getElem?_eq_some_iff.mp hi
  obtain ⟨hj, ej⟩ := Array.getElem?_eq_some_iff.mp hj
  exact Classical.byContradiction fun hn => RegionPtr.BlockChain_array_injective h i j hi hj hn (ei.trans ej.symm)

/-- Fixed depth excludes ancestor aliases; parent links and chain indices exclude siblings. -/
theorem functionPlacement_injective (h : LowersFunction ctx f root) :
    (functionPlacement ctx root).InjectiveOn (LLVMFrontend.function f) := by
  obtain ⟨values, view⟩ := h.view
  have hd := LowersFunction.domain h
  obtain ⟨ops, regions, blocks⟩ := LowersFunction_observations h
  let p := functionPlacement ctx root
  have block_inj (a b : BlockPath) (ha : ((LLVMFrontend.function f).blockAt a).isSome)
      (hb : ((LLVMFrontend.function f).blockAt b).isSome) (he : p.block a = p.block b) : a = b := by
    obtain ⟨ba, ha⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨bb, hb⟩ := Option.isSome_iff_exists.mp hb
    obtain ⟨sa, ea, hsa, _⟩ := function_block_shape hd ha
    obtain ⟨sb, eb, hsb, _⟩ := function_block_shape hd hb
    have read (i : Nat) (source : ResolvedBlock) (hs : f.blocks[i]? = some source) :
        (bodyOf ctx root).toArray[i]? = some (p.block (bodyBlock [] i)) := by
      have hi : i < (bodyOf ctx root).length := by rw [view.size]; exact (Array.getElem?_eq_some_iff.mp hs).1
      simp [p, functionPlacement, bodyBlock, List.getElem?_eq_getElem hi, List.getElem!_eq_getElem?_getD]
    have hi := blockChain_index view.chain (read a.index sa hsa)
      (by simpa only [← ea, ← eb, he] using read b.index sb hsb)
    rw [ea, eb, hi]
  refine ⟨?_, ?_, block_inj⟩
  · intro a b ha hb he
    obtain ⟨oa, ha⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨ob, hb⟩ := Option.isSome_iff_exists.mp hb
    have root_ne (path node) (hp : (LLVMFrontend.function f).at path = some node)
        (leaf : node.regions = []) : p.operation [] ≠ p.operation path := by
      intro he
      have hr := (ops [] _ rfl).regions
      have hl := (ops path node hp).regions
      rw [show (functionPlacement ctx root).operation [] = (functionPlacement ctx root).operation path from he,
        hl] at hr
      rw [leaf] at hr
      simp [LLVMFrontend.function, LLVMFrontend.functionOp, Operation.regions] at hr
    rcases function_path_shape hd ha with rfl | ⟨ia, ja, sa, rfl, hsa, hoa, leafA⟩
    · rcases function_path_shape hd hb with rfl | ⟨ib, jb, sb, rfl, hsb, hob, leafB⟩
      · rfl
      · exact (root_ne _ _ hb leafB he).elim
    · rcases function_path_shape hd hb with rfl | ⟨ib, jb, sb, rfl, hsb, hob, leafB⟩
      · exact (root_ne _ _ ha leafA he.symm).elim
      · have ba := LLVMFrontend.function_block f hsa
        have bb := LLVMFrontend.function_block f hsb
        have ca := (blocks _ _ ba).operations
        have cb := (blocks _ _ bb).operations
        have parentA := ca.opParent (op := p.operation [⟨0, ia, ja⟩])
          (Array.mem_map.mpr ⟨ja, by simpa using (List.getElem?_eq_some_iff.mp hoa).1, rfl⟩)
        have parentB := cb.opParent (op := p.operation [⟨0, ib, jb⟩])
          (Array.mem_map.mpr ⟨jb, by simpa using (List.getElem?_eq_some_iff.mp hob).1, rfl⟩)
        have be : p.block (bodyBlock [] ia) = p.block (bodyBlock [] ib) := by
          apply Option.some.inj
          exact parentA.symm.trans ((congrArg (OperationPtr.getParent! · ctx.raw) he).trans parentB)
        have bi := block_inj _ _ (by simp [ba]) (by simp [bb]) be
        have ii : ia = ib := congrArg BlockPath.index bi
        subst ib
        cases hsa.symm.trans hsb
        have jj : ja = jb := opChain_index (op := p.operation [⟨0, ia, ja⟩]) ca
          (by simp [p, BlockPath.child, bodyBlock, (List.getElem?_eq_some_iff.mp hoa).1])
          (by simpa [p, BlockPath.child, bodyBlock, (List.getElem?_eq_some_iff.mp hob).1] using he.symm)
        rw [jj]
  · intro a b ha hb _
    obtain ⟨ra, ha⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨rb, hb⟩ := Option.isSome_iff_exists.mp hb
    exact (function_region_shape hd ha).trans (function_region_shape hd hb).symm

theorem LowersFunction_represents (h : LowersFunction ctx f root) :
    Represents ctx root (LLVMFrontend.function f) := by
  obtain ⟨ops, regions, blocks⟩ := LowersFunction_observations h
  exact ⟨LLVMFrontend.function_closed (LowersFunction.domain h), functionPlacement ctx root, rfl,
    functionPlacement_injective h, ops, regions, blocks⟩

#print axioms LowersFunction.domain
#print axioms functionPlacement_injective
#print axioms LowersFunction_represents

end Veir.SkeletonPrototype.LLVMGraphBridge
