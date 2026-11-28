import RefactorAudit.Bridge.FunctionIdentity
import Experiment.LLVM.Tiles

namespace Veir.SkeletonPrototype.LLVMGraphBridge

open LLVMParserProp NameResolutionSketch LLVMLowering LLVMLowering.Unique
open LLVMFrontend (Op bodyBlock literalOps literalOpCount operandReference instructionOps)

/-- Ordered reads of an existing block chain, restricted to a tile. -/
private def Reads (p : Placement) (b : BlockPath) (start : Nat) (ops : List OperationPtr) : Prop :=
  ∀ i op, ops[i]? = some op → p.operation (b.child (start + i)) = op

private theorem Reads.left (h : Reads p b start (xs ++ ys)) : Reads p b start xs := by
  intro i op hi
  exact h i op ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1).trans hi)

private theorem Reads.right (h : Reads p b start (xs ++ ys)) : Reads p b (start + xs.length) ys := by
  intro i op hi
  have hh := h (xs.length + i) op (by rw [List.getElem?_append_right (by omega)]; simpa using hi)
  simpa only [Nat.add_assoc] using hh

/-- Only a local abbreviation for the actual observation obligations, not a new witness record. -/
private def Observes (ctx : WfIRContext OpCode) (p : Placement) (b : BlockPath)
    (start : Nat) (ops : List Op) : Prop :=
  ∀ i op, ops[i]? = some op → op.regions = [] ∧ OperationRealizes ctx p (b.child (start + i)) op

private theorem Observes.append (hx : Observes ctx p b start xs)
    (hy : Observes ctx p b (start + xs.length) ys) : Observes ctx p b start (xs ++ ys) := by
  intro i op hi
  by_cases hlt : i < xs.length
  · exact hx i op (by simpa only [List.getElem?_append_left hlt] using hi)
  · have hh := hy (i - xs.length) op (by rw [List.getElem?_append_right (by omega)] at hi; exact hi)
    simpa only [Nat.add_assoc, Nat.add_sub_cancel' (by omega : xs.length ≤ i)] using hh

private theorem observes_singleton (h : OperationRealizes ctx p (b.child start) op) (leaf : op.regions = []) :
    Observes ctx p b start [op] := by
  intro i node hi
  cases i with
  | zero => cases hi; exact ⟨leaf, by simpa using h⟩
  | succ => simp at hi

private theorem matches_properties {code : Llvm} {props : propertiesOf code}
    (h : MatchesOp ctx op code ts vs rs props attrs ss) :
    op.getProperties! ctx.raw (ofDialect OpCode code) = HasDialect.ofDialectProperties OpCode code props := by
  have ht := h.opcode_eq
  have hp := h.properties_eq
  unfold OperationPtr.getOpType! at ht
  unfold OperationPtr.getProperties! at *
  simp only [ofDialect_hasDialectRefl, ht, dite_true] at hp ⊢
  exact (congrArg (HasDialect.ofDialectProperties OpCode code) hp).symm.trans
    (HasDialect.ofDialectProperties_toDialectProperties ..) |>.symm

private theorem leaf_observation {code : Llvm} {props : propertiesOf code}
    (h : MatchesOp ctx op code ts vs #[] props .empty ss)
    (hp : p.operation path = op) (hv : refs.map p.value = vs) (hs : successors.map p.block = ss) :
    OperationRealizes ctx p path (LLVMFrontend.leaf code props ts refs successors) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hp, LLVMFrontend.leaf, Operation.label, Operation.regions] using h.inBounds
  · simpa [hp, LLVMFrontend.leaf, Operation.label, Operation.regions] using h.opcode_eq
  · simpa only [hp, LLVMFrontend.leaf, Operation.label] using matches_properties h
  · simpa [hp, LLVMFrontend.leaf, Operation.label, Operation.regions] using h.attributes_eq
  · simpa [hp, LLVMFrontend.leaf, Operation.label, Operation.regions] using h.resultTypes_eq
  · simpa only [hp, LLVMFrontend.leaf, Operation.label, hv] using h.operands_eq
  · simpa only [hp, LLVMFrontend.leaf, Operation.label, hs] using h.successors_eq
  · simpa [hp, LLVMFrontend.leaf, Operation.label, Operation.regions] using h.regions_eq

variable {ctx : WfIRContext OpCode} {f : ResolvedFunction} {root : OperationPtr} {values : ValueMap}

private theorem operand_observation (h : FuncView ctx f root values)
    (valid : ValidResolvedValue f.header.params.length (numInsts f) value)
    (tile : OperandTile ctx values ty value ptr cs)
    (reads : Reads (functionPlacement ctx root) b start cs) :
    ptr = (functionPlacement ctx root).value (operandReference (LLVMFrontend.definitionLocations f) b start value) ∧
    (literalOps ty value).size = cs.length ∧
    Observes ctx (functionPlacement ctx root) b start (literalOps ty value).toList := by
  cases value with
  | ref id =>
    obtain ⟨hv, rfl⟩ := tile
    refine ⟨(value_identity_iff h valid).mp hv |>.symm, rfl, ?_⟩
    intro i op hi; simp [literalOps] at hi
  | intConst n =>
    cases ty with
    | int w =>
      obtain ⟨op, rfl, rfl, hm⟩ := tile
      have hp : (functionPlacement ctx root).operation (b.child start) = op := by simpa using reads 0 op rfl
      refine ⟨by simp [operandReference, Placement.value, hp, OperationPtr.getResult], rfl, ?_⟩
      apply observes_singleton ?_ rfl
      exact leaf_observation hm hp (by simp) (by simp)

private theorem instruction_observation (h : FuncView ctx f root values)
    (valid : ValidResolvedInst f.header.params.length (numInsts f) f.blocks.size inst)
    (tile : LowersResolvedInstTile ctx values (inst, instId) ptrs)
    (reads : Reads (functionPlacement ctx root) b start ptrs) :
    (instructionOps (LLVMFrontend.definitionLocations f) b start inst).length = ptrs.length ∧
    Observes ctx (functionPlacement ctx root) b start (instructionOps (LLVMFrontend.definitionLocations f) b start inst) := by
  cases inst with
  | phi ty incoming =>
    cases tile
    exact ⟨rfl, by intro i op hi; simp [instructionOps] at hi⟩
  | bin binary => cases binary with
    | bin code ty lhs rhs =>
      obtain ⟨l, r, lc, rc, op, rfl, hl, hr, _, hm⟩ := tile
      obtain ⟨vl, nl, ol⟩ := operand_observation h valid.1 hl reads.left.left
      obtain ⟨vr, nr, obsR⟩ := operand_observation h valid.2 hr reads.left.right
      have hleft : lc.length = literalOpCount lhs := operandTile_count hl
      have hright : rc.length = literalOpCount rhs := operandTile_count hr
      have hop : (functionPlacement ctx root).operation (b.child (start + lc.length + rc.length)) = op := by
        simpa [Nat.add_assoc] using reads.right 0 op rfl
      rw [hleft] at vr
      refine ⟨by simp [instructionOps, LLVMFrontend.literalOps_size, hleft, hright], ?_⟩
      apply Observes.append
      · apply Observes.append ol
        simpa only [Array.length_toList, nl] using obsR
      · apply observes_singleton ?_ (by cases code <;> rfl)
        cases code <;> refine leaf_observation hm ?_ ?_ (by simp)
        all_goals first
          | simpa only [Array.length_toList, List.length_append, nl, nr, Nat.add_assoc] using hop
          | simp [← vl, ← vr]

private theorem view_lowers (h : FuncView ctx f root values) (valid : ValidResolvedFunction f) :
    LowersFunction ctx f root := by
  obtain ⟨entry, body⟩ := h.body
  exact ⟨valid, regOf ctx root, (bodyOf ctx root).toArray, entry, values,
    h.operation, h.chain, body.size, body.entryEq, body.entrySpec, body.blocks⟩

private theorem select_inputs_eq : LLVMSource.selectPhiInputs = LLVMLowering.selectPhiInputs := by
  funext src insts
  induction insts with
  | nil => rfl
  | cons inst rest ih => cases inst <;> simp only [LLVMSource.selectPhiInputs, LLVMLowering.selectPhiInputs, ih]

private theorem edge_selection (h : FuncView ctx f root values) (valid : ValidResolvedFunction f)
    (edge : LowersEdge ctx f ((bodyOf ctx root)[·]?) values src dst target args) :
    InputTiles ctx values (LLVMFrontend.edgeInputs f src dst) args ∧
    (∀ input ∈ LLVMFrontend.edgeInputs f src dst,
      ValidResolvedValue f.header.params.length (numInsts f) input.2) ∧
    (functionPlacement ctx root).block (bodyBlock [] dst) = target := by
  have checked := (view_lowers h valid).checkBlocks
  obtain ⟨source, inputs, hs, hi, ht⟩ := phiArgs_source edge (fun source ty incoming hs hm =>
    checkedPhiAgree checked hs hm)
  have he : LLVMFrontend.edgeInputs f src dst = inputs := by
    simp [LLVMFrontend.edgeInputs, select_inputs_eq, hs, hi]
  refine ⟨he ▸ ht, ?_, placement_block edge.2.1⟩
  rw [he]
  intro input hm
  obtain ⟨incoming, hin, hv⟩ := Complete.selectPhiInputs_mem hi hm
  exact ((valid source (Complete.mem_of_get hs)).1 _ hin _ hv).2

private theorem inputs_observation (h : FuncView ctx f root values)
    (valid : ∀ input ∈ inputs, ValidResolvedValue f.header.params.length (numInsts f) input.2)
    (tiles : InputTiles ctx values inputs args)
    (reads : Reads (functionPlacement ctx root) b start (argOps args)) :
    ((LLVMFrontend.operands (LLVMFrontend.definitionLocations f) b inputs start).2.1.map
      (functionPlacement ctx root).value) = args.map Prod.fst ∧
    (LLVMFrontend.operands (LLVMFrontend.definitionLocations f) b inputs start).2.2.length = (argOps args).length ∧
    Observes ctx (functionPlacement ctx root) b start
      (LLVMFrontend.operands (LLVMFrontend.definitionLocations f) b inputs start).2.2 := by
  induction tiles generalizing start with
  | nil => exact ⟨rfl, rfl, by intro i op hi; simp [LLVMFrontend.operands] at hi⟩
  | @cons input arg rest args ht hts ih =>
    obtain ⟨ty, value⟩ := input
    obtain ⟨ptr, cs⟩ := arg
    obtain ⟨hv, hn, ho⟩ := operand_observation h (valid _ List.mem_cons_self) ht reads.left
    have count := operandTile_count ht
    obtain ⟨hvs, hns, hos⟩ := ih (fun input hi => valid input (List.mem_cons_of_mem _ hi)) reads.right
    refine ⟨?_, ?_, ?_⟩
    · simpa [LLVMFrontend.operands, count, ← hv] using congrArg (List.cons ptr) hvs
    · simpa [LLVMFrontend.operands, argOps, Array.length_toList, hn, count] using congrArg (cs.length + ·) hns
    · apply Observes.append ho
      simpa only [Array.length_toList, hn, count] using hos

private theorem terminator_observation (h : FuncView ctx f root values)
    (valid : ValidResolvedFunction f)
    (vt : ValidResolvedTerminator f.header.params.length (numInsts f) f.blocks.size term)
    (tile : LowersTerminatorTile ctx f ((bodyOf ctx root)[·]?) values src term ptrs)
    (reads : Reads (functionPlacement ctx root) (bodyBlock [] src) start ptrs) :
    (LLVMFrontend.terminatorOps f (LLVMFrontend.definitionLocations f) src start term).length = ptrs.length ∧
    Observes ctx (functionPlacement ctx root) (bodyBlock [] src) start
      (LLVMFrontend.terminatorOps f (LLVMFrontend.definitionLocations f) src start term) := by
  cases term with
  | ret value =>
    obtain ⟨ptr, cs, op, ht, hm, rfl⟩ := tile
    obtain ⟨hv, hn, ho⟩ := operand_observation h vt ht reads.left
    refine ⟨by simp [LLVMFrontend.terminatorOps, hn], ho.append ?_⟩
    apply observes_singleton ?_ rfl
    refine leaf_observation hm ?_ (by simp [← hv]) (by simp)
    simpa only [Array.length_toList, hn, Nat.add_zero] using reads.right 0 op rfl
  | br dst =>
    obtain ⟨target, args, op, edge, hm, rfl⟩ := tile
    obtain ⟨tiles, vinputs, hb⟩ := edge_selection h valid edge
    obtain ⟨hv, hn, ho⟩ := inputs_observation h vinputs tiles reads.left
    refine ⟨by simp [LLVMFrontend.terminatorOps, hn], ho.append ?_⟩
    apply observes_singleton ?_ rfl
    refine leaf_observation hm ?_ ?_ (by simp [hb])
    · simpa only [hn, Nat.add_zero] using reads.right 0 op rfl
    · simpa [argPtrs, ← List.map_toArray] using congrArg List.toArray hv
  | condBr condition yes no =>
    obtain ⟨ptr, cs, y, n, ys, ns, op, ht, _, ey, en, hm, rfl⟩ := tile
    obtain ⟨vc, nc, oc⟩ := operand_observation h vt.1 ht reads.left.left.left
    obtain ⟨ty, vy, byes⟩ := edge_selection h valid ey
    obtain ⟨tn, vn, bno⟩ := edge_selection h valid en
    obtain ⟨ry, ny, oy⟩ := inputs_observation h vy ty reads.left.left.right
    obtain ⟨rn, nn, on⟩ := inputs_observation h vn tn
      (show Reads _ _ (start + cs.length + (argOps ys).length) (argOps ns) from
        by simpa [List.length_append, Nat.add_assoc] using reads.left.right)
    simp only [Nat.add_assoc] at rn nn on
    have count := operandTile_count ht
    have cursor : (LLVMFrontend.operands (LLVMFrontend.definitionLocations f) (bodyBlock [] src)
        (LLVMFrontend.edgeInputs f src yes) (start + cs.length)).1 =
        start + cs.length + (argOps ys).length := by rw [LLVMFrontend.operands_finish, ny]
    have ly := congrArg List.length ry
    have ln := congrArg List.length rn
    simp only [List.length_map] at ly ln
    simp only [LLVMFrontend.terminatorOps, ← count, cursor, Nat.add_assoc]
    refine ⟨by simp [nc, ny, nn, List.length_append], ?_⟩
    apply Observes.append
    · apply Observes.append
      · exact oc.append (by simpa only [Array.length_toList, nc] using oy)
      · simpa only [Array.length_toList, List.length_append, nc, ny, Nat.add_assoc] using on
    · apply observes_singleton ?_ rfl
      simp only [ly, ln]
      refine leaf_observation hm ?_ ?_ (by simp [byes, bno])
      · simpa only [List.length_append, Array.length_toList, nc, ny, nn, Nat.add_assoc, Nat.add_zero]
          using reads.right 0 op rfl
      · simp [argPtrs, ← vc, ry, rn]

private theorem instructions_observation (h : FuncView ctx f root values)
    (valid : ∀ inst ∈ insts, ValidResolvedInst f.header.params.length (numInsts f) f.blocks.size inst)
    (tiles : ResolvesList (LowersResolvedInstTile ctx values) (insts.zipIdx offset) ptrTiles)
    (reads : Reads (functionPlacement ctx root) b start ptrTiles.flatten) :
    (LLVMFrontend.instructions (LLVMFrontend.definitionLocations f) b insts start).2.length = ptrTiles.flatten.length ∧
    Observes ctx (functionPlacement ctx root) b start
      (LLVMFrontend.instructions (LLVMFrontend.definitionLocations f) b insts start).2 := by
  induction insts generalizing offset start ptrTiles with
  | nil => cases tiles; exact ⟨rfl, by intro i op hi; simp [LLVMFrontend.instructions] at hi⟩
  | cons inst rest ih =>
    simp only [List.zipIdx_cons] at tiles
    cases tiles with
    | cons ht hrest =>
      obtain ⟨nh, oh⟩ := instruction_observation h (valid _ List.mem_cons_self) ht reads.left
      have width := nh.symm.trans (LLVMFrontend.instructionOps_length _ _ _ _)
      obtain ⟨nt, ot⟩ := ih (fun inst hi => valid inst (List.mem_cons_of_mem _ hi)) hrest reads.right
      refine ⟨?_, ?_⟩
      · simpa [LLVMFrontend.instructions, ← width, nh] using nt
      · apply Observes.append oh
        simpa only [nh, width] using ot


private theorem indexed_reads {xs : List α} {read : Nat → α}
    (h : ∀ i x, xs[i]? = some x → read i = x) :
    (List.range xs.length).toArray.map read = xs.toArray := by
  apply Array.ext
  · simp
  · intro i hi hj
    simpa using h i xs[i] (List.getElem?_eq_getElem (by simpa using hj))

private theorem lower_type_eq : LLVMSource.lowerType = LLVMLowering.lowerType := rfl

private theorem block_observations (h : FuncView ctx f root values) (valid : ValidResolvedFunction f)
    (hs : f.blocks[i]? = some source) (hb : (bodyOf ctx root)[i]? = some dst) :
    BlockRealizes ctx (functionPlacement ctx root) (bodyBlock [] i)
      (LLVMFrontend.block f (LLVMFrontend.definitionLocations f) source i) ∧
    Observes ctx (functionPlacement ctx root) (bodyBlock [] i) 0
      (LLVMFrontend.block f (LLVMFrontend.definitionLocations f) source i).operations := by
  obtain ⟨source', hs', code, chain⟩ := h.code hb
  cases hs.symm.trans hs'
  obtain ⟨tiles, term, ht, hterm, hops⟩ := code
  have reads : Reads (functionPlacement ctx root) (bodyBlock [] i) 0 (tiles.flatten ++ term) := by
    intro j op ho
    simpa using placement_operation hb (by simpa only [hops] using ho)
  have vs := valid source (Complete.mem_of_get hs)
  obtain ⟨ni, oi⟩ := instructions_observation h vs.1 ht reads.left
  obtain ⟨nt, ot⟩ := terminator_observation h valid vs.2 hterm reads.right
  simp only [Nat.zero_add] at nt ot
  have cursor : (LLVMFrontend.instructions (LLVMFrontend.definitionLocations f) (bodyBlock [] i)
      source.insts 0).1 = tiles.flatten.length := by rw [LLVMFrontend.instructions_end, ni]; simp
  have length : (LLVMFrontend.block f (LLVMFrontend.definitionLocations f) source i).operations.length =
      (opsOf ctx dst).length := by simp only [LLVMFrontend.block, cursor, List.length_append, hops, ni, nt]
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [placement_block hb] using chain.blockInBounds
    · rw [placement_block hb]
      exact h.chain.opParent (by simpa using List.mem_of_getElem? hb)
    · simp only [placement_block hb, LLVMFrontend.block]
      by_cases hi : i = 0
      · subst i; simpa [lower_type_eq] using h.entryTypes hb
      · have types := h.blockTypes hi hb hs
        have dropIndex : ((source.insts.zipIdx (blockOffset f i)).filterMap
            (·.1.phiType.map LLVMLowering.lowerType)) =
            source.insts.filterMap (fun inst => inst.phiType.map LLVMSource.lowerType) := by
          change List.filterMap ((fun inst : ResolvedInst => inst.phiType.map LLVMLowering.lowerType) ∘ Prod.fst) _ = _
          rw [← List.filterMap_map]
          simp only [List.zipIdx_map_fst]
          rfl
        simpa [dropIndex, hi] using types
    · have positions : (List.range (opsOf ctx dst).length).toArray.map
          (fun j => (functionPlacement ctx root).operation ((bodyBlock [] i).child j)) =
          (opsOf ctx dst).toArray := indexed_reads (fun j op hj => placement_operation hb hj)
      simpa only [placement_block hb, length, positions] using chain
  · simpa only [LLVMFrontend.block, cursor, ni, Nat.zero_add] using
      oi.append (by simpa only [ni, Nat.zero_add] using ot)

private theorem root_observation (h : FuncView ctx f root values) :
    OperationRealizes ctx (functionPlacement ctx root) [] (LLVMFrontend.function f) := by
  refine ⟨h.operation.inBounds, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.operation.opcode_eq
  · exact matches_properties h.operation
  · exact h.operation.attributes_eq
  · exact h.operation.resultTypes_eq
  · simpa [LLVMFrontend.function, LLVMFrontend.functionOp, Operation.label, functionPlacement] using h.operation.operands_eq
  · simpa [LLVMFrontend.function, LLVMFrontend.functionOp, Operation.label, functionPlacement] using h.operation.successors_eq
  · simpa [LLVMFrontend.function, LLVMFrontend.functionOp, Operation.regions, functionPlacement]
      using h.operation.regions_eq


private theorem source_block_pointer {i : Nat} {source : ResolvedBlock} (h : FuncView ctx f root values) (hs : f.blocks[i]? = some source) :
    ∃ dst, (bodyOf ctx root)[i]? = some dst := by
  have hi : i < (bodyOf ctx root).length := by
    rw [h.size]
    exact (Array.getElem?_eq_some_iff.mp hs).1
  exact ⟨_, List.getElem?_eq_getElem hi⟩

/-- A function consists of its root and the leaf instructions in its blocks. -/
private theorem function_nodes (h : FuncView ctx f root values) (valid : ValidResolvedFunction f)
    (hp : (LLVMFrontend.function f).at path = some node) :
    OperationRealizes ctx (functionPlacement ctx root) path node ∧
      (path ≠ [] → node.regions = []) := by
  cases path with
  | nil => cases hp; exact ⟨root_observation h, by simp⟩
  | cons step rest =>
    obtain ⟨r, i, j⟩ := step
    cases r with
    | succ r => simp [LLVMFrontend.function, LLVMFrontend.functionOp, Operation.at, Operation.regions] at hp
    | zero =>
      cases hs : f.blocks[i]? with
      | none => simp [LLVMFrontend.function, LLVMFrontend.functionOp, Operation.at, Operation.regions, hs] at hp
      | some source =>
        have hp' : ((LLVMFrontend.block f (LLVMFrontend.definitionLocations f) source i).operations[j]?).bind
            (fun child => child.at rest) = some node := by
          simpa [LLVMFrontend.function, LLVMFrontend.functionOp, Operation.at, Operation.regions, hs] using hp
        obtain ⟨child, hc, hr⟩ := Option.bind_eq_some_iff.mp hp'
        obtain ⟨dst, hb⟩ := source_block_pointer h hs
        obtain ⟨_, obs⟩ := block_observations h valid hs hb
        obtain ⟨leaf, fields⟩ := obs j child hc
        cases rest with
        | nil => cases hr; exact ⟨by simpa [bodyBlock, BlockPath.child] using fields, fun _ => leaf⟩
        | cons step rest => simp [Operation.at, leaf] at hr

private theorem function_region_shape (h : FuncView ctx f root values) (valid : ValidResolvedFunction f)
    (hr : (LLVMFrontend.function f).regionAt path = some region) :
    path = ⟨[], 0⟩ ∧ region = ⟨f.blocks.toList.zipIdx.map
      (fun (b, i) => LLVMFrontend.block f (LLVMFrontend.definitionLocations f) b i)⟩ := by
  obtain ⟨owner, index⟩ := path
  unfold Operation.regionAt at hr
  obtain ⟨op, ho, hr⟩ := Option.bind_eq_some_iff.mp hr
  cases owner with
  | nil =>
    cases ho
    cases index with
    | zero => cases hr; exact ⟨rfl, rfl⟩
    | succ => simp [LLVMFrontend.function, LLVMFrontend.functionOp, Operation.regions] at hr
  | cons step rest =>
    have leaf := (function_nodes h valid ho).2 (by simp)
    simp [leaf] at hr

private theorem root_region_observation (h : FuncView ctx f root values) :
    RegionRealizes ctx (functionPlacement ctx root) ⟨[], 0⟩
      ⟨f.blocks.toList.zipIdx.map (fun (b, i) => LLVMFrontend.block f (LLVMFrontend.definitionLocations f) b i)⟩ := by
  have positions : (List.range f.blocks.size).toArray.map (fun j => (bodyOf ctx root)[j]!) =
      (bodyOf ctx root).toArray := by
    rw [← h.size]
    exact indexed_reads (fun _ _ hj => List.getElem!_of_getElem? hj)
  refine ⟨h.chain.inBounds, h.operation.singletonRegion_parent h.chain.inBounds, ?_⟩
  simpa only [List.length_map, List.length_zipIdx, Array.length_toList, functionPlacement, positions] using h.chain

/-- Every operation, region and block field is derived from the old relation's
actual tiles and complete chains. The root may remain embedded in a larger graph. -/
theorem function_observations (h : FuncView ctx f root values) (valid : ValidResolvedFunction f) :
    (∀ path node, (LLVMFrontend.function f).at path = some node →
      OperationRealizes ctx (functionPlacement ctx root) path node) ∧
    (∀ path region, (LLVMFrontend.function f).regionAt path = some region →
      RegionRealizes ctx (functionPlacement ctx root) path region) ∧
    (∀ path block, (LLVMFrontend.function f).blockAt path = some block →
      BlockRealizes ctx (functionPlacement ctx root) path block) := by
  refine ⟨fun _ _ hp => (function_nodes h valid hp).1, ?_, ?_⟩
  · intro path region hr
    obtain ⟨rfl, rfl⟩ := function_region_shape h valid hr
    exact root_region_observation h
  · rintro ⟨path, i⟩ block hb
    unfold Operation.blockAt at hb
    obtain ⟨region, hr, hb⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨rfl, rfl⟩ := function_region_shape h valid hr
    cases hs : f.blocks[i]? with
    | none => simp [hs] at hb
    | some source =>
      have he : block = LLVMFrontend.block f (LLVMFrontend.definitionLocations f) source i := by
        simpa [List.getElem?_map, List.getElem?_zipIdx, hs] using hb.symm
      subst block
      obtain ⟨dst, hd⟩ := source_block_pointer h hs
      exact (block_observations h valid hs hd).1

theorem LowersFunction_observations (h : LowersFunction ctx f root) :
    (∀ path node, (LLVMFrontend.function f).at path = some node →
      OperationRealizes ctx (functionPlacement ctx root) path node) ∧
    (∀ path region, (LLVMFrontend.function f).regionAt path = some region →
      RegionRealizes ctx (functionPlacement ctx root) path region) ∧
    (∀ path block, (LLVMFrontend.function f).blockAt path = some block →
      BlockRealizes ctx (functionPlacement ctx root) path block) := by
  obtain ⟨values, view⟩ := h.view
  exact function_observations view h.1

#print axioms function_observations
#print axioms LowersFunction_observations

end Veir.SkeletonPrototype.LLVMGraphBridge
