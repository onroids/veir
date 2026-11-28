import Veir.Parser.LLVM.Readback.Observations

namespace Veir.LLVMReadback
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend Skeleton

theorem filterMap_congr_of_mem {xs : List α} {F G : α → Option β}
    (h : ∀ x ∈ xs, F x = G x) : xs.filterMap F = xs.filterMap G := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.filterMap_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem placedOps_results {raw : IRContext OpCode} (p : Placement) (b : BlockPath) (ops : List Op)
    (codes : ∀ i op, ops[i]? = some op → (p.operation (b.child i)).getOpType! raw = op.label.code) :
    (placedOps p b ops).filterMap (binResult raw) = (scanResults b ops 0).map p.value := by
  rw [placedOps, scanResults, List.filterMap_map, List.map_filterMap]
  apply filterMap_congr_of_mem
  rintro ⟨op, i⟩ hi
  have code := codes i op (List.mk_mem_zipIdx_iff_getElem?.mp hi)
  simp only [Function.comp_def, binResult, code, Option.map_map]
  cases reverseBinOp op.label.code <;> rfl

theorem arguments_of_types {raw : IRContext OpCode} (h : b.getArgumentTypes! raw = args) :
    (b.getArguments! raw).toList = (List.range args.size).map (fun i => ValuePtr.blockArgument ⟨b, i⟩) := by
  simp only [BlockPtr.getArguments!, Array.toList_map, Array.toList_range, BlockPtr.getArgument]
  rw [← BlockPtr.getArgumentTypes!.size_eq_getNumArguments!, h]

theorem blockDefinitions_prefixed (pre : OpPath) (b : BlockPath) (insts : List ResolvedInst) (arg next : Nat) :
    (blockDefinitions b insts arg next).map (ValueRef.prefixed pre) =
      blockDefinitions (b.prefixed pre) insts arg next := by
  induction insts generalizing arg next with
  | nil => rfl
  | cons inst rest ih => cases inst <;>
      simp [blockDefinitions, ValueRef.prefixed, BlockPath.prefixed_child, ih]

variable {ctx : WfIRContext OpCode} {p : Placement} {whole : Op} {pre : OpPath} {f : ResolvedFunction}
  (hr : p.Realizes ctx whole) (he : whole.at pre = some (rebase pre (function f)))
include hr he

theorem function_bin_results (hb : f.blocks[i]? = some source) :
    (placedOps p (bodyBlock pre i) (block f (definitionLocations f) source i).operations).filterMap (binResult ctx.raw) =
      (scanResults (bodyBlock pre i) (block f (definitionLocations f) source i).operations 0).map p.value := by
  apply placedOps_results
  intro j op ho
  have code := (function_operation hr he hb ho).code
  cases op
  simpa only [rebase_mk, Skeleton.Operation.label] using code

theorem function_block_ne_entry (hd : FunctionDomain f) (hb : f.blocks[i]? = some source) (hi : i ≠ 0) :
    p.block (bodyBlock pre i) ≠ p.block (bodyBlock pre 0) := by
  have ib := (Array.getElem?_eq_some_iff.mp hb).1
  obtain ⟨entry, hent, _⟩ := hd.entry
  have zero := (Array.getElem?_eq_some_iff.mp hent).1
  intro same
  apply RegionPtr.BlockChain_array_injective (function_region_chain hr he) i 0
    (by simpa [functionBlocks] using ib) (by simpa [functionBlocks] using zero) hi
  simpa [functionBlocks, ib, zero] using same

theorem blockDefs_source (hd : FunctionDomain f) (hb : f.blocks[i]? = some source) :
    blockDefs ctx.raw (p.block (bodyBlock pre 0))
      (p.block (bodyBlock pre i), placedOps p (bodyBlock pre i) (block f (definitionLocations f) source i).operations) =
    (blockDefinitions (bodyBlock [] i) source.insts 0 0).map (fun v => p.value (v.prefixed pre)) := by
  have ordered := (hd.phis source i (List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using hb))).1
  have args : (if p.block (bodyBlock pre i) = p.block (bodyBlock pre 0) then []
      else ((p.block (bodyBlock pre i)).getArguments! ctx.raw).toList) =
      ((List.range (phiArguments source.insts).length).map (ValueRef.argument (bodyBlock pre i))).map p.value := by
    by_cases hi : i = 0
    · subst i
      obtain ⟨entry, hent, hno⟩ := hd.entry
      cases hb.symm.trans hent
      have noPhi : phiArguments source.insts = [] := List.filterMap_eq_nil_iff.mpr fun i hi => by simp [hno i hi]
      simp [noPhi]
    · simp only [function_block_ne_entry hr he hd hb hi, ↓reduceIte]
      rw [arguments_of_types (function_block_observation hr he hb).arguments]
      simp [block, hi, phiArguments, List.map_map, Placement.value]
  have scan := scanResults_instructions ordered (definitionLocations f) (bodyBlock pre i) (bodyBlock [] i) 0 0
  have numbered : blockDefs ctx.raw (p.block (bodyBlock pre 0))
      (p.block (bodyBlock pre i), placedOps p (bodyBlock pre i) (block f (definitionLocations f) source i).operations) =
      (blockDefinitions (bodyBlock pre i) source.insts 0 0).map p.value := by
    rw [blockDefs, args, function_bin_results hr he hb]
    simp only [block, scanResults_append, scanResults_terminator, List.append_nil]
    rw [← List.map_append]
    exact congrArg (List.map p.value) (by simpa only [← List.range_eq_range'] using scan)
  have shifted := congrArg (List.map p.value) (blockDefinitions_prefixed pre (bodyBlock [] i) source.insts 0 0)
  exact numbered.trans (by simpa [bodyBlock, BlockPath.prefixed, List.map_map, Function.comp_def] using shifted.symm)

theorem bodyRows_defs (hd : FunctionDomain f) :
    (bodyRows p pre f).flatMap (blockDefs ctx.raw (p.block (bodyBlock pre 0))) =
      (definitionLocations f).toList.map (fun v => p.value (v.prefixed pre)) := by
  have rows := List.map_congr_left (fun row (hm : row ∈ f.blocks.toList.zipIdx) =>
    blockDefs_source hr he hd (show f.blocks[row.2]? = some row.1 by simpa using List.mk_mem_zipIdx_iff_getElem?.mp hm))
  simpa only [bodyRows, definitionLocations, List.flatMap_map, List.map_flatMap,
    List.flatMap_def, List.map_flatten, List.map_map, Function.comp_def] using congrArg List.flatten rows

end Veir.LLVMReadback
