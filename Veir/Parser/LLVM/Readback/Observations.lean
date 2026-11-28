import Veir.Parser.LLVM.Readback.Module
import Veir.Parser.LLVM.Readback.SourceScan
import Veir.Parser.LLVM.Rebase
import Veir.Parser.LLVM.Tiles

namespace Veir.LLVMReadback
open LLVMParserProp NameResolutionSketch LLVMSource LLVMFrontend Skeleton

theorem zipIdx_positions (xs : List α) (F : Nat → β) :
    xs.zipIdx.map (fun row => F row.2) = (List.range xs.length).map F := by
  change xs.zipIdx.map (F ∘ Prod.snd) = _
  rw [← List.map_map, List.zipIdx_map_snd]
  simp only [← List.range_eq_range']

/-- The pointer list a complete block-chain reader returns, in structural order. -/
def placedOps (p : Placement) (path : BlockPath) (ops : List Op) : List OperationPtr :=
  ops.zipIdx.map fun row => p.operation (path.child row.2)

def functionBlocks (p : Placement) (pre : OpPath) (f : ResolvedFunction) : List BlockPtr :=
  (List.range f.blocks.size).map fun i => p.block (bodyBlock pre i)

/-- The actual rows read by reverseFunction, expressed using the existing tree positions. -/
def bodyRows (p : Placement) (pre : OpPath) (f : ResolvedFunction) : List (BlockPtr × List OperationPtr) :=
  f.blocks.toList.zipIdx.map fun (b, i) =>
    (p.block (bodyBlock pre i), placedOps p (bodyBlock pre i) (block f (definitionLocations f) b i).operations)

variable {ctx : WfIRContext OpCode} {p : Placement} {whole : Op} {pre : OpPath} {f : ResolvedFunction}
  (hr : p.Realizes ctx whole) (he : whole.at pre = some (rebase pre (function f)))

include hr he

theorem function_region_chain :
    (p.region ⟨pre, 0⟩).BlockChain ctx.raw (functionBlocks p pre f).toArray := by
  have region := hr.regions ⟨pre, 0⟩ _ (by
    simp [Skeleton.Operation.regionAt, he, function, functionOp,
      rebase_mk, Skeleton.Operation.regions]
    rfl)
  rw [functionBlocks, ← List.map_toArray]
  simpa [function, functionOp, rebase_mk, Skeleton.Operation.regions, bodyBlock] using region.blocks

theorem function_blocks_read : reverseRegion ctx.raw (p.operation pre) = .ok (functionBlocks p pre f) := by
  have op := hr.operations pre _ he
  exact reverseRegion_eq (by simpa [function, functionOp, rebase_mk,
    Skeleton.Operation.regions] using op.regions) (function_region_chain hr he)

theorem function_block_observation (hb : f.blocks[i]? = some source) :
    BlockRealizes ctx p (bodyBlock pre i)
      ⟨(block f (definitionLocations f) source i).arguments,
        (block f (definitionLocations f) source i).operations.map (rebase pre)⟩ := by
  apply hr.blocks
  have shift := Skeleton.Operation.blockAt_prefixed whole pre (bodyBlock [] i)
  simp only [bodyBlock, List.append_nil] at shift
  change whole.blockAt ⟨⟨pre, 0⟩, i⟩ = _
  rw [shift, he]
  change (rebase pre (function f)).blockAt (bodyBlock [] i) = _
  simp only [rebase_blockAt, function_block f hb, Option.map_some]

theorem function_block_chain (hb : f.blocks[i]? = some source) :
    (p.block (bodyBlock pre i)).OpChain ctx.raw
      (placedOps p (bodyBlock pre i) (block f (definitionLocations f) source i).operations).toArray := by
  rw [placedOps, zipIdx_positions _ (fun j => p.operation ((bodyBlock pre i).child j)), ← List.map_toArray]
  simpa using (function_block_observation hr he hb).operations

theorem function_operation (hb : f.blocks[i]? = some source)
    (ho : (block f (definitionLocations f) source i).operations[j]? = some op) :
    OperationRealizes ctx p ((bodyBlock pre i).child j) (rebase pre op) := by
  apply hr.operations
  have localOp := function_opsAt hb j op ho
  simp only [Nat.zero_add] at localOp
  have path : (bodyBlock pre i).child j = pre ++ (bodyBlock [] i).child j := by
    simp [bodyBlock, BlockPath.child]
  rw [path, Skeleton.Operation.at_append, he]
  simp only [Option.bind_some, rebase_at, localOp, Option.map_some]

omit hr he in
theorem bodyRows_fst : (bodyRows p pre f).map Prod.fst = functionBlocks p pre f := by
  simpa only [bodyRows, List.map_map, Function.comp_def, Array.length_toList, functionBlocks] using
    zipIdx_positions f.blocks.toList (fun i => p.block (bodyBlock pre i))

theorem bodyRows_chains : ∀ row ∈ bodyRows p pre f, row.1.OpChain ctx.raw row.2.toArray := by
  intro row hm
  obtain ⟨⟨b, i⟩, hb, rfl⟩ := List.mem_map.mp hm
  exact function_block_chain hr he (by simpa using List.mk_mem_zipIdx_iff_getElem?.mp hb)

theorem function_body_read :
    (functionBlocks p pre f).mapM (fun b => do return (b, ← reverseBlockOps ctx.raw b)) = .ok (bodyRows p pre f) := by
  rw [← bodyRows_fst]
  have chains := bodyRows_chains hr he
  generalize bodyRows p pre f = rows at *
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have head := reverseBlockOps_eq (chains row List.mem_cons_self)
    have tail := ih (fun r h => chains r (List.mem_cons_of_mem _ h))
    simp only [bind, Except.bind, pure, Except.pure] at tail
    simp only [List.map_cons, List.mapM_cons, head, bind, Except.bind, pure, Except.pure]
    rw [tail]

end Veir.LLVMReadback
