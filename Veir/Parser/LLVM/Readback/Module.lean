import Veir.Parser.LLVM.Readback.Chains
import Veir.Parser.LLVM.Expansion

namespace Veir.LLVMReadback
open LLVMParserProp NameResolutionSketch LLVMFrontend Skeleton

theorem reverseModule_eq_mapM {ctx : WfIRContext OpCode} {ops : List OperationPtr}
    (rootValid : root.InBounds ctx.raw) (code : root.getOpType! ctx.raw = .builtin .module)
    (regions : root.getRegions! ctx.raw = #[region])
    (blocks : region.BlockChain ctx.raw #[body]) (operations : body.OpChain ctx.raw ops.toArray) :
    reverseModule ctx root = ResolvedModule.mk <$> ops.mapM (reverseFunction ctx.raw) := by
  have hroot := Std.HashMap.mem_iff_contains.mp rootValid
  rw [reverseModule]
  simp [hroot, code, reverseRegion_eq regions blocks, reverseBlockOps_eq operations,
    bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

/-- Module discovery observes exact ordered containment, including duplicate functions. -/
theorem reverseModule_representation {ctx : WfIRContext OpCode} {p : Placement}
    (h : p.Realizes ctx (moduleOp functions)) :
    reverseModule ctx (p.operation []) = ResolvedModule.mk <$>
      ((List.range functions.length).map (fun i => p.operation [⟨0, 0, i⟩])).mapM (reverseFunction ctx.raw) := by
  have op := h.operations [] _ rfl
  have region := h.regions ⟨[], 0⟩ _ rfl
  have body := h.blocks (bodyBlock [] 0) _ rfl
  apply reverseModule_eq_mapM op.inBounds
  · exact op.code
  · simpa [moduleOp, Skeleton.Operation.regions] using op.regions
  · simpa [moduleOp] using region.blocks
  · rw [← List.map_toArray]
    simpa [moduleOp, bodyBlock, BlockPath.child] using body.operations

#print axioms reverseModule_representation

end Veir.LLVMReadback
