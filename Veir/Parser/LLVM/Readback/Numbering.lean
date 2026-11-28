import Veir.Parser.LLVM.Readback.Chains

namespace Veir.LLVMReadback
open LLVMParserProp NameResolutionSketch

variable {raw : IRContext OpCode} {b entry : BlockPtr} {c : OperationPtr}
  {ops : List OperationPtr} {body : List (BlockPtr × List OperationPtr)} {v value : ValuePtr} {id : ValueId}

/-- Exactly the definition filter used by the unchanged decoder. -/
def binResult (raw : IRContext OpCode) (op : OperationPtr) : Option ValuePtr :=
  (reverseBinOp (op.getOpType! raw)).map fun _ => .opResult (op.getResult 0)

def blockDefs (raw : IRContext OpCode) (entry : BlockPtr) (row : BlockPtr × List OperationPtr) : List ValuePtr :=
  (if row.1 = entry then [] else (row.1.getArguments! raw).toList) ++ row.2.filterMap (binResult raw)

theorem reverseValueIds_eq : reverseValueIds raw entry body = Std.HashMap.ofList
    ((entry.getArguments! raw).toList.zipIdx.map (fun p => (p.1, ValueId.param p.2)) ++
      (body.flatMap (blockDefs raw entry)).zipIdx.map fun p => (p.1, .inst p.2)) := rfl

theorem mem_getArguments (h : v ∈ (b.getArguments! raw).toList) : ∃ j, v = .blockArgument ⟨b, j⟩ := by
  simp only [BlockPtr.getArguments!, Array.toList_map, List.mem_map] at h
  obtain ⟨j, _, rfl⟩ := h
  exact ⟨j, rfl⟩

theorem getArguments_nodup : (b.getArguments! raw).toList.Nodup := by
  simp only [BlockPtr.getArguments!, Array.toList_map, Array.toList_range, List.Nodup, List.pairwise_map]
  exact (List.nodup_range).imp fun h he => h (by cases he; rfl)

theorem mem_blockDefs (hv : v ∈ blockDefs raw entry (b, ops)) :
    (∃ op ∈ ops, v = .opResult (op.getResult 0) ∧ reverseBinOp (op.getOpType! raw) ≠ none) ∨
      (b ≠ entry ∧ ∃ j, v = .blockArgument ⟨b, j⟩) := by
  simp only [blockDefs, List.mem_append, List.mem_filterMap, binResult, Option.map_eq_some_iff] at hv
  rcases hv with hv | ⟨op, hop, bin, hbin, rfl⟩
  · split at hv
    · simp at hv
    · exact .inr ⟨‹_›, mem_getArguments hv⟩
  · exact .inl ⟨op, hop, rfl, by simp [hbin]⟩

theorem blockDefs_nodup (hn : ops.Nodup) : (blockDefs raw entry (b, ops)).Nodup := by
  refine List.nodup_append.mpr ⟨?_, ?_, fun x hx y hy => ?_⟩
  · split
    · exact List.nodup_nil
    · exact getArguments_nodup
  · refine List.pairwise_filterMap.mpr (hn.imp fun hne x hx y hy he => hne ?_)
    simp only [binResult, Option.map_eq_some_iff] at hx hy
    obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, rfl⟩ := hy
    cases he; rfl
  · split at hx
    · simp at hx
    · obtain ⟨j, rfl⟩ := mem_getArguments hx
      simp only [List.mem_filterMap, binResult, Option.map_eq_some_iff] at hy
      obtain ⟨_, _, _, _, rfl⟩ := hy
      nofun

def ownerBlock (raw : IRContext OpCode) : ValuePtr → Option BlockPtr
  | .blockArgument a => some a.block
  | .opResult r => r.op.getParent! raw

/-- Complete chains and distinct blocks make the decoder's actual keys unique. -/
theorem keys_nodup (hn : (body.map Prod.fst).Nodup)
    (chains : ∀ row ∈ body, row.1.OpChain raw row.2.toArray) :
    ((entry.getArguments! raw).toList ++ body.flatMap (blockDefs raw entry)).Nodup := by
  have owner {row v} (hr : row ∈ body) (hv : v ∈ blockDefs raw entry row) : ownerBlock raw v = some row.1 := by
    rcases mem_blockDefs hv with ⟨op, hop, rfl, _⟩ | ⟨_, j, rfl⟩
    · exact (chains row hr).opParent (by simpa using hop)
    · rfl
  refine List.nodup_append.mpr ⟨getArguments_nodup, ?_, fun x hx y hy => ?_⟩
  · refine List.pairwise_flatMap.mpr ⟨fun row hr => ?_, ?_⟩
    · exact blockDefs_nodup (by simpa using BlockPtr.OpChain_array_toList_Nodup (chains row hr))
    · have pairs : body.Pairwise (fun a b => a.1 ≠ b.1) := by simpa only [List.Nodup, List.pairwise_map] using hn
      exact pairs.imp_of_mem fun ha hb hne x hx y hy he => hne
        (Option.some.inj ((owner ha hx).symm.trans (he ▸ owner hb hy)))
  · obtain ⟨j, rfl⟩ := mem_getArguments hx
    obtain ⟨row, _, hy⟩ := List.mem_flatMap.mp hy
    rcases mem_blockDefs hy with ⟨_, _, rfl, _⟩ | ⟨hne, _, rfl⟩
    · nofun
    · exact fun he => hne (by cases he; rfl)

theorem numbering_get (hn : ((entry.getArguments! raw).toList ++ body.flatMap (blockDefs raw entry)).Nodup)
    (hm : (value, id) ∈ (entry.getArguments! raw).toList.zipIdx.map (fun p => (p.1, ValueId.param p.2)) ++
      (body.flatMap (blockDefs raw entry)).zipIdx.map (fun p => (p.1, ValueId.inst p.2))) :
    (reverseValueIds raw entry body)[value]? = some id := by
  rw [reverseValueIds_eq]
  apply Std.HashMap.getElem?_ofList_of_mem (by simp) _ hm
  have keys : (((entry.getArguments! raw).toList.zipIdx.map (fun p => (p.1, ValueId.param p.2))) ++
      (body.flatMap (blockDefs raw entry)).zipIdx.map (fun p => (p.1, ValueId.inst p.2))).map Prod.fst =
      (entry.getArguments! raw).toList ++ body.flatMap (blockDefs raw entry) := by
    simp only [List.map_append, List.map_map, Function.comp_def, List.zipIdx_map_fst]
  have unique := keys.symm ▸ hn
  have pairs := List.pairwise_map.mp unique
  simpa using pairs

theorem getElem?_ofList_none {l : List (α × β)} [BEq α] [LawfulBEq α] [Hashable α]
    (hn : ∀ p ∈ l, p.1 ≠ k) : (Std.HashMap.ofList l)[k]? = none :=
  Std.HashMap.getElem?_ofList_of_contains_eq_false (by simpa using fun b h => hn _ h rfl)

/-- Constant results never receive a source ID, even for arbitrary decoder inputs. -/
theorem constant_not_numbered (hc : c.getOpType! raw = .llvm .mlir__constant) :
    (reverseValueIds raw entry body)[ValuePtr.opResult (c.getResult 0)]? = none := by
  rw [reverseValueIds_eq]
  apply getElem?_ofList_none
  intro pair hp he
  have keys : (((entry.getArguments! raw).toList.zipIdx.map (fun p => (p.1, ValueId.param p.2))) ++
      (body.flatMap (blockDefs raw entry)).zipIdx.map (fun p => (p.1, ValueId.inst p.2))).map Prod.fst =
      (entry.getArguments! raw).toList ++ body.flatMap (blockDefs raw entry) := by
    simp only [List.map_append, List.map_map, Function.comp_def, List.zipIdx_map_fst]
  have hm : pair.1 ∈ (entry.getArguments! raw).toList ++ body.flatMap (blockDefs raw entry) :=
    keys ▸ List.mem_map_of_mem hp
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨j, hj⟩ := mem_getArguments hm
    rw [hj] at he; cases he
  · obtain ⟨row, _, hv⟩ := List.mem_flatMap.mp hm
    rcases mem_blockDefs hv with ⟨op, _, hop, hb⟩ | ⟨_, j, hj⟩
    · rw [hop] at he; cases he
      exact hb (by simp [hc, reverseBinOp])
    · rw [hj] at he; cases he

end Veir.LLVMReadback
