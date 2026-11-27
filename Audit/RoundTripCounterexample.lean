import Veir.Parser.LLVMParser

/- Read-only audit of HEAD 8f92a5cb0497e19b726e618718ec19505c82d255,
   2026-11-27.
   This file uses no admitted round-trip theorem. -/

namespace RoundTripAudit

open Veir Veir.LLVMParserProp Veir.NameResolutionSketch Veir.LLVMLowering

theorem exists_layout_with_empty_block :
    ∃ (ctx : WfIRContext OpCode) (root : OperationPtr),
      LLVMParser.Module.isValid ctx root ∧
      LLVMParser.printLLVM ctx root = .error "block has no terminator" := by
  obtain ⟨c, root, hc, hs⟩ := createModule_total
  obtain ⟨_, _, hm, _, _, _, _⟩ := createRawModule_sound hc
  let d := WfRewriter.setAttributes c root defaultModuleAttrs hm.inBounds
  have hd : createModule = some (d, root) := by simp [createModule, hc, hm.inBounds, d]
  obtain ⟨reg, parent, hm, hr, hp, _, ha⟩ := createModule_sound hd
  have hsafe : AllocationSafe d.raw := by
    have hn : d.raw.nextID = c.raw.nextID := rfl
    constructor <;> intro p h <;> rw [hn]
    · exact hs.operations p ((setAttributes_inBounds (.operation p)).mp h)
    · exact hs.blocks p ((setAttributes_inBounds (.block p)).mp h)
    · exact hs.regions p ((setAttributes_inBounds (.region p)).mp h)
  obtain ⟨⟨body, entry⟩, e, hbody, hsafe⟩ := Complete.createBody_total (ts := #[]) hsafe
  have hb := Creation.createBody_spec hbody
  let props : propertiesOf Llvm.func := LLVMFuncProperties.mk ⟨"f".toUTF8⟩
    { inputs := #[], outputs := #[(lowerType (.int 32)).val] } defaultFuncExtra
  obtain ⟨g, fn, hfn, _⟩ := emit_total (code := Llvm.func) (insert := true)
    (ctx := e) (block := parent) (tys := #[]) (vs := #[]) (rs := #[body]) (props := props)
    hsafe (fun _ => hb.frame.bounds (.block parent) hp.blockInBounds)
    (by simp) (by simpa using hb.chain.inBounds) (by simpa using hb.detached) (by simp)
  obtain ⟨hf, hfun, _, _, hchain⟩ := emit_spec hfn
  have hroot := hf.fields (by simp) (hb.frame.fields (by simp) hm)
  have hreg := hf.blockChains (by simp) (hb.frame.blockChains (by simp) hr)
  have hparent := hchain #[] (hb.frame.opChains (by simp) hp)
  have hargs : parent.getArgumentTypes! g.raw = #[] :=
    (hf.arguments parent (hb.frame.bounds (.block parent) hp.blockInBounds)).trans
      ((hb.frame.arguments parent hp.blockInBounds).trans ha)
  have hne : entry ≠ parent := fun he => hb.freshEntry (he ▸ hp.blockInBounds)
  have hempty : entry.OpChain g.raw #[] := hf.opChains (by simpa using hne) hb.empty
  have hbodychain : body.BlockChain g.raw #[entry] := hf.blockChains (by simp) hb.chain
  have hentryargs : entry.getArgumentTypes! g.raw = #[] :=
    (hf.arguments entry hb.empty.blockInBounds).trans hb.arguments
  refine ⟨g, root, ⟨reg, parent, [fn], hroot, hreg, hparent, hargs, ?_⟩, ?_⟩
  · intro op hop
    have he : op = fn := by simpa using hop
    subst op
    exact ⟨"f", lowerType (.int 32), body, by decide, hfun⟩
  · have hreverse : reverseFunction g.raw fn = .error "block has no terminator" := by
      have hcode : fn.getOpType! g.raw = .llvm .func := hfun.opcode_eq
      have hname : String.fromUTF8? "f".toByteArray = some "f" := by decide
      have htype : reverseIntType (lowerType (.int 32)).val = .ok (.int 32) := rfl
      have hregion : reverseRegion g.raw fn = .ok [entry] :=
        reverseRegion_eq hfun.regions_eq hbodychain
      have hops : reverseBlockOps g.raw entry = .ok [] := reverseBlockOps_eq hempty
      simp [reverseFunction, hcode, hfun.properties_eq, props, hname, htype,
        hregion, hentryargs, hops, reverseBlock,
        bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
      rfl
    rw [LLVMParser.printLLVM, reverseModule_eq_mapM (ops := [fn]) hroot hreg hparent]
    simp [hreverse, List.mapM_cons, bind, Except.bind, Functor.map, Except.map]

#print axioms exists_layout_with_empty_block

theorem round_trip_contract_false :
    ¬ (∀ (ctx : WfIRContext OpCode) (root : OperationPtr), LLVMParser.Module.isValid ctx root →
      ∃ (ctx' : WfIRContext OpCode) (root' : OperationPtr),
        ((LLVMParser.printLLVM ctx root) >>= LLVMParser.parseAndLower = .ok (ctx', root')) ∧
        RootedIso ctx root ctx' root') := by
  intro proposed
  obtain ⟨ctx, root, hvalid, hprint⟩ := exists_layout_with_empty_block
  obtain ⟨_, _, hrun, _⟩ := proposed ctx root hvalid
  rw [hprint] at hrun
  cases hrun

#print axioms round_trip_contract_false

end RoundTripAudit
