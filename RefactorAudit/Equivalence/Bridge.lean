import RefactorAudit.Representation.Module

/-! External migration evidence: the independent representation relation is
exactly the original lowering specification, on the unchanged neutral domain. -/
namespace Veir.SkeletonPrototype.LLVMGraphEquivalence

open LLVMParserProp NameResolutionSketch LLVMLowering LLVMGraphBridge

/-- The neutral domain supplies the old lowering's precise checks, without the
stronger source-language type policy of ValidResolvedModule. -/
theorem old_checks (hd : LLVMSource.FunctionDomain f) :
    ValidResolvedFunction f ∧ checkBlocks f = .ok () ∧ Complete.PhiTyped f ∧ Complete.CondTyped f :=
  ⟨hd.references, checkBlocks_accepts_iff.mpr ⟨hd.entry, hd.successors, hd.phis⟩,
    hd.phiTypes, hd.conditionTypes⟩

/-- Actual executable success supplies a canonical graph in both specifications. -/
theorem canonical_old_graph (hd : LLVMSource.ModuleDomain m) :
    ∃ ctx root, lowerModule m = .ok (ctx, root) ∧ LowersModule ctx m root ∧
      Represents ctx root (LLVMFrontend.expand ⟨m, hd⟩) := by
  obtain ⟨ctx, root, run⟩ := lowerModule_total_of_checks (fun f hf => old_checks (hd f hf))
  have lowers := lowerModule_sound run
  obtain ⟨_, represents⟩ := LowersModule_represents lowers
  exact ⟨ctx, root, run, lowers, represents⟩

/-- Uniqueness of representation transports the original relation to any target,
including a root embedded in an external context. -/
theorem of_represents (hd : LLVMSource.ModuleDomain m)
    (hrep : Represents ctx root (LLVMFrontend.expand ⟨m, hd⟩)) : LowersModule ctx m root := by
  obtain ⟨canonical, canonicalRoot, _, lowers, represents⟩ := canonical_old_graph hd
  exact lowers.of_iso (Uniqueness.represents_unique represents hrep)

theorem lowersModule_iff_represents (hd : LLVMSource.ModuleDomain m) :
    LowersModule ctx m root ↔ Represents ctx root (LLVMFrontend.expand ⟨m, hd⟩) := by
  constructor
  · intro lowers
    obtain ⟨_, represents⟩ := LowersModule_represents lowers
    exact represents
  · exact of_represents hd

/-- The precise migration boundary; no validity or detachment premise is added. -/
theorem lowersModule_iff_exists_represents :
    LowersModule ctx m root ↔ ∃ hd : LLVMSource.ModuleDomain m,
      Represents ctx root (LLVMFrontend.expand ⟨m, hd⟩) :=
  ⟨LowersModule_represents, fun ⟨hd, represents⟩ => of_represents hd represents⟩

#print axioms canonical_old_graph
#print axioms of_represents
#print axioms lowersModule_iff_represents
#print axioms lowersModule_iff_exists_represents

end Veir.SkeletonPrototype.LLVMGraphEquivalence
