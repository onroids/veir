import Audit.CanonicalOrder.CFG

namespace Veir.FullCanonicalAudit
open LLVMParserProp NameResolutionSketch LLVMSource LLVMSource.MigrationEquivalence LLVMFrontend
variable {f g : ResolvedFunction} {fi : Nat}

/-- Public spelling of the private `require`; checker proofs reduce it by `change`. -/
def test (P : Prop) [Decidable P] (d : Diagnostic) : Except Diagnostic Unit :=
  if P then .ok () else .error d

theorem test_eq {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : test P d = test Q d := by
  simp only [test, h]

theorem param_count (h : f.migrationEquiv g) : f.header.params.length = g.header.params.length := by
  simpa only [List.length_map] using congrArg List.length (function_param_types h)

theorem inst_count (h : f.migrationEquiv g) :
    (f.blocks.toList.flatMap ResolvedBlock.insts).length = (g.blocks.toList.flatMap ResolvedBlock.insts).length := by
  simp only [List.length_flatMap, h.2.map_eq (fun _ _ hb => hb.1.length_eq)]

theorem valid_inst_iff (h : a.migrationEquiv b) : ValidResolvedInst np ni nb a ↔ ValidResolvedInst np ni nb b :=
  ⟨inst_valid (inst_symm h), inst_valid h⟩

theorem phiTyped_iff (h : f.migrationEquiv g) (hi : a.migrationEquiv b) : PhiInstructionTyped f a ↔ PhiInstructionTyped g b := by
  cases a <;> cases b <;> simp only [ResolvedInst.migrationEquiv] at hi
  · rfl
  · cases hi
  · cases hi
  · obtain ⟨rfl, hp⟩ := hi
    constructor
    · intro typed x hx
      exact (hasType_eq h x.2).mp (typed x (hp.mem_iff.mpr hx))
    · intro typed x hx
      exact (hasType_eq h x.2).mpr (typed x (hp.mem_iff.mp hx))

theorem conditionTyped_iff (h : f.migrationEquiv g) (t : ResolvedTerminator) :
    ConditionTyped f t ↔ ConditionTyped g t := by
  cases t <;> simp only [ConditionTyped, hasType_eq h]

theorem checkReferences_equiv (h : f.migrationEquiv g) : checkReferences fi f = checkReferences fi g := by
  unfold checkReferences
  change f.blocks.toList.zipIdx.forM (fun (b, bi) => do
    b.insts.zipIdx.forM fun (i, ii) =>
      test (ValidResolvedInst f.header.params.length (f.blocks.toList.flatMap ResolvedBlock.insts).length f.blocks.size i)
        (diagnostic fi f .references (some bi) (some ii))
    test (ValidResolvedTerminator f.header.params.length (f.blocks.toList.flatMap ResolvedBlock.insts).length f.blocks.size b.terminator)
      (diagnostic fi f .references (some bi) (some b.insts.length))) =
    g.blocks.toList.zipIdx.forM (fun (b, bi) => do
    b.insts.zipIdx.forM fun (i, ii) =>
      test (ValidResolvedInst g.header.params.length (g.blocks.toList.flatMap ResolvedBlock.insts).length g.blocks.size i)
        (diagnostic fi g .references (some bi) (some ii))
    test (ValidResolvedTerminator g.header.params.length (g.blocks.toList.flatMap ResolvedBlock.insts).length g.blocks.size b.terminator)
      (diagnostic fi g .references (some bi) (some b.insts.length)))
  simp only [param_count h, inst_count h, function_size h, diagnostic_eq h]
  apply forM_zip_eq h.2
  intro a b bi hab
  have pass : a.insts.zipIdx.forM (fun (i, ii) =>
      test (ValidResolvedInst g.header.params.length (g.blocks.toList.flatMap ResolvedBlock.insts).length g.blocks.size i)
        (diagnostic fi g .references (some bi) (some ii))) =
    b.insts.zipIdx.forM (fun (i, ii) =>
      test (ValidResolvedInst g.header.params.length (g.blocks.toList.flatMap ResolvedBlock.insts).length g.blocks.size i)
        (diagnostic fi g .references (some bi) (some ii))) := by
    apply forM_zip_eq hab.1
    intro i j ii hij
    exact test_eq (valid_inst_iff hij)
  simp only [pass, hab.2, hab.1.length_eq]

theorem checkPhiTypes_equiv (h : f.migrationEquiv g) : checkPhiTypes fi f = checkPhiTypes fi g := by
  unfold checkPhiTypes
  change f.blocks.toList.zipIdx.forM (fun (b, bi) => b.insts.zipIdx.forM fun (i, ii) =>
      test (PhiInstructionTyped f i) (diagnostic fi f .phiTypes (some bi) (some ii))) =
    g.blocks.toList.zipIdx.forM (fun (b, bi) => b.insts.zipIdx.forM fun (i, ii) =>
      test (PhiInstructionTyped g i) (diagnostic fi g .phiTypes (some bi) (some ii)))
  simp only [diagnostic_eq h]
  apply forM_zip_eq h.2
  intro a b bi hab
  apply forM_zip_eq hab.1
  intro i j ii hij
  exact test_eq (phiTyped_iff h hij)

theorem checkConditionTypes_equiv (h : f.migrationEquiv g) : checkConditionTypes fi f = checkConditionTypes fi g := by
  unfold checkConditionTypes
  change f.blocks.toList.zipIdx.forM (fun (b, bi) =>
      test (ConditionTyped f b.terminator) (diagnostic fi f .conditionTypes (some bi) (some b.insts.length))) =
    g.blocks.toList.zipIdx.forM (fun (b, bi) =>
      test (ConditionTyped g b.terminator) (diagnostic fi g .conditionTypes (some bi) (some b.insts.length)))
  simp only [diagnostic_eq h]
  apply forM_zip_eq h.2
  intro a b bi hab
  simp only [hab.2, hab.1.length_eq]
  exact test_eq (conditionTyped_iff h b.terminator)

/-- Exact result, including the first full diagnostic; no validity premise. -/
theorem checkFunction_equiv (h : f.migrationEquiv g) : checkFunction fi f = checkFunction fi g := by
  simp only [checkFunction, checkCFG_equiv h, checkReferences_equiv h,
    checkPhiTypes_equiv h, checkConditionTypes_equiv h]

theorem checkModule_equiv (h : m.migrationEquiv n) : checkModule m = checkModule n := by
  unfold checkModule
  apply forM_zip_eq h
  intro f g fi hf
  exact checkFunction_equiv hf

#print axioms checkFunction_equiv
#print axioms checkModule_equiv
end Veir.FullCanonicalAudit
