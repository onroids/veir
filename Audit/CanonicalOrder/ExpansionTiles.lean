import Audit.CanonicalOrder.ExpansionSource
import Veir.Parser.LLVM.Expansion

namespace Veir.LLVMFrontend.MigrationEquivalence

open LLVMParserProp NameResolutionSketch LLVMSource LLVMSource.MigrationEquivalence Skeleton

variable {defs : Array ValueRef} {block : BlockPath} {next arg : Nat}

theorem instructionOps_eq {a b : ResolvedInst} (h : a.migrationEquiv b) :
    instructionOps defs block next a = instructionOps defs block next b := by
  cases a <;> cases b <;> simp_all [ResolvedInst.migrationEquiv, instructionOps]

theorem tileSize_eq {a b : ResolvedInst} (h : a.migrationEquiv b) : tileSize a = tileSize b := by
  simpa only [instructionOps_length] using congrArg List.length (instructionOps_eq (defs := #[]) (block := bodyBlock [] 0) (next := 0) h)

theorem blockDefinitions_eq (h : ResolvesList ResolvedInst.migrationEquiv as bs) :
    blockDefinitions block as arg next = blockDefinitions block bs arg next := by
  induction h generalizing arg next with
  | nil => rfl
  | @cons a b as bs hh _ ih =>
    have ht := inst_phiType hh
    have hs := tileSize_eq hh
    cases a <;> cases b <;> simp_all [blockDefinitions, ResolvedInst.phiType]

theorem instructions_eq (h : ResolvesList ResolvedInst.migrationEquiv as bs) : instructions defs block as next = instructions defs block bs next := by
  induction h generalizing next with
  | nil => rfl
  | cons hh _ ih => simp only [instructions, instructionOps_eq hh, tileSize_eq hh, ih]

theorem phiArguments_eq (h : ResolvesList ResolvedInst.migrationEquiv as bs) :
    as.filterMap (fun i => i.phiType.map lowerType) = bs.filterMap (fun i => i.phiType.map lowerType) := by
  induction h with
  | nil => rfl
  | cons hh _ ih => simp only [List.filterMap_cons, inst_phiType hh, ih]

theorem selectPhiInputs_eq (h : ResolvesList ResolvedInst.migrationEquiv as bs)
    (ha : ∀ ty incoming, ResolvedInst.phi ty incoming ∈ as → PhiInputsAgree incoming)
    (hb : ∀ ty incoming, ResolvedInst.phi ty incoming ∈ bs → PhiInputsAgree incoming) :
    selectPhiInputs src as = selectPhiInputs src bs := by
  induction h with
  | nil => rfl
  | @cons a b as bs hh _ ih =>
    have tail := ih (fun ty incoming hi => ha ty incoming (List.mem_cons_of_mem _ hi))
      (fun ty incoming hi => hb ty incoming (List.mem_cons_of_mem _ hi))
    cases a <;> cases b <;> simp only [ResolvedInst.migrationEquiv] at hh
    · exact tail
    · cases hh
    · cases hh
    · rename_i ty xs ty' ys
      obtain ⟨rfl, hp⟩ := hh
      have heads := lookup_equiv (ha _ _ List.mem_cons_self) (hb _ _ List.mem_cons_self) hp (src := src)
      simp only [selectPhiInputs, heads, tail]

end Veir.LLVMFrontend.MigrationEquivalence
