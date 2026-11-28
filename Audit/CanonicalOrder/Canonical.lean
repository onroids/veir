import Audit.CanonicalOrder.Relations

/-! The validation boundary fixes literal representation, phi incoming order and
parameter names. Source resolution itself preserves names and incoming order. -/
namespace Veir.NameResolutionSketch
open LLVMParserProp

namespace MigrationPhiInputs

/-- Stable predecessor order retains every repeated edge. -/
def sort (xs : List (BlockId × ResolvedValue)) : List (BlockId × ResolvedValue) :=
  xs.mergeSort (fun a b => decide (a.1 ≤ b.1))

theorem sort_perm (xs : List (BlockId × ResolvedValue)) : (sort xs).Perm xs :=
  List.mergeSort_perm xs _

theorem sort_sorted (xs : List (BlockId × ResolvedValue)) :
    (sort xs).Pairwise (fun a b => a.1 ≤ b.1) := by
  simpa only [sort, decide_eq_true_eq] using List.pairwise_mergeSort
    (le := fun (a b : BlockId × ResolvedValue) => decide (a.1 ≤ b.1))
    (by simpa using fun (a b c : BlockId × ResolvedValue) => Nat.le_trans (n := a.1) (m := b.1) (k := c.1))
    (by simpa using fun (a b : BlockId × ResolvedValue) => Nat.le_total a.1 b.1) xs

@[simp] theorem sort_idem (xs : List (BlockId × ResolvedValue)) : sort (sort xs) = sort xs := by
  apply List.mergeSort_of_pairwise
  simpa using sort_sorted xs

/-- Agreeing duplicates are identical pairs, so predecessor order is unique. -/
theorem sorted_agree_unique {xs ys : List (BlockId × ResolvedValue)}
    (hp : xs.Perm ys) (ha : PhiInputsAgree ys)
    (hx : xs.Pairwise (fun a b => a.1 ≤ b.1))
    (hy : ys.Pairwise (fun a b => a.1 ≤ b.1)) : xs = ys := by
  apply List.Perm.eq_of_pairwise (le := fun a b => a.1 ≤ b.1) _ hx hy hp
  intro a b hamem hbmem hab hba
  have key := Nat.le_antisymm hab hba
  exact Prod.ext key (ha a (hp.mem_iff.mp hamem) b hbmem key)

end MigrationPhiInputs

def migrationCanonicalParams (ps : List Param) : List Param :=
  ps.mapIdx fun i p => { p with name := (ValueId.param i).sourceName }

def ResolvedInst.migrationCanonicalize : ResolvedInst → ResolvedInst
  | .bin b => (ResolvedInst.bin b).normalizeLiterals
  | .phi ty incoming => .phi ty (MigrationPhiInputs.sort (incoming.map fun (src, v) => (src, v.normalize ty)))

def ResolvedBlock.migrationCanonicalize (ret : LLType) (b : ResolvedBlock) : ResolvedBlock :=
  ⟨b.insts.map ResolvedInst.migrationCanonicalize, b.terminator.normalizeLiterals ret⟩

def ResolvedFunction.migrationCanonicalize (f : ResolvedFunction) : ResolvedFunction :=
  ⟨{ f.header with params := migrationCanonicalParams f.header.params },
    f.blocks.map (·.migrationCanonicalize f.header.retType)⟩

def ResolvedModule.migrationCanonicalize (m : ResolvedModule) : ResolvedModule :=
  ⟨m.funcs.map ResolvedFunction.migrationCanonicalize⟩

@[simp] theorem migrationCanonicalParams_idem (ps : List Param) :
    migrationCanonicalParams (migrationCanonicalParams ps) = migrationCanonicalParams ps := by
  simp [migrationCanonicalParams, List.mapIdx_mapIdx, Function.comp_def]

theorem migrationNormalizedSortedInputs (ty : LLType) (xs : List (BlockId × ResolvedValue)) :
    (MigrationPhiInputs.sort (xs.map fun (src, v) => (src, v.normalize ty))).map
      (fun (src, v) => (src, v.normalize ty)) =
      MigrationPhiInputs.sort (xs.map fun (src, v) => (src, v.normalize ty)) := by
  apply List.map_eq_self_iff.mpr
  intro pair hp
  obtain ⟨⟨src, v⟩, _, rfl⟩ := List.mem_map.mp ((MigrationPhiInputs.sort_perm _).mem_iff.mp hp)
  simp

@[simp] theorem ResolvedInst.migrationCanonicalize_idem (i : ResolvedInst) :
    i.migrationCanonicalize.migrationCanonicalize = i.migrationCanonicalize := by
  cases i with
  | bin b => cases b; simp [ResolvedInst.migrationCanonicalize, ResolvedInst.normalizeLiterals]
  | phi => simp only [ResolvedInst.migrationCanonicalize, migrationNormalizedSortedInputs, MigrationPhiInputs.sort_idem]

@[simp] theorem ResolvedInst.normalizeLiterals_migrationCanonicalize (i : ResolvedInst) :
    i.migrationCanonicalize.normalizeLiterals = i.migrationCanonicalize := by
  cases i with
  | bin b => cases b; simp [ResolvedInst.migrationCanonicalize, ResolvedInst.normalizeLiterals]
  | phi => simp only [ResolvedInst.migrationCanonicalize, ResolvedInst.normalizeLiterals, migrationNormalizedSortedInputs]

@[simp] theorem ResolvedBlock.migrationCanonicalize_idem (b : ResolvedBlock) (ret : LLType) :
    (b.migrationCanonicalize ret).migrationCanonicalize ret = b.migrationCanonicalize ret := by
  simp [ResolvedBlock.migrationCanonicalize, List.map_map, Function.comp_def]

@[simp] theorem ResolvedFunction.migrationCanonicalize_idem (f : ResolvedFunction) :
    f.migrationCanonicalize.migrationCanonicalize = f.migrationCanonicalize := by
  simp [ResolvedFunction.migrationCanonicalize, Array.map_map, Function.comp_def]

@[simp] theorem ResolvedModule.migrationCanonicalize_idem (m : ResolvedModule) :
    m.migrationCanonicalize.migrationCanonicalize = m.migrationCanonicalize := by
  simp [ResolvedModule.migrationCanonicalize, List.map_map, Function.comp_def]

@[simp] theorem ResolvedBlock.normalizeLiterals_migrationCanonicalize (b : ResolvedBlock) (ret : LLType) :
    (b.migrationCanonicalize ret).normalizeLiterals ret = b.migrationCanonicalize ret := by
  simp [ResolvedBlock.migrationCanonicalize, ResolvedBlock.normalizeLiterals, List.map_map, Function.comp_def]

theorem ResolvedModule.migrationCanonical_function {m : ResolvedModule} {f : ResolvedFunction}
    (h : m.migrationCanonicalize = m) (hf : f ∈ m.funcs) :
    f.migrationCanonicalize = f :=
  List.map_eq_self_iff.mp (congrArg ResolvedModule.funcs h) f hf

end Veir.NameResolutionSketch
