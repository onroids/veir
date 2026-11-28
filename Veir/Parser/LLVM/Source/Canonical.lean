import Veir.Parser.NameResolutionSketch

/-! The validation boundary fixes literal representation, phi incoming order and
parameter names. Source resolution itself preserves names and incoming order. -/
namespace Veir.NameResolutionSketch
open LLVMParserProp

namespace PhiInputs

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

end PhiInputs

def canonicalParams (ps : List Param) : List Param :=
  ps.mapIdx fun i p => { p with name := (ValueId.param i).sourceName }

def ResolvedInst.canonicalize : ResolvedInst → ResolvedInst
  | .bin b => (ResolvedInst.bin b).normalizeLiterals
  | .phi ty incoming => .phi ty (PhiInputs.sort (incoming.map fun (src, v) => (src, v.normalize ty)))

def ResolvedBlock.canonicalize (ret : LLType) (b : ResolvedBlock) : ResolvedBlock :=
  ⟨b.insts.map ResolvedInst.canonicalize, b.terminator.normalizeLiterals ret⟩

def ResolvedFunction.canonicalize (f : ResolvedFunction) : ResolvedFunction :=
  ⟨{ f.header with params := canonicalParams f.header.params },
    f.blocks.map (·.canonicalize f.header.retType)⟩

def ResolvedModule.canonicalize (m : ResolvedModule) : ResolvedModule :=
  ⟨m.funcs.map ResolvedFunction.canonicalize⟩

@[simp] theorem canonicalParams_idem (ps : List Param) :
    canonicalParams (canonicalParams ps) = canonicalParams ps := by
  simp [canonicalParams, List.mapIdx_mapIdx, Function.comp_def]

theorem normalized_sorted_inputs (ty : LLType) (xs : List (BlockId × ResolvedValue)) :
    (PhiInputs.sort (xs.map fun (src, v) => (src, v.normalize ty))).map
      (fun (src, v) => (src, v.normalize ty)) =
      PhiInputs.sort (xs.map fun (src, v) => (src, v.normalize ty)) := by
  apply List.map_eq_self_iff.mpr
  intro pair hp
  obtain ⟨⟨src, v⟩, _, rfl⟩ := List.mem_map.mp ((PhiInputs.sort_perm _).mem_iff.mp hp)
  simp

@[simp] theorem ResolvedInst.canonicalize_idem (i : ResolvedInst) :
    i.canonicalize.canonicalize = i.canonicalize := by
  cases i with
  | bin b => cases b; simp [ResolvedInst.canonicalize, ResolvedInst.normalizeLiterals]
  | phi => simp only [ResolvedInst.canonicalize, normalized_sorted_inputs, PhiInputs.sort_idem]

@[simp] theorem ResolvedInst.normalizeLiterals_canonicalize (i : ResolvedInst) :
    i.canonicalize.normalizeLiterals = i.canonicalize := by
  cases i with
  | bin b => cases b; simp [ResolvedInst.canonicalize, ResolvedInst.normalizeLiterals]
  | phi => simp only [ResolvedInst.canonicalize, ResolvedInst.normalizeLiterals, normalized_sorted_inputs]

@[simp] theorem ResolvedBlock.canonicalize_idem (b : ResolvedBlock) (ret : LLType) :
    (b.canonicalize ret).canonicalize ret = b.canonicalize ret := by
  simp [ResolvedBlock.canonicalize, List.map_map, Function.comp_def]

@[simp] theorem ResolvedFunction.canonicalize_idem (f : ResolvedFunction) :
    f.canonicalize.canonicalize = f.canonicalize := by
  simp [ResolvedFunction.canonicalize, Array.map_map, Function.comp_def]

@[simp] theorem ResolvedModule.canonicalize_idem (m : ResolvedModule) :
    m.canonicalize.canonicalize = m.canonicalize := by
  simp [ResolvedModule.canonicalize, List.map_map, Function.comp_def]

@[simp] theorem ResolvedBlock.normalizeLiterals_canonicalize (b : ResolvedBlock) (ret : LLType) :
    (b.canonicalize ret).normalizeLiterals ret = b.canonicalize ret := by
  simp [ResolvedBlock.canonicalize, ResolvedBlock.normalizeLiterals, List.map_map, Function.comp_def]

theorem ResolvedModule.canonical_function {m : ResolvedModule} {f : ResolvedFunction}
    (h : m.canonicalize = m) (hf : f ∈ m.funcs) :
    f.canonicalize = f :=
  List.map_eq_self_iff.mp (congrArg ResolvedModule.funcs h) f hf

/-- The unchanged resolver recovers a canonical function exactly. -/
theorem resolveFunction_unresolve_of_canonical (hv : ValidResolvedFunction f) (hc : f.canonicalize = f) :
    resolveFunction (unresolveFunction f) = some f := by
  have header : (unresolveFunction f).header = f.header := by
    simpa only [ResolvedFunction.canonicalize, unresolveFunction, canonicalParams] using
      congrArg ResolvedFunction.header hc
  have blocks : f.blocks.map (·.normalizeLiterals f.header.retType) = f.blocks := by
    rw [← hc]
    simp [ResolvedFunction.canonicalize, Array.map_map, Function.comp_def]
  have run := resolveFunction_round_trip f hv
  simpa only [header, blocks] using run

theorem resolveModule_unresolve_of_canonical {m : ResolvedModule} (hc : m.canonicalize = m)
    (hv : ∀ f ∈ m.funcs, ValidResolvedFunction f) : resolveModule (unresolveModule m) = some m := by
  apply (resolveModule_iff _ _).mpr
  change ResolvesList ResolvesFunction (m.funcs.map unresolveFunction) m.funcs
  simpa using ResolvesList.map_of_mem (xs := m.funcs) (F := unresolveFunction) (G := id)
    (fun f hf => (resolveFunction_iff _ _).mp (resolveFunction_unresolve_of_canonical (hv f hf)
      (ResolvedModule.canonical_function hc hf)))

end Veir.NameResolutionSketch
