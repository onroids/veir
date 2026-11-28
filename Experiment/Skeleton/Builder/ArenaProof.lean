module

public import Veir.Rewriter.Creation
import all Veir.IR.Mutators
import all Veir.Rewriter.Basic
import all Veir.Rewriter.WfRewriter.Basic
import Veir.Rewriter.WellFormed

public section

namespace Veir.SkeletonPrototype.RecursiveMaterializer

variable {Code : Type} [HasOpInfo Code]
variable {before ctx ctx' : IRContext Code}
variable {op : OperationPtr} {region : RegionPtr} {block : BlockPtr}

/-- Endpoint preservation relative to a fragment's entry context. Individual
append steps may change the newly allocated parent block and previous sibling. -/
structure ArenaExtends (before after : IRContext Code) : Prop where
  operations : ∀ ptr : OperationPtr, ptr.InBounds before →
    ptr.InBounds after ∧ after.operations[ptr]? = before.operations[ptr]?
  regions : ∀ ptr : RegionPtr, ptr.InBounds before →
    ptr.InBounds after ∧ after.regions[ptr]? = before.regions[ptr]?
  blocks : ∀ ptr : BlockPtr, ptr.InBounds before →
    ptr.InBounds after ∧ after.blocks[ptr]? = before.blocks[ptr]?

theorem ArenaExtends.refl (ctx : IRContext Code) : ArenaExtends ctx ctx :=
  ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩

theorem ArenaExtends.trans {a b c : IRContext Code} (h : ArenaExtends a b) (h' : ArenaExtends b c) :
    ArenaExtends a c := by
  constructor
  · intro ptr hp; obtain ⟨hb, he⟩ := h.operations ptr hp
    exact ⟨(h'.operations ptr hb).1, (h'.operations ptr hb).2.trans he⟩
  · intro ptr hp; obtain ⟨hb, he⟩ := h.regions ptr hp
    exact ⟨(h'.regions ptr hb).1, (h'.regions ptr hb).2.trans he⟩
  · intro ptr hp; obtain ⟨hb, he⟩ := h.blocks ptr hp
    exact ⟨(h'.blocks ptr hb).1, (h'.blocks ptr hb).2.trans he⟩

theorem ArenaExtends.setOperation (h : ArenaExtends before ctx)
    (fresh : ¬op.InBounds before) (value : Veir.Operation Code) :
    ArenaExtends before (op.set ctx value) := by
  constructor
  · intro ptr hp
    have hne : op ≠ ptr := fun he => fresh (he ▸ hp)
    have hold := h.operations ptr hp
    simpa [OperationPtr.set, OperationPtr.InBounds, Std.HashMap.getElem?_insert, hne] using hold
  · intro ptr hp; exact h.regions ptr hp
  · intro ptr hp; exact h.blocks ptr hp

theorem ArenaExtends.setRegion (h : ArenaExtends before ctx)
    (fresh : ¬region.InBounds before) (value : Veir.Region) :
    ArenaExtends before (region.set ctx value) := by
  constructor
  · intro ptr hp; exact h.operations ptr hp
  · intro ptr hp
    have hne : region ≠ ptr := fun he => fresh (he ▸ hp)
    have hold := h.regions ptr hp
    simpa [RegionPtr.set, RegionPtr.InBounds, Std.HashMap.getElem?_insert, hne] using hold
  · intro ptr hp; exact h.blocks ptr hp

theorem ArenaExtends.setBlock (h : ArenaExtends before ctx)
    (fresh : ¬block.InBounds before) (value : Veir.Block) :
    ArenaExtends before (block.set ctx value) := by
  constructor
  · intro ptr hp; exact h.operations ptr hp
  · intro ptr hp; exact h.regions ptr hp
  · intro ptr hp
    have hne : block ≠ ptr := fun he => fresh (he ▸ hp)
    have hold := h.blocks ptr hp
    simpa [BlockPtr.set, BlockPtr.InBounds, Std.HashMap.getElem?_insert, hne] using hold

theorem ArenaExtends.setNextID (h : ArenaExtends before ctx) (nextID : Nat) :
    ArenaExtends before { ctx with nextID } := by
  constructor
  · intro ptr hp; simpa [OperationPtr.InBounds] using h.operations ptr hp
  · intro ptr hp; simpa [RegionPtr.InBounds] using h.regions ptr hp
  · intro ptr hp; simpa [BlockPtr.InBounds] using h.blocks ptr hp

theorem ArenaExtends.createEmptyOp (h : ArenaExtends before ctx)
    {code : Code} {props : propertiesOf code}
    (hc : Rewriter.createEmptyOp ctx code props = some (ctx', op)) :
    ArenaExtends before ctx' := by
  have hf : ¬op.InBounds before := fun hp =>
    Rewriter.createEmptyOp_new_not_inBounds hc (h.operations op hp).1
  unfold Rewriter.createEmptyOp OperationPtr.allocEmpty at hc
  dsimp only at hc
  split at hc
  · contradiction
  · obtain ⟨rfl, rfl⟩ := Option.some.inj hc
    exact (h.setNextID _).setOperation hf _

theorem ArenaExtends.createRegion (h : ArenaExtends before ctx)
    (hc : Rewriter.createRegion ctx = some (ctx', region)) : ArenaExtends before ctx' := by
  have hf : ¬region.InBounds before := fun hp =>
    Rewriter.createRegion_new_not_inBounds hc (h.regions region hp).1
  unfold Rewriter.createRegion RegionPtr.allocEmpty at hc
  dsimp only at hc
  split at hc
  · contradiction
  · obtain ⟨rfl, rfl⟩ := Option.some.inj hc
    exact (h.setNextID _).setRegion hf _

theorem ArenaExtends.allocateBlock (h : ArenaExtends before ctx)
    (hc : BlockPtr.allocEmpty ctx = some (ctx', block)) : ArenaExtends before ctx' := by
  have hn : ¬block.InBounds ctx := by
    unfold BlockPtr.allocEmpty at hc
    grind [BlockPtr.InBounds]
  have hf : ¬block.InBounds before := fun hp => hn (h.blocks block hp).1
  unfold BlockPtr.allocEmpty at hc
  dsimp only at hc
  split at hc
  · contradiction
  · obtain ⟨rfl, rfl⟩ := Option.some.inj hc
    exact (h.setNextID _).setBlock hf _

theorem ArenaExtends.pushResult (h : ArenaExtends before ctx)
    (fresh : ¬op.InBounds before) (ho : op.InBounds ctx) (ty : TypeAttr) :
    ArenaExtends before (Rewriter.pushResult ctx op ty ho) := by
  unfold Rewriter.pushResult OperationPtr.pushResult OperationPtr.setResults
  exact h.setOperation fresh _

theorem ArenaExtends.initOpResults (h : ArenaExtends before ctx)
    (fresh : ¬op.InBounds before) (ho : op.InBounds ctx) (hi : index = op.getNumResults ctx ho) :
    ArenaExtends before (Rewriter.initOpResults ctx op types index ho hi) := by
  fun_induction Rewriter.initOpResults
  · exact h
  · grind [ArenaExtends.pushResult]

theorem ArenaExtends.pushRegion (h : ArenaExtends before ctx)
    (freshOp : ¬op.InBounds before) (freshRegion : ¬region.InBounds before)
    (ho : op.InBounds ctx) (hr : region.InBounds ctx) (hp : region.getParent! ctx = none) :
    ArenaExtends before (Rewriter.pushRegion ctx op region ho hr hp) := by
  unfold Rewriter.pushRegion OperationPtr.pushRegion OperationPtr.setRegions RegionPtr.setParent
  exact (h.setOperation freshOp _).setRegion freshRegion _

theorem ArenaExtends.initOpRegions {regions : Array RegionPtr} (h : ArenaExtends before ctx)
    (freshOp : ¬op.InBounds before) (freshRegions : ∀ r ∈ regions, ¬r.InBounds before)
    {index : Nat} {ho : op.InBounds ctx} {hr : ∀ r ∈ regions, r.InBounds ctx}
    {hx : ctx.FieldsInBounds} {hn : index = op.getNumRegions ctx ho}
    (hc : Rewriter.initOpRegions ctx op regions index ho hr hx hn = some ctx') :
    ArenaExtends before ctx' := by
  fun_induction Rewriter.initOpRegions
  · cases hc; exact h
  · grind [ArenaExtends.pushRegion]
  · contradiction

theorem ArenaExtends.createDetachedOp (h : ArenaExtends before ctx)
    {code : Code} {props : propertiesOf code} {regions : Array RegionPtr}
    (freshRegions : ∀ r ∈ regions, ¬r.InBounds before)
    {hr : ∀ r ∈ regions, r.InBounds ctx} {hx : ctx.FieldsInBounds}
    (hc : Rewriter.createOp ctx code types #[] #[] regions props none
      (by simp) (by simp) hr (by simp) hx = some (ctx', op)) : ArenaExtends before ctx' := by
  unfold Rewriter.createOp at hc
  simp only [] at hc
  split at hc
  · contradiction
  · rename_i allocated ptr ha
    have hf : ¬ptr.InBounds before := fun hp =>
      Rewriter.createEmptyOp_new_not_inBounds ha (h.operations ptr hp).1
    have hresults := (h.createEmptyOp ha).initOpResults (types := types) hf
      (show ptr.InBounds allocated by grind) (show 0 = ptr.getNumResults allocated by grind)
    split at hc
    · contradiction
    · rename_i attached ha'
      have hregions := hresults.initOpRegions hf freshRegions ha'
      have he := congrArg Prod.fst (Option.some.inj hc)
      simp [Rewriter.initOpOperands, Rewriter.initBlockOperands] at he
      exact he ▸ hregions

theorem ArenaExtends.setAttributes (h : ArenaExtends before ctx)
    (fresh : ¬op.InBounds before) (ho : op.InBounds ctx) (attributes : DictionaryAttr) :
    ArenaExtends before (Rewriter.setAttributes ctx op attributes ho) := by
  unfold Rewriter.setAttributes OperationPtr.setAttributes
  exact h.setOperation fresh _

theorem allocationSafe_setAttributes (safe : Veir.AllocationSafe ctx)
    (ho : op.InBounds ctx) (attributes : DictionaryAttr) :
    Veir.AllocationSafe (Rewriter.setAttributes ctx op attributes ho) := by
  have hn : (Rewriter.setAttributes ctx op attributes ho).nextID = ctx.nextID := rfl
  constructor
  · intro ptr hp; rw [hn]
    exact safe.operations ptr ((Rewriter.setAttributes_inBounds (.operation ptr)).mp hp)
  · intro ptr hp; rw [hn]
    exact safe.blocks ptr ((Rewriter.setAttributes_inBounds (.block ptr)).mp hp)
  · intro ptr hp; rw [hn]
    exact safe.regions ptr ((Rewriter.setAttributes_inBounds (.region ptr)).mp hp)

theorem wfCreateDetachedOp_total {ctx : WfIRContext Code}
    (safe : Veir.AllocationSafe ctx.raw) (code : Code) (props : propertiesOf code)
    (types : Array TypeAttr) (regions : Array RegionPtr)
    (hr : ∀ r ∈ regions, r.InBounds ctx.raw)
    (hp : ∀ r ∈ regions, r.getParent! ctx.raw = none) (distinct : regions.toList.Nodup) :
    ∃ out ptr,
      WfRewriter.createOp ctx code types #[] #[] regions props none
        (by simp) (by simp) hr (by simp) = some (out, ptr) ∧
      Veir.AllocationSafe out.raw := by
  obtain ⟨raw, ptr, hc, hs⟩ := safe.createOp_total (ts := types)
    (vs := #[]) (rs := regions) (block := default) (insert := false)
    ctx.wellFormed.inBounds code props (by simp) (by simp) hr hp distinct
  simp only [Bool.false_eq_true, ite_false] at hc
  let out : WfIRContext Code := ⟨raw, Rewriter.createOp_WellFormed ctx.wellFormed hc⟩
  refine ⟨out, ptr, ?_, hs⟩
  unfold WfRewriter.createOp
  split <;> simp_all [out] <;> grind

theorem wfCreateDetachedOp_raw {ctx out : WfIRContext Code}
    {code : Code} {props : propertiesOf code} {types : Array TypeAttr}
    {regions : Array RegionPtr} {hr : ∀ r ∈ regions, r.InBounds ctx.raw}
    (hc : WfRewriter.createOp ctx code types #[] #[] regions props none
      (by simp) (by simp) hr (by simp) = some (out, ptr)) :
    Rewriter.createOp ctx.raw code types #[] #[] regions props none
      (by simp) (by simp) hr (by simp) ctx.wellFormed.inBounds = some (out.raw, ptr) := by
  unfold WfRewriter.createOp at hc
  split at hc <;> grind

end Veir.SkeletonPrototype.RecursiveMaterializer
