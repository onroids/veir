import Veir.Rewriter.Creation
import Veir.GlobalOpInfo

/- Recovery of the allocation contract and restricted construction guarantees
from parser/simplify at 8f92a5cb0497e19b726e618718ec19505c82d255.
The generalized library is at 162a26710644ef27f66d8cf930ec14af067ea204.

Reproduce after building project dependencies:
  lake build Veir.Rewriter.Creation Veir.GlobalOpInfo
  lake env lean Audit/AllocationGeneralization.lean
-/
namespace AllocationGeneralizationAudit
open Veir

structure LegacyAllocationSafe (ctx : IRContext OpCode) : Prop where
  operations : ∀ p : OperationPtr, p.InBounds ctx → p.id < ctx.nextID
  blocks : ∀ p : BlockPtr, p.InBounds ctx → p.id < ctx.nextID
  regions : ∀ p : RegionPtr, p.InBounds ctx → p.id < ctx.nextID

theorem allocation_safe_iff : LegacyAllocationSafe ctx ↔ AllocationSafe ctx :=
  ⟨fun h => ⟨h.operations, h.blocks, h.regions⟩,
   fun h => ⟨h.operations, h.blocks, h.regions⟩⟩

theorem distinct_of_single_region {rs : Array RegionPtr} (h : rs.size ≤ 1) :
    rs.toList.Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj _
  have hi' : i < rs.size := by simpa using hi
  have hj' : j < rs.size := by simpa using hj
  omega

variable {ctx : IRContext OpCode}

theorem legacy_initOpRegions_total (ho : op.InBounds ctx) (hx : ctx.FieldsInBounds)
    (hr : ∀ r ∈ rs, r.InBounds ctx) (hp : ∀ r ∈ rs, r.getParent! ctx = none)
    (hs : rs.size ≤ 1) (hn : op.getNumRegions ctx ho = 0) :
    ∃ ctx', Rewriter.initOpRegions ctx op rs (op.getNumRegions ctx ho) ho hr hx rfl = some ctx' :=
  Veir.initOpRegions_total ho hx hr hp (distinct_of_single_region hs) hn

theorem legacy_createOp_total {insert : Bool} (h : LegacyAllocationSafe ctx)
    (hx : ctx.FieldsInBounds)
    {Dialect : Type} [HasOpInfo Dialect] [HasDialect OpCode Dialect]
    (code : Dialect) (props : propertiesOf code) (hb : insert = true → block.InBounds ctx)
    (hv : ∀ v ∈ vs, v.InBounds ctx) (hr : ∀ r ∈ rs, r.InBounds ctx)
    (hp : ∀ r ∈ rs, r.getParent! ctx = none) (hn : rs.size ≤ 1)
    (bs : Array BlockPtr := #[]) (hsucc : ∀ b ∈ bs, b.InBounds ctx := by simp) :
    ∃ ctx' op, Rewriter.createOp ctx code ts vs bs rs props
      (if insert then some (.atEnd block) else none) hv hsucc hr
      (by cases insert <;> grind) hx = some (ctx', op) ∧ LegacyAllocationSafe ctx' := by
  obtain ⟨out, op, hc, hs⟩ := (allocation_safe_iff.mp h).createOp_total
    (ts := ts) (insert := insert) (block := block) hx code props hb hv hr hp
    (distinct_of_single_region hn) bs hsucc
  exact ⟨out, op, hc, allocation_safe_iff.mpr hs⟩

#print axioms allocation_safe_iff
#print axioms legacy_initOpRegions_total
#print axioms legacy_createOp_total
#print axioms Veir.initOpRegions_suffix_total
#print axioms Veir.AllocationSafe.createOp_total

end AllocationGeneralizationAudit
