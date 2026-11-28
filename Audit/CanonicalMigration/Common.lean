import Audit.CanonicalMigration.OldResolver

namespace Veir.CanonicalMigration
open LLVMParserProp NameResolutionSketch

theorem mapM_map_result (f : α → Option β) (g : β → γ) (xs : List α) :
    xs.mapM (fun x => (f x).map g) = (xs.mapM f).map (List.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.mapM_cons, ih, Option.bind_map, Function.comp_def]

theorem mapM_transport {f : α → Option β} {g : α → Option γ} {c : β → γ}
    (h : ∀ x, g x = (f x).map c) (xs : List α) : xs.mapM g = (xs.mapM f).map (List.map c) := by
  rw [show g = fun x => (f x).map c from funext h, mapM_map_result]

theorem forM_congr_mem {f g : α → Except ε Unit} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : xs.forM f = xs.forM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x >>= fun _ => xs.forM f) = (g x >>= fun _ => xs.forM g)
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem forM_map_result (f : β → Except ε Unit) (g : α → β) (xs : List α) :
    (xs.map g).forM f = xs.forM (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f (g x) >>= fun _ => (xs.map g).forM f) = (f (g x) >>= fun _ => xs.forM (fun x => f (g x)))
    rw [ih]

theorem mapM_all {f : α → Option β} {xs : List α} {ys : List β} {P : β → Prop}
    (h : xs.mapM f = some ys) (step : ∀ x y, f x = some y → P y) : ∀ y ∈ ys, P y := by
  induction xs generalizing ys with
  | nil => simp at h; subst ys; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    change (f x).bind (fun y => (xs.mapM f).bind (fun rest => some (y :: rest))) = some ys at h
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, rest, hr, rfl⟩ := h
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact step _ _ hy
    · exact ih hr z hz

theorem bits_stored (ty : IntegerType) (n : Int) :
    BitVec.ofInt ty.bitwidth (IntegerAttr.normalizeValue ty n) = BitVec.ofInt ty.bitwidth n := by
  unfold IntegerAttr.normalizeValue
  split <;> simp only [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt]

theorem signed_idem (ty : LLType) (v : ResolvedValue) :
    Old.signedPhiNormalize ty (Old.signedPhiNormalize ty v) = Old.signedPhiNormalize ty v := by
  cases ty; cases v <;> simp only [Old.signedPhiNormalize, BitVec.ofInt_toInt]

theorem normalize_signed (ty : LLType) (v : ResolvedValue) :
    (Old.signedPhiNormalize ty v).normalize ty = v.normalize ty := by
  cases ty; cases v <;> simp only [Old.signedPhiNormalize, ResolvedValue.normalize]
  unfold IntegerAttr.normalizeValue
  simp only [IntegerType.signless, BitVec.ofInt_toInt]
  rfl

/-- In particular, new i1 +1 maps back to old signed i1 -1. -/
theorem recover_signed (ty : LLType) (v : ResolvedValue) :
    Old.signedPhiNormalize ty (v.normalize ty) = Old.signedPhiNormalize ty v := by
  cases ty; cases v <;> simp only [Old.signedPhiNormalize, ResolvedValue.normalize]
  rw [show ∀ w n, BitVec.ofInt w (IntegerAttr.normalizeValue (.signless w) n) = BitVec.ofInt w n
    from fun w n => bits_stored (.signless w) n]

theorem normalize_injective_on_signed {ty : LLType} {v w : ResolvedValue}
    (hv : Old.signedPhiNormalize ty v = v) (hw : Old.signedPhiNormalize ty w = w) :
    v.normalize ty = w.normalize ty ↔ v = w := by
  constructor
  · intro h
    have e := congrArg (Old.signedPhiNormalize ty) h
    simpa only [recover_signed, hv, hw] using e
  · rintro rfl; rfl

end Veir.CanonicalMigration
