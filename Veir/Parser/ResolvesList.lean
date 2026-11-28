import Std

theorem List.map_eq_self_iff {f : α → α} {xs : List α} :
    xs.map f = xs ↔ ∀ x ∈ xs, f x = x := by
  simpa only [List.map_id, id_eq] using (List.map_inj_left (f := f) (g := id) (l := xs))

/-! Pointwise relations between equally long lists, shared by name resolution and lowering. -/

namespace Veir.NameResolutionSketch

/-- Pointwise resolution of equally long lists. -/
inductive ResolvesList (R : α → β → Prop) : List α → List β → Prop where
  | nil : ResolvesList R [] []
  | cons : R a b → ResolvesList R as bs → ResolvesList R (a :: as) (b :: bs)

namespace ResolvesList

universe u v w z
variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type z} {R : α → β → Prop}

@[simp] theorem nil_left_iff : ResolvesList R [] ys ↔ ys = [] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil

@[simp] theorem nil_right_iff : ResolvesList R xs [] ↔ xs = [] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil

@[simp] theorem cons_iff : ResolvesList R (x :: xs) (y :: ys) ↔ R x y ∧ ResolvesList R xs ys := by
  constructor
  · intro h; cases h with | cons hr ht => exact ⟨hr, ht⟩
  · rintro ⟨hr, ht⟩; exact .cons hr ht

/-- Compose pointwise relations using a rule for each related triple. -/
theorem trans {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop}
    (h : ResolvesList R as bs) (h' : ResolvesList S bs cs)
    (step : ∀ a b c, R a b → S b c → T a c) : ResolvesList T as cs := by
  induction h generalizing cs with
  | nil => cases h'; exact .nil
  | cons hr ht ih => cases h' with | cons hs htail => exact .cons (step _ _ _ hr hs) (ih htail)

theorem length_eq (h : ResolvesList R xs ys) : xs.length = ys.length := by
  induction h <;> simp_all

theorem getElem (h : ResolvesList R xs ys) (k : Nat) (hk : k < xs.length) :
    R xs[k] (ys[k]'(ResolvesList.length_eq h ▸ hk)) := by
  induction h generalizing k with
  | nil => simp at hk
  | cons _ _ ih => cases k <;> simp_all

theorem of_zip {xs : List α} {ys : List β} (hl : xs.length = ys.length) (h : ∀ p ∈ xs.zip ys, R p.1 p.2) :
    ResolvesList R xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys => simp at hl h; exact .cons h.1 (ih hl fun p hp => h.2 _ _ hp)

theorem rel_of_mem_zip {p : α × β} (h : ResolvesList R xs ys) (hp : p ∈ xs.zip ys) : R p.1 p.2 := by
  induction h <;> simp_all; grind

theorem of_getElem {xs : List α} {ys : List β} (hl : xs.length = ys.length)
    (h : ∀ k (h₁ : k < xs.length) (h₂ : k < ys.length), R xs[k] ys[k]) : ResolvesList R xs ys :=
  ResolvesList.of_zip hl fun p hp => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    simpa using h k (by simp at hk; omega) (by simp at hk; omega)

theorem getElem? (h : ResolvesList R xs ys) {i : Nat}
    (hx : xs[i]? = some x) (hy : ys[i]? = some y) : R x y := by
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨_, hy⟩ := List.getElem?_eq_some_iff.mp hy
  simpa [hx, hy] using h.getElem i hi

theorem of_getElem? (hl : xs.length = ys.length)
    (h : ∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → R x y) : ResolvesList R xs ys :=
  of_getElem hl fun i hi hj => h i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)

theorem zip_snd (h : ResolvesList R xs ys) : (xs.zip ys).map Prod.snd = ys :=
  List.map_snd_zip (Nat.le_of_eq h.length_eq.symm)

theorem flip (h : ResolvesList R xs ys) : ResolvesList (fun y x => R x y) ys xs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih

theorem mem_right (h : ResolvesList R xs ys) (hy : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp at hy
  | cons hr _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨x, hx, hr⟩ := ih hy; exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩

theorem mem_left (h : ResolvesList R xs ys) (hx : x ∈ xs) : ∃ y ∈ ys, R x y :=
  h.flip.mem_right hx

/-- Strengthen each related pair using its occurrence in the two lists. -/
theorem imp (h : ResolvesList R xs ys) {S : α → β → Prop}
    (ht : ∀ x y, (x, y) ∈ xs.zip ys → R x y → S x y) : ResolvesList S xs ys :=
  of_zip h.length_eq fun p hp => ht p.1 p.2 hp (h.rel_of_mem_zip hp)

theorem imp_left (h : ResolvesList R xs ys) {S : α → β → Prop}
    (ht : ∀ x y, x ∈ xs → R x y → S x y) : ResolvesList S xs ys :=
  h.imp fun x y hm => ht x y (List.of_mem_zip hm).1

theorem imp_right (h : ResolvesList R xs ys) {S : α → β → Prop}
    (ht : ∀ x y, y ∈ ys → R x y → S x y) : ResolvesList S xs ys :=
  h.imp fun x y hm => ht x y (List.of_mem_zip hm).2

theorem and_of_mem_zip (h : ResolvesList R xs ys) {S : α → β → Prop}
    (hz : ∀ x y, (x, y) ∈ xs.zip ys → S x y) :
    ResolvesList (fun x y => R x y ∧ S x y) xs ys :=
  h.imp fun x y hm hr => ⟨hr, hz x y hm⟩

@[simp] theorem map_left_iff {R : γ → β → Prop} {g : α → γ} :
    ResolvesList R (xs.map g) ys ↔ ResolvesList (fun x y => R (g x) y) xs ys := by
  induction xs generalizing ys <;> cases ys <;> simp_all

@[simp] theorem map_right_iff {R : α → γ → Prop} {f : β → γ} :
    ResolvesList R xs (ys.map f) ↔ ResolvesList (fun x y => R x (f y)) xs ys := by
  constructor <;> intro h
  · exact (map_left_iff.mp h.flip).flip
  · exact (map_left_iff.mpr h.flip).flip

theorem map_right {R : α → γ → Prop} {S : α → δ → Prop} {f : γ → δ}
    (h : ResolvesList R as bs) (hf : ∀ a b, b ∈ bs → R a b → S a (f b)) : ResolvesList S as (bs.map f) :=
  map_right_iff.mpr (h.imp_right hf)

theorem map {S : γ → δ → Prop} {g : α → γ} {f : β → δ} (h : ResolvesList R xs ys)
    (hs : ∀ x y, R x y → S (g x) (f y)) : ResolvesList S (xs.map g) (ys.map f) :=
  map_left_iff.mpr (map_right_iff.mpr (h.imp fun x y _ => hs x y))

theorem of_zipIdx {xs : List α} (h : ResolvesList (fun x y => R x.1 y) (xs.zipIdx k) ys) :
    ResolvesList R xs ys := by
  simpa using (map_left_iff.mpr h : ResolvesList R ((xs.zipIdx k).map Prod.fst) ys)

theorem map_eq {f : α → γ} {g : β → γ} (h : ResolvesList R xs ys)
    (he : ∀ x y, R x y → f x = g y) : xs.map f = ys.map g := by
  induction h with
  | nil => rfl
  | cons hr _ ih => simp [he _ _ hr, ih]

theorem eq_map {g : α → β} (h : ResolvesList (fun x y => y = g x) xs ys) : ys = xs.map g := by
  simpa using (h.map_eq (f := g) (g := id) fun _ _ he => he.symm).symm

theorem mapM_iff (f : α → Option β) (R : α → β → Prop)
    (h : ∀ a b, f a = some b ↔ R a b) (xs : List α) (ys : List β) :
    xs.mapM f = some ys ↔ ResolvesList R xs ys := by
  induction xs generalizing ys <;> cases ys <;>
    simp_all [List.mapM_cons, Option.bind_eq_some_iff]

theorem mapM_ok {g : α → Except ε β} {P : α → β → Prop} :
    ∀ {xs : List α}, (∀ x ∈ xs, ∃ y, g x = .ok y ∧ P x y) → ∃ ys, xs.mapM g = .ok ys ∧ ResolvesList P xs ys
  | [], _ => ⟨[], rfl, .nil⟩
  | x :: xs, h => by
    obtain ⟨y, hy, hp⟩ := h x (by simp)
    obtain ⟨ys, hys, hr⟩ := mapM_ok (xs := xs) fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨y :: ys, ?_, .cons hp hr⟩
    rw [List.mapM_cons, hy]
    change (List.cons y <$> xs.mapM g) = .ok (y :: ys)
    rw [hys]; rfl

theorem mapM_ok' {g : α → Except ε β} {xs : List α} {Q : List β → Prop} (P : α → β → Prop) (h : ∀ x ∈ xs, ∃ y, g x = .ok y ∧ P x y)
    (hq : ∀ ys, ResolvesList P xs ys → Q ys) : ∃ ys, xs.mapM g = .ok ys ∧ Q ys :=
  let ⟨ys, hok, hr⟩ := mapM_ok h; ⟨ys, hok, hq ys hr⟩

theorem toArray_mapM {f : α → Option β} (h : ResolvesList (fun a b => f a = some b) xs ys) :
    xs.toArray.mapM f = some ys.toArray := by
  induction h <;> simp_all

theorem append (h : ResolvesList R a b) (h' : ResolvesList R c d) :
    ResolvesList R (a ++ c) (b ++ d) := by
  induction h <;> simp_all

theorem split (h : ResolvesList R (a ++ b) (c ++ d)) (hl : a.length = c.length) :
    ResolvesList R a c ∧ ResolvesList R b d := by
  induction a generalizing c with
  | nil => cases c <;> simp_all
  | cons x a ih =>
    cases c with
    | nil => simp at hl
    | cons y c => cases h with | cons hr ht => exact (ih ht (by simpa using hl)).imp_left (.cons hr)

theorem flatten {xs : List (List α)} {ys : List (List β)}
    (h : ResolvesList (ResolvesList R) xs ys) : ResolvesList R xs.flatten ys.flatten := by
  induction h <;> simp_all [ResolvesList.append]

theorem unflatten {xs : List (List α)} {ys : List (List β)}
    (hl : xs.map List.length = ys.map List.length) (h : ResolvesList R xs.flatten ys.flatten) :
    ResolvesList (ResolvesList R) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq, List.flatten_cons] at hl h
      exact (ResolvesList.split h hl.1).elim fun a b => .cons a (ih hl.2 b)

theorem zip3 {S : α → γ → Prop} {T U : β → γ → Prop} (h₁ : ResolvesList R xs ys)
    (h₂ : ResolvesList S xs zs) (h : ResolvesList T ys zs)
    (hU : ∀ x y z, x ∈ xs → R x y → S x z → T y z → U y z) : ResolvesList U ys zs := by
  induction h₁ generalizing zs with
  | nil => cases h₂; exact .nil
  | cons hr _ ih =>
    cases h₂ with | cons hs ht => cases h with | cons hu hv =>
      exact .cons (hU _ _ _ List.mem_cons_self hr hs hu)
        (ih ht hv fun x y z hx => hU x y z (List.mem_cons_of_mem _ hx))

theorem member3 {S : α → γ → Prop} {T : β → γ → Prop} (h₁ : ResolvesList R xs ys)
    (h₂ : ResolvesList S xs zs) (h : ResolvesList T ys zs) (hx : x ∈ xs) :
    ∃ y z, R x y ∧ S x z ∧ T y z := by
  induction h₁ generalizing zs with
  | nil => simp at hx
  | cons hr _ ih =>
    cases h₂ with | cons hs ht => cases h with | cons hu hv =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, _, hr, hs, hu⟩
      · exact ih ht hv hx

theorem mem_zip {S : α → γ → Prop} (h₁ : ResolvesList R xs ys) (h₂ : ResolvesList S xs zs)
    (h : (y, z) ∈ ys.zip zs) : ∃ x, R x y ∧ S x z := by
  induction h₁ generalizing zs with
  | nil => simp at h
  | cons hr _ ih =>
    cases h₂ with | cons hs ht =>
      rcases List.mem_cons.mp h with he | h
      · cases he; exact ⟨_, hr, hs⟩
      · exact ih ht h

end ResolvesList
end Veir.NameResolutionSketch
