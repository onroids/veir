import Experiment.LLVM.Growth

/-! A small proof rule for the pure append-only emitter. A completed block is
fixed while checking its prefixes, so at-use result paths can be read there.
This is internal proof plumbing, not a source-domain or frontend specification. -/

namespace Veir.SkeletonPrototype.LLVMExpansion

def Checked (final : Array Op) (safe : Op → Prop) (post : α → Prop) (m : EmitM α) : Prop :=
  ∀ s a t, m.run s = .ok (a, t) → (∃ tail, final = t ++ tail) →
    (∀ op ∈ s, safe op) → post a ∧ ∀ op ∈ t, safe op

theorem Checked.pure (hp : post a) : Checked final safe post (pure a) := by
  intro s b t h _ hs
  cases h
  exact ⟨hp, hs⟩

theorem Checked.throw : Checked final safe post (throw err) := by
  intro s a t h
  cases h

theorem Checked.bind {m : EmitM α} {k : α → EmitM β}
    (hm : Checked final safe first m)
    (hk : ∀ a, first a → Checked final safe post (k a))
    (hg : ∀ a, Grows (k a)) : Checked final safe post (m >>= k) := by
  intro s b u h ⟨ending, hfinal⟩ hs
  obtain ⟨a, t, h₁, h₂⟩ := emit_bind_ok.mp h
  obtain ⟨step, he⟩ := hg a t b u h₂
  have ht : ∃ tail, final = t ++ tail :=
    ⟨step ++ ending, by simp only [hfinal, he, Array.append_assoc]⟩
  obtain ⟨ha, ht⟩ := hm s a t h₁ ht hs
  exact hk a ha t b u h₂ ⟨ending, hfinal⟩ ht

theorem Checked.appendOp (hop : safe op) : Checked final safe (fun _ => True) (appendOp op) := by
  intro s a t h _ hs
  cases h
  refine ⟨trivial, ?_⟩
  intro x hx
  rcases Array.mem_push.mp hx with hx | rfl
  · exact hs x hx
  · exact hop

theorem Checked.forM {xs : List α} {k : α → EmitM Unit}
    (h : ∀ x ∈ xs, Checked final safe (fun _ => True) (k x))
    (hg : ∀ x ∈ xs, Grows (k x)) : Checked final safe (fun _ => True) (xs.forM k) := by
  induction xs with
  | nil => exact Checked.pure trivial
  | cons x xs ih =>
    rw [List.forM_eq_forM, List.forM_cons]
    exact (h x (by simp)).bind
      (fun _ _ => ih (by intro y hy; exact h y (by simp [hy]))
        (by intro y hy; exact hg y (by simp [hy])))
      (fun _ => Grows.forM (by intro y hy; exact hg y (by simp [hy])))

theorem Checked.mapM {xs : List α} {k : α → EmitM β}
    (h : ∀ x ∈ xs, Checked final safe post (k x))
    (hg : ∀ x ∈ xs, Grows (k x)) :
    Checked final safe (fun ys => ∀ y ∈ ys, post y) (xs.mapM k) := by
  induction xs with
  | nil => exact Checked.pure (by simp)
  | cons x xs ih =>
    rw [List.mapM_cons]
    apply (h x (by simp)).bind
    · intro y hy
      apply (ih (by intro z hz; exact h z (by simp [hz]))
        (by intro z hz; exact hg z (by simp [hz]))).bind
      · intro ys hys
        exact Checked.pure (by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hy
          · exact hys z hz)
      · intro ys; exact Grows.pure (y :: ys)
    · intro y
      exact (Grows.mapM (by intro z hz; exact hg z (by simp [hz]))).bind
        (fun ys => Grows.pure (y :: ys))

end Veir.SkeletonPrototype.LLVMExpansion
