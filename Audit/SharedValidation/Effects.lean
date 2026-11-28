import Veir.Parser.LLVM.Validator

namespace Veir.SharedValidationAudit

theorem mapError_bind (x : Except ε α) (k : α → Except ε β) (render : ε → δ) :
    (x >>= k).mapError render = x.mapError render >>= fun a => (k a).mapError render := by
  cases x <;> rfl

theorem mapError_mapError (x : Except ε α) (f : ε → δ) (g : δ → γ) :
    (x.mapError f).mapError g = x.mapError (g ∘ f) := by
  cases x <;> rfl

theorem foldlM_mapError (xs : List α) (F : σ → α → Except ε σ)
    (G : σ → α → Except δ σ) (render : ε → δ)
    (step : ∀ s a, (F s a).mapError render = G s a) (initial : σ) :
    (xs.foldlM F initial).mapError render = xs.foldlM G initial := by
  induction xs generalizing initial with
  | nil => rfl
  | cons a xs ih => simp only [List.foldlM_cons, mapError_bind, step, ih]

theorem forM_mapError (xs : List α) (F : α → Except ε Unit)
    (G : α → Except δ Unit) (render : ε → δ)
    (step : ∀ a, (F a).mapError render = G a) :
    (xs.forM F).mapError render = xs.forM G := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change ((F a >>= fun _ => xs.forM F).mapError render) = (G a >>= fun _ => xs.forM G)
    rw [mapError_bind, step, ih]

end Veir.SharedValidationAudit
