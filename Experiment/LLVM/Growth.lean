import Experiment.LLVM.Success

/-! The pure operation accumulator only appends. These internal observations
are independent of source validity and will preserve definitions while later
instructions and terminators are expanded. -/

namespace Veir.SkeletonPrototype.LLVMExpansion

open LLVMParserProp NameResolutionSketch

theorem emit_bind_ok {m : EmitM α} {k : α → EmitM β} :
    (m >>= k).run s = .ok p ↔
      ∃ a t, m.run s = .ok (a, t) ∧ (k a).run t = .ok p := by
  change Except.bind (m s) (fun p => k p.1 p.2) = _ ↔ _
  cases hm : m s with
  | error err => simp [hm, StateT.run, Except.bind]
  | ok pair =>
    obtain ⟨a, t⟩ := pair
    simp [hm, StateT.run, Except.bind]
    exact ⟨fun h => ⟨a, t, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨rfl, rfl⟩, h⟩ => h⟩

def Grows (m : EmitM α) : Prop :=
  ∀ s a t, m.run s = .ok (a, t) → ∃ suffix, t = s ++ suffix

theorem Grows.pure (a : α) : Grows (pure a) := by
  intro s b t h
  cases h
  exact ⟨#[], Array.append_empty.symm⟩

theorem Grows.bind {m : EmitM α} {k : α → EmitM β}
    (hm : Grows m) (hk : ∀ a, Grows (k a)) : Grows (m >>= k) := by
  intro s b u h
  obtain ⟨a, t, h₁, h₂⟩ := emit_bind_ok.mp h
  obtain ⟨left, rfl⟩ := hm s a t h₁
  obtain ⟨right, rfl⟩ := hk a _ b u h₂
  exact ⟨left ++ right, Array.append_assoc ..⟩

theorem Grows.forM {xs : List α} {k : α → EmitM Unit}
    (h : ∀ x ∈ xs, Grows (k x)) : Grows (xs.forM k) := by
  induction xs with
  | nil => exact Grows.pure ()
  | cons x xs ih =>
    rw [List.forM_eq_forM, List.forM_cons]
    exact (h x (by simp)).bind (fun _ => ih (by intro y hy; exact h y (by simp [hy])))

theorem Grows.mapM {xs : List α} {k : α → EmitM β}
    (h : ∀ x ∈ xs, Grows (k x)) : Grows (xs.mapM k) := by
  induction xs with
  | nil => exact Grows.pure []
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact (h x (by simp)).bind (fun y =>
      (ih (by intro z hz; exact h z (by simp [hz]))).bind (fun ys => Grows.pure (y :: ys)))

theorem operand_shape (h : (operand path f defs block ty value).run s = .ok (v, t)) :
    t = s ++ literalOps ty value ∧
      (match value with
       | .ref id => lookup path f defs id = .ok v
       | .intConst _ => v = .result (block.child s.size) 0) := by
  cases value with
  | ref id =>
    simp only [operand, literalOps, Array.append_empty] at h ⊢
    change (lookup path f defs id).map (fun ref => (ref, s)) = .ok (v, t) at h
    cases hl : lookup path f defs id with
    | error => simp [hl, Except.map] at h
    | ok ref =>
      simp only [hl, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
  | intConst n =>
    cases h
    exact ⟨rfl, rfl⟩

theorem operand_grows : Grows (operand path f defs block ty value) :=
  fun _ _ _ h => ⟨_, (operand_shape h).1⟩

theorem typedOperand_grows : Grows (typedOperand path f defs block err ty value) := by
  unfold typedOperand
  apply operand_grows.bind
  intro ref s v t h
  cases value with
  | intConst => exact Grows.pure ref s v t h
  | ref id =>
    by_cases ht : f.valueType id == some ty
    · have hp : (pure ref : EmitM ValueRef).run s = .ok (v, t) := by simpa [ht] using h
      exact Grows.pure ref s v t hp
    · simp [ht, StateT.run, StateT.bind, StateT.lift, bind, throw, throwThe,
        MonadExceptOf.throw, Except.bind] at h

theorem appendOp_grows : Grows (appendOp op) := by
  intro s a t h
  cases h
  exact ⟨#[op], (Array.push_eq_append ..)⟩

theorem instruction_grows : Grows (instruction path f defs block inst) := by
  cases inst with
  | phi => exact Grows.pure ()
  | bin bin =>
    cases bin
    exact operand_grows.bind (fun _ => operand_grows.bind (fun _ => appendOp_grows))

theorem edge_grows : Grows (edge path f defs block src dst) := by
  intro s a t h
  unfold edge at h
  split at h
  · split at h
    · exact (Grows.mapM (fun _ _ => typedOperand_grows)).bind
        (fun args => Grows.pure (bodyBlock path dst, args.toArray)) s a t h
    · cases h
  · cases h

theorem terminator_grows : Grows (terminator path f defs block src term) := by
  cases term with
  | ret => exact operand_grows.bind (fun _ => appendOp_grows)
  | br => exact edge_grows.bind (fun _ => appendOp_grows)
  | condBr => exact typedOperand_grows.bind (fun _ => edge_grows.bind
      (fun _ => edge_grows.bind (fun _ => appendOp_grows)))

end Veir.SkeletonPrototype.LLVMExpansion
