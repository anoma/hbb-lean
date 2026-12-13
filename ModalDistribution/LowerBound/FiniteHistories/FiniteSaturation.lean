import ModalDistribution.Core.Tactics

/-!
# Finite saturation without a bound on history length

Only the list of obligations is finite. Each extension preserves all discharged
obligations and discharges one that was missing. The extension may add any
finite number of auxiliary worlds. A maximal number of discharged list entries
therefore yields a state with every enabled obligation discharged.
-/

namespace ModalDistribution.LowerBound.FiniteSaturation

attribute [local instance] Classical.propDecidable

variable {A State : Type}

noncomputable def count (seen : A → Prop) : List A → Nat := by
  classical
  exact fun xs => (xs.filter (fun a => decide (seen a))).length

theorem count_nil (seen : A → Prop) : count seen [] = 0 := rfl

theorem count_cons (seen : A → Prop) (a : A) (xs : List A) :
    count seen (a :: xs) = (if seen a then 1 else 0) + count seen xs := by
  classical
  by_cases h : seen a <;> simp [count, h, Nat.add_comm]

theorem count_le_length (seen : A → Prop) (xs : List A) : count seen xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    classical
    rw [count_cons]
    simp only [List.length_cons]
    split <;> omega

theorem count_mono {seen seen' : A → Prop} (h : ∀ a, seen a → seen' a) (xs : List A) :
    count seen xs ≤ count seen' xs := by
  classical
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    rw [count_cons, count_cons]
    by_cases ha : seen a
    · rw [ite_eq_left ha, ite_eq_left (h a ha)]
      omega
    · rw [ite_eq_right ha]
      split <;> omega

theorem count_strict {seen seen' : A → Prop} (h : ∀ a, seen a → seen' a)
    {xs : List A} {a : A} (ha : a ∈ xs) (hnew : seen' a) (hold : ¬ seen a) :
    count seen xs < count seen' xs := by
  classical
  induction xs with
  | nil => cases ha
  | cons b xs ih =>
    rw [count_cons, count_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [ite_eq_right hold, ite_eq_left hnew]
      have := count_mono h xs
      omega
    · have := ih ha
      by_cases hb : seen b
      · rw [ite_eq_left hb, ite_eq_left (h b hb)]
        omega
      · rw [ite_eq_right hb]
        split <;> omega

/-- A nonempty family of natural numbers with a uniform finite upper bound
attains a maximum. No finiteness assumption on the index type is needed. -/
theorem bounded_max (good : State → Prop) (rank : State → Nat)
    (hne : ∃ s, good s) (n : Nat) (hbound : ∀ s, good s → rank s ≤ n) :
    ∃ s, good s ∧ ∀ t, good t → rank t ≤ rank s := by
  classical
  induction n with
  | zero =>
    obtain ⟨s, hs⟩ := hne
    exact ⟨s, hs, fun t ht => by have := hbound t ht; omega⟩
  | succ n ih =>
    by_cases hmax : ∃ s, good s ∧ rank s = n + 1
    · obtain ⟨s, hs, he⟩ := hmax
      exact ⟨s, hs, fun t ht => by rw [he]; exact hbound t ht⟩
    · apply ih
      intro s hs
      have h := hbound s hs
      have hne : rank s ≠ n + 1 := fun he => hmax ⟨s, hs, he⟩
      omega

/-- Finite obligations plus monotone progress imply a saturated good state.
`enabled` need not be monotone. -/
theorem exists_saturated (allowed : List A) (good : State → Prop)
    (seen enabled : State → A → Prop) (hne : ∃ s, good s)
    (advance : ∀ s, good s → ∀ a ∈ allowed, enabled s a → ¬ seen s a →
      ∃ t, good t ∧ (∀ b, seen s b → seen t b) ∧ seen t a) :
    ∃ s, good s ∧ ∀ a ∈ allowed, enabled s a → seen s a := by
  classical
  obtain ⟨s, hs, hmax⟩ := bounded_max good (fun s => count (seen s) allowed) hne
    allowed.length (fun s _ => count_le_length (seen s) allowed)
  refine ⟨s, hs, ?_⟩
  intro a ha hen
  apply Classical.byContradiction
  intro hnot
  obtain ⟨t, ht, hmono, hnew⟩ := advance s hs a ha hen hnot
  have hlt := count_strict hmono ha hnew hnot
  have hle := hmax t ht
  omega

end ModalDistribution.LowerBound.FiniteSaturation
