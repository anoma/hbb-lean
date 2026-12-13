import ModalDistribution.LowerBound.HBB4Analysis.ZeroBudgetBatch

/-! # Exact row-depth tests for histories of initial worlds

Canonical exposure histories can be formed from two empty-past worlds for
every exposed participant. Their possible times are the empty history and the
whole history. These lemmas reduce their advertised budget condition to row
comparisons between finitely many actual initial worlds and final observers.
-/

namespace ModalDistribution.LowerBound.InitialHistoryDepth

open ModalDistribution.Logic ModalDistribution.Examples.ThyHBB4
open scoped PreHistory

variable {S : Signature} {P : Type} [Nonempty P]

def Initial (H : PreHistory P S.EventType) : Prop :=
  ∀ w ∈ H, w.time = PreHistory.empty

omit [Nonempty P] in
theorem possible {H : PreHistory P S.EventType} (initial : Initial H)
    {h : PreHistory P S.EventType} (hp : h ⪯ H) :
    h = PreHistory.empty ∨ h = H := by
  rcases hp with ⟨p, e, hm⟩ | he
  · exact Or.inl (initial (p, e, h) hm)
  · exact Or.inr he

theorem at_most_one {M : Model S P} (initial : Initial M.history.val)
    (R : World P S.EventType → S.Value → S.Value → Prop) (a : S.Value) :
    maxDepth M R a ≤ 1 := by
  apply Classical.byContradiction
  intro large
  have h0 : 0 < maxDepth M R a + 1 := by omega
  have h1 : 1 < maxDepth M R a + 1 := by omega
  have h2 : 2 < maxDepth M R a + 1 := by omega
  obtain ⟨ws, poss, chain, _⟩ := maxDepth_attained M R a
  have step01 := chain ⟨0, h0⟩ ⟨1, h1⟩ (by show (0 : Nat) < 1; omega)
  have step12 := chain ⟨1, h1⟩ ⟨2, h2⟩ (by show (1 : Nat) < 2; omega)
  have last : (ws ⟨2, h2⟩).time = M.history.val := by
    rcases possible initial (poss ⟨2, h2⟩) with he | he
    · change ws ⟨1, h1⟩ ∈ (ws ⟨2, h2⟩).time at step12
      rw [he] at step12
      cases step12
    · exact he
  have member : ws ⟨1, h1⟩ ∈ M.history.val := last ▸ step12
  have empty := initial _ member
  change ws ⟨0, h0⟩ ∈ (ws ⟨1, h1⟩).time at step01
  rw [empty] at step01
  cases step01

/-- At most one row change is possible. It is absent exactly when every
actual initial row agrees with every final observer row. -/
theorem zero_iff {M : Model S P} (initial : Initial M.history.val)
    (correlationSymb : S.PredSymb) (a : S.Value) :
    maxDepth M (Correlated M correlationSymb) a = 0 ↔
      ∀ u ∈ M.history.val, ∀ p,
        correlationRow (Correlated M correlationSymb) a u =
          correlationRow (Correlated M correlationSymb) a (finalWorld M p) := by
  constructor
  · intro zero u hu p
    exact HBB4.ZeroBudgetBatch.row_eq_of_depth_zero zero (M.time_le_of_mem hu)
      (PreHistory.happensBeforeEq_refl _) hu
  · intro rows
    apply Classical.byContradiction
    intro nonzero
    have h0 : 0 < maxDepth M (Correlated M correlationSymb) a + 1 := by omega
    have h1 : 1 < maxDepth M (Correlated M correlationSymb) a + 1 := by omega
    obtain ⟨ws, poss, chain, different⟩ := maxDepth_attained M (Correlated M correlationSymb) a
    have before := chain ⟨0, h0⟩ ⟨1, h1⟩ (by show (0 : Nat) < 1; omega)
    have final : (ws ⟨1, h1⟩).time = M.history.val := by
      rcases possible initial (poss ⟨1, h1⟩) with he | he
      · change ws ⟨0, h0⟩ ∈ (ws ⟨1, h1⟩).time at before
        rw [he] at before
        cases before
      · exact he
    have member : ws ⟨0, h0⟩ ∈ M.history.val := final ▸ before
    have same := rows _ member (ws ⟨1, h1⟩).place
    have endRow : correlationRow (Correlated M correlationSymb) a (ws ⟨1, h1⟩) =
        correlationRow (Correlated M correlationSymb) a (finalWorld M (ws ⟨1, h1⟩).place) := by
      funext b
      change (⟨correlationSymb, [a, b]⟩ ∈ M.predInterp (ws ⟨1, h1⟩).place (ws ⟨1, h1⟩).time) = _
      rw [final]
      rfl
    exact different ⟨0, h0⟩ ⟨1, h1⟩ (by show (0 : Nat) < 1; omega) (same.trans endRow.symm)

theorem budget_iff {M : Model S P} (initial : Initial M.history.val)
    (correlationSymb : S.PredSymb) (a : S.Value) (budget : Nat) :
    maxDepth M (Correlated M correlationSymb) a ≤ budget ↔
      (budget = 0 → ∀ u ∈ M.history.val, ∀ p,
        correlationRow (Correlated M correlationSymb) a u =
          correlationRow (Correlated M correlationSymb) a (finalWorld M p)) := by
  constructor
  · intro bound zero
    apply (zero_iff initial correlationSymb a).mp
    omega
  · intro rows
    by_cases zero : budget = 0
    · rw [zero, (zero_iff initial correlationSymb a).mpr (rows zero)]
      exact Nat.le_refl _
    · exact Nat.le_trans (at_most_one initial _ a) (by omega)

end ModalDistribution.LowerBound.InitialHistoryDepth
