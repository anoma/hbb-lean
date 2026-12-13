import ModalDistribution.LowerBound.BallotRecovery.BallotRecovery
import ModalDistribution.Logic.Semantics

/-!
# Ballot recovery: Agreement in the vocabulary of the framework

`BR.agreement` is stated on a history. Here it is restated for a model, in the
shape of `Protocol.Agreement` (`Statement.lean`): two learners correlated at the
end of time do not both have delivery events for different values.

The assumptions on the environment are read off the model (`ModelEnv`): the
quorum `Q l` used by the rules is a quorum of `l` in the model; at the end of
time, correlation is "equal, or both in the common row"; and the framework's
`⋈seq` holds there, which gives the participant common to two quorums.
-/

namespace ModalDistribution.LowerBound.BR

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open scoped Formula PreHistory

set_option autoImplicit false

variable {S : Signature.{0}} {P : Type} [Nonempty P]

/-- The assumptions of `BR.Env`, as properties of a model. -/
structure ModelEnv (M : Model S P) (corr : S.PredSymb) (Q : S.Value → Set P)
    (row : PreHistory P S.EventType → S.Value → Prop) : Prop where
  /-- At most one participant is ever exposed. -/
  one : ∀ p q : P, ¬ isSequential (Event := S.EventType) p M.history.val →
    ¬ isSequential (Event := S.EventType) q M.history.val → p = q
  /-- The quorum the rules speak of is a quorum of the learner. -/
  quorum : ∀ l, Q l ∈ (M.learner l).quorums
  /-- At the end, two learners are correlated when they are equal or both in the
  common row. -/
  corrRow : ∀ (p : P) (a b : S.Value), Correlated M corr (finalWorld M p) a b ↔
    a = b ∨ (row M.history.val a ∧ row M.history.val b)
  /-- `⋈seq` at the end: quorums of correlated learners share a sequential
  participant. -/
  corrSeq : ∀ (p : P) {a b : S.Value}, Correlated M corr (finalWorld M p) a b →
    (⟪finalWorld M p⟫ ⊨[M] ♢ᶠ[[a, b]] Formula.seq)
  /-- The common row only shrinks. -/
  rowAnti : ∀ {V V' : PreHistory P S.EventType} {l : S.Value}, V ⊆ V' → row V' l → row V l

theorem ModelEnv.toEnv {M : Model S P} {corr : S.PredSymb} {Q : S.Value → Set P}
    {row : PreHistory P S.EventType → S.Value → Prop} (h : ModelEnv M corr Q row) :
    Env Q row M.history where
  one := h.one
  rowAnti := h.rowAnti
  meet := by
    intro a b hab
    obtain ⟨p⟩ := (inferInstance : Nonempty P)
    have hs := h.corrSeq p ((h.corrRow p a b).mpr hab)
    change Sat.check M (fun p' => isSequential (Event := S.EventType) p' M.history.val)
      [a, b] Set.univ at hs
    obtain ⟨n, hn, hseq⟩ := hs (Q a) (h.quorum a) (Q b) (h.quorum b)
    exact ⟨n, hn.1.2, hn.2, hseq⟩

/-- **Agreement, for a model.** If the history of `M` satisfies the BR rules and
`M` meets the assumptions on the environment, then learners correlated at the
end of time do not deliver different values. -/
theorem agreement_model (σ : Symbols S) {M : Model S P} {corr : S.PredSymb}
    {Q : S.Value → Set P} {row : PreHistory P S.EventType → S.Value → Prop}
    (hR : Rules σ Q row M.history) (hE : ModelEnv M corr Q row) {a b v u : S.Value}
    (hab : ∀ p, Correlated M corr (finalWorld M p) a b)
    (hv : Occurs M (Formula.ofEvent (σ.deliver a v)))
    (hu : Occurs M (Formula.ofEvent (σ.deliver b u))) : v = u := by
  obtain ⟨p⟩ := (inferInstance : Nonempty P)
  obtain ⟨t, ht, hsat⟩ := hv
  obtain ⟨t', ht', hsat'⟩ := hu
  exact agreement_events hR hE.toEnv ((hE.corrRow p a b).mp (hab p)) ht ht'
    ((Sat.ofEvent M t _).mp hsat).1 ((Sat.ofEvent M t' _).mp hsat').1

end ModalDistribution.LowerBound.BR
