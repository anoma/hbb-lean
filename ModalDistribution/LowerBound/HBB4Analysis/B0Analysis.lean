import ModalDistribution.LowerBound.HBB4Analysis.HBB4Protocol
import ModalDistribution.LowerBound.FuseLowerBound.OneRound
import ModalDistribution.Examples.ThyHBB4C.Semantics

/-!
# Constant-correlation HBB4 prefixes

The finite-fuse completion obstruction needs changing correlation rows. With
total constant correlation, every vote in a valid prefix has the same value,
regardless of rank or target. These facts concern the original backward rules
and environment; they assume neither fairness nor fair completion.
-/

namespace ModalDistribution.LowerBound.HBB4.ZeroBudget

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable {σ : ProtocolSignature S} {M : Model S P}

/-- At constant total correlation, all votes in a backward-valid environment
agree, without a fairness assumption. -/
theorem votes_agree (hdist : DistinctSymbols σ)
    (hb : BackwardRules M σ) (he : Env σ M)
    (hκ : corrOf σ.toBase M = κTop)
    {a b v u : S.Value} {n k : Nat}
    (hv : Occurs M (σ.vote a v n)) (hu : Occurs M (σ.vote b u k)) : v = u := by
  classical
  let N := stripLive σ M
  have hN : ProtocolVM N σ := toVM (stripLive_backward hdist hb) (stripLive_env he)
    ⟨stripLive_thyLive M, stripLive_forward M⟩
  have hκN : corrOf σ.toBase N = κTop := (stripLive_corrOf M).trans hκ
  let w : World P S.EventType := finalWorld N (Classical.ofNonempty)
  have hzero : maxDepth N (Correlated N σ.correlationSymb) a = 0 := by
    apply maxDepth_eq_zero_of_constant
    intro e f
    funext c
    exact propext ⟨fun _ => correlated_of_top hκN f a c,
      fun _ => correlated_of_top hκN e a c⟩
  apply Classical.byContradiction
  intro hne
  have hlt := VM.conflicting_rank_lt hN (w := w) (PreHistory.happensBeforeEq_refl _)
    (correlated_of_top hκN w a a) (correlated_of_top hκN w a b) hne
    (by rw [hzero]; exact Nat.zero_le n) hv hu
  rw [hzero] at hlt
  omega

/-- A value with any vote is uncontested at every world when correlation is
constant and total. In particular there is no stale conflicting-vote obligation
of the kind used in `CompletionAnalysis.lean`. -/
theorem uoo_of_vote (hdist : DistinctSymbols σ)
    (hb : BackwardRules M σ) (he : Env σ M)
    (hκ : corrOf σ.toBase M = κTop)
    {a v : S.Value} {n : Nat} (hv : Occurs M (σ.vote a v n))
    (w : World P S.EventType) (l : S.Value) :
    UncontestedOrOutranked M σ w l v := by
  intro b u k _ hne ho
  obtain ⟨t, _, ht⟩ := ho
  have hu : Occurs M (σ.vote b u k) := ⟨t, (ofEvent_iff.mp ht).2, ht⟩
  exact False.elim (hne (votes_agree hdist hb he hκ hu hv))

/-- An echo certificate at the end agrees with every vote. This supplies the
other `UoO` case needed by finite completion at constant total correlation. -/
theorem echo_certificate_agrees_vote (hdist : DistinctSymbols σ)
    (hb : BackwardRules M σ) (he : Env σ M)
    (hκ : corrOf σ.toBase M = κTop)
    {a b v u : S.Value} {n : Nat}
    (hv : ⊨[M] σ.echoCertificate a v) (hu : Occurs M (σ.vote b u n)) : v = u := by
  classical
  let N := stripLive σ M
  have hN : ProtocolVM N σ := toVM (stripLive_backward hdist hb) (stripLive_env he)
    ⟨stripLive_thyLive M, stripLive_forward M⟩
  have hκN : corrOf σ.toBase N = κTop := (stripLive_corrOf M).trans hκ
  let p : P := Classical.ofNonempty
  let w : World P S.EventType := finalWorld N p
  have hw : w.time ⪯ N.history.val := PreHistory.happensBeforeEq_refl _
  have hvN : ⟪w⟫ ⊨[N] σ.echoCertificate a v := hv p
  obtain ⟨U⟩ := minimal_vote hN.toBaseProtocol hw (correlated_of_top hκN w a b)
    (Nat.zero_le n) hu
  have huN : ⟪w⟫ ⊨[N] σ.echoCertificate U.target u := by
    rcases hN.vote0? (predecessor_possible hw U.before) U.vote with hc | ⟨s, m, _, ho⟩
    · exact quorum_lift hw U.before hc
    · obtain ⟨t, ht, htv⟩ := observedAt_iff.mpr ho
      exact False.elim (U.minimal t ht s m (correlated_of_top hκN w a s) (Nat.zero_le m) htv)
  obtain ⟨e, f, hew, hfw, hep, hev, hfu, horder⟩ := quorum_pair hN.toBaseProtocol hw
    (correlated_of_top hκN w a U.target) hvN huN
  rcases horder with hef | hfe | rfl
  · exact (hN.echoNE (predecessor_possible hw hfw) hfu
      ((Sat.past N f _).mpr ⟨e, hef, hep, hev⟩)).symm
  · exact hN.echoNE (predecessor_possible hw hew) hev
      ((Sat.past N e _).mpr ⟨f, hfe, hep.symm, hfu⟩)
  · exact echo_value_eq hev hfu

/-- info: 'ModalDistribution.LowerBound.HBB4.ZeroBudget.votes_agree' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms votes_agree

/-- info: 'ModalDistribution.LowerBound.HBB4.ZeroBudget.echo_certificate_agrees_vote' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms echo_certificate_agrees_vote

end ModalDistribution.LowerBound.HBB4.ZeroBudget
