import ModalDistribution.LowerBound.HBB4Analysis.StableFairness

/-!
# Liveness of decision-rank votes

These lemmas support a separate protocol whose delivery event is a decision-rank
vote. Its cascade theorem explicitly assumes dissemination of every event tuple,
including tuples performed by non-live participants. This is stronger than
`ThyLive` and is not a result for the weak-network reading of the depth question.
-/

namespace ModalDistribution.LowerBound.HBB4.Early

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable {M : Model S P} {σ : ThyHBB4C.ProtocolSignature S}

/-- Every live participant observes every actual event tuple, including those
performed by participants that are not live. -/
def FullObservation (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S) : Prop :=
  ∀ p, (⟪finalWorld M p⟫ ⊨[M] σ.live) →
    ∀ s ∈ M.history.val, ∀ E : S.EventType, s.event = .some E →
      ∃ t ∈ M.history.val, t.place = p ∧ s ≪ t

/-- If every live participant casts round zero, then all of them reach the
decision rank whenever a live quorum is available and final `UoO` holds. -/
theorem vote_of_live_zero (h : Stable.ProtocolRules M σ) {l v : S.Value}
    (hLiveQuorum : ∃ Q ∈ (M.learner l).quorums,
      ∀ p ∈ Q, ⟪finalWorld M p⟫ ⊨[M] σ.live)
    (huoo : ∀ p, UncontestedOrOutranked M σ (finalWorld M p) l v)
    (hzero : ∀ p, (⟪finalWorld M p⟫ ⊨[M] σ.live) → OccursAt M p (σ.vote l v 0))
    (p : P) (hp : ⟪finalWorld M p⟫ ⊨[M] σ.live) :
    OccursAt M p (σ.vote l v (σ.depthBound l)) := by
  obtain ⟨Q, hQ, hQlive⟩ := hLiveQuorum
  have hzeroQ : ⊨[M] □ᶠ↓[[l]] (σ.live ∧ᶠ σ.vote l v 0) := by
    intro observer
    refine quorum_exists_iff.mpr ⟨Q, hQ, fun q hq => ?_⟩
    obtain ⟨e, he, hep, hv⟩ := hzero q (hQlive q hq)
    exact ⟨e, he, hep, Sat.and_intro M e
      (live_at_event h.thyLive (hQlive q hq) he hep) hv⟩
  cases hbound : σ.depthBound l with
  | zero => simpa only [hbound] using hzero p hp
  | succ n =>
    have hprev := Stable.capped_round_progress h hQ hQlive huoo hzeroQ n (by omega)
    have hknow := live_eventually_knows_box (M := M) (hTheory := h.thyLive)
      (hAllowed := .event _) (hQuorum := hprev)
    have hsome := Sat.imp_elim M (finalWorld M p) (hknow p) hp
    obtain ⟨t, ht, htp, hcert⟩ := (Sat.sometime M _ _).mp hsome
    have hvote := h.voteN! ht (by omega)
      (live_at_event h.thyLive hp ht htp) (huoo t.place) hcert
    obtain ⟨e, he, hep, hv⟩ := (Sat.sometime M _ _).mp hvote
    refine ⟨e, he, hep.trans htp, ?_⟩
    simpa only [hbound] using hv

/-- Happy termination at the decision vote, with the original weak knowledge
axioms and the repaired voting obligations. -/
theorem livenessOne_vote (hdist : DistinctSymbols σ) (h : Stable.ProtocolRules M σ)
    {l v : S.Value}
    (hLiveQuorum : ∃ Q ∈ (M.learner l).quorums,
      ∀ p ∈ Q, ⟪finalWorld M p⟫ ⊨[M] σ.live)
    (hUnique : UniqueOccurrence M σ.propose)
    (hObserved : ∃ e ∈ M.history.val,
      (⟪e⟫ ⊨[M] σ.live) ∧ ObservedAt M e (σ.propose v))
    (p : P) (hLive : ⟪finalWorld M p⟫ ⊨[M] σ.live) :
    OccursAt M p (σ.vote l v (σ.depthBound l)) := by
  obtain ⟨e, he, hlive, hproposal⟩ := hObserved
  have hEvent : ⊨[M] ♢ᶠ↓[[]] (σ.live ∧ᶠ ♢ᶠ↓[[]] (σ.propose v)) :=
    occurs_iff_end_diamondPast.mp ⟨e, he,
      Sat.and_intro M e hlive (observedAt_iff.mp hproposal)⟩
  obtain ⟨t, ht, hprop⟩ := hproposal
  have hKnown : Occurs M (σ.propose v) :=
    ⟨t, History.subset_of_happensBefore (H := M.history) ⟨e.place, e.event, he⟩ t ht, hprop⟩
  have huoo := Stable.uoo_unique_final hdist h.toBackwardRules
    ⟨h.toEnvRules, h.causalMonotone⟩ (l := l) hUnique hKnown
  have hpropKnow := live_eventually_knows_event (M := M) (hTheory := h.thyLive)
    (hLive := quorum_final_iff_end.mp hLiveQuorum) (hEvent := hEvent)
  have hequorum : ⊨[M] □ᶠ↓[[l]] (σ.live ∧ᶠ σ.echo v) :=
    quorum_step h.thyLive (♢ᶠ↓[[]] (σ.propose v)) (σ.echo v) l hpropKnow
      (fun {w} hw hs => Stable.echo_of_unique_proposal h hUnique hw hs)
  have hknow := live_eventually_knows_box (M := M) (hTheory := h.thyLive)
    (hAllowed := .event _) (hQuorum := hequorum)
  have hzero : ∀ q, (⟪finalWorld M q⟫ ⊨[M] σ.live) → OccursAt M q (σ.vote l v 0) := by
    intro q hq
    have hsome := Sat.imp_elim M (finalWorld M q) (hknow q) hq
    obtain ⟨t, ht, htq, hcert⟩ := (Sat.sometime M _ _).mp hsome
    have hψ := h.vote0E! ht (live_at_event h.thyLive hq ht htq) (huoo t.place) hcert
    obtain ⟨e, he, hep, hv⟩ := (Sat.sometime M _ _).mp hψ
    exact ⟨e, he, hep.trans htq, hv⟩
  exact vote_of_live_zero h hLiveQuorum huoo hzero p hLive

/-- Under explicit full observation, a decision vote suffices to start the
cascade. This extra premise supplies what a slow delivery's live quorum
intersection supplied in `Stable.livenessTwo`. -/
theorem livenessTwo_vote (hdist : DistinctSymbols σ) (h : Stable.ProtocolRules M σ)
    (hObservation : FullObservation M σ) {a b v : S.Value}
    (hCorrelation : ∀ p, Correlated M σ.correlationSymb (finalWorld M p) a b)
    (hLiveQuorum : ∃ Q ∈ (M.learner b).quorums,
      ∀ p ∈ Q, ⟪finalWorld M p⟫ ⊨[M] σ.live)
    (hVote : Occurs M (σ.vote a v (σ.depthBound a)))
    (p : P) (hLive : ⟪finalWorld M p⟫ ⊨[M] σ.live) :
    OccursAt M p (σ.vote b v (σ.depthBound b)) := by
  have huoo := Stable.uoo_decision_final hdist h.toBackwardRules
    ⟨h.toEnvRules, h.causalMonotone⟩ hCorrelation hVote
  obtain ⟨s, hs, hvote⟩ := hVote
  have hzero : ∀ q, (⟪finalWorld M q⟫ ⊨[M] σ.live) → OccursAt M q (σ.vote b v 0) := by
    intro q hq
    obtain ⟨t, ht, htq, hst⟩ := hObservation q hq s hs
      ⟨σ.voteSymb (σ.depthBound a), [a, v]⟩ (ofEvent_iff.mp hvote).1
    have hcorr := h.correlationSymm (PreHistory.happensBeforeEq_refl _) (hCorrelation t.place)
    have hobs : ⟪t⟫ ⊨[M] ♢ᶠ↓[[]] (σ.vote a v (σ.depthBound a)) :=
      observedAt_iff.mp ⟨s, hst, hvote⟩
    have hψ := h.vote0V! ht (live_at_event h.thyLive hq ht htq)
      (huoo t.place) hcorr hobs
    obtain ⟨e, he, hep, hv⟩ := (Sat.sometime M _ _).mp hψ
    exact ⟨e, he, hep.trans htq, hv⟩
  exact vote_of_live_zero h hLiveQuorum huoo hzero p hLive

end ModalDistribution.LowerBound.HBB4.Early
