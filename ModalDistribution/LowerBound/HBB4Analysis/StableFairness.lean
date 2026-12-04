import ModalDistribution.LowerBound.HBB4Analysis.HBB4Protocol

/-!
# A stable voting-obligation repair

The original forward voting rules remember a transient `UoO` guard forever.
This variant requires the guard at the final world, while retaining an actual
observation of the triggering certificate at an event of the participant.
It is a different theory from `ThyHBB4C`; its backward rules are unchanged.
-/

namespace ModalDistribution.LowerBound.HBB4.Stable

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable {M : Model S P} {σ : ThyHBB4C.ProtocolSignature S}

/-- Voting obligations use final `UoO`; their certificates must still have been
observed at an actual event of the participant. -/
structure ForwardRules (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S) : Prop where
  echo! : ∀ {w}, w.time ⪯ M.history.val → ∀ {v},
    (⟪w⟫ ⊨[M] ↕ᶠ (σ.live ∧ᶠ ♢ᶠ↓[[]] (σ.propose v))) →
    ∃ u, (⟪w⟫ ⊨[M] ↕ᶠ (σ.echo u))
  vote0E! : ∀ {t}, t ∈ M.history.val → ∀ {l v},
    (⟪t⟫ ⊨[M] σ.live) →
    UncontestedOrOutranked M σ (finalWorld M t.place) l v →
    (⟪t⟫ ⊨[M] σ.echoCertificate l v) → (⟪t⟫ ⊨[M] ↕ᶠ (σ.vote l v 0))
  vote0V! : ∀ {t}, t ∈ M.history.val → ∀ {l s v},
    (⟪t⟫ ⊨[M] σ.live) →
    UncontestedOrOutranked M σ (finalWorld M t.place) l v →
    Correlated M σ.correlationSymb (finalWorld M t.place) l s →
    (⟪t⟫ ⊨[M] ♢ᶠ↓[[]] (σ.vote s v (σ.depthBound s))) →
    (⟪t⟫ ⊨[M] ↕ᶠ (σ.vote l v 0))
  voteN! : ∀ {t}, t ∈ M.history.val → ∀ {l v n},
    n < σ.depthBound l → (⟪t⟫ ⊨[M] σ.live) →
    UncontestedOrOutranked M σ (finalWorld M t.place) l v →
    (⟪t⟫ ⊨[M] σ.voteCertificate l v n) →
    (⟪t⟫ ⊨[M] ↕ᶠ (σ.vote l v (n + 1)))
  deliverSlow! : ∀ {w}, w.time ⪯ M.history.val → ∀ {l v},
    (⟪w⟫ ⊨[M] ↕ᶠ (σ.live ∧ᶠ σ.voteCertificate l v (σ.depthBound l))) →
    (⟪w⟫ ⊨[M] ↕ᶠ (σ.deliverSlow l v))
  deliverFast! : ∀ {w}, w.time ⪯ M.history.val → ∀ {l v},
    (⟪w⟫ ⊨[M] ↕ᶠ (σ.live ∧ᶠ σ.seqEchoes v)) →
    (⟪w⟫ ⊨[M] ↕ᶠ (σ.deliverFast l v))

def Fair (σ : ThyHBB4C.ProtocolSignature S) (M : Model S P) : Prop :=
  (M ⊨ᵀ ThyLive σ.liveSymb) ∧ ForwardRules M σ

structure ProtocolRules (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S) : Prop
    extends BackwardRules M σ, EnvRules M σ, ForwardRules M σ where
  thyLive : M ⊨ᵀ ThyLive σ.liveSymb
  causalMonotone : CausalMonotonicity M σ

/-- Safety uses no forward obligations. Erasing `live` supplies the vacuous
original obligations needed by the existing safety theorems. -/
theorem safety_model (hdist : DistinctSymbols σ) (hb : BackwardRules M σ)
    (he : Env σ M) : ProtocolVM (stripLive σ M) σ :=
  toVM (stripLive_backward hdist hb) (stripLive_env he)
    ⟨stripLive_thyLive M, stripLive_forward M⟩

theorem agreement (hdist : DistinctSymbols σ) (hb : BackwardRules M σ)
    (he : Env σ M) {a b v u : S.Value}
    (hab : ∀ p, Correlated M σ.correlationSymb (finalWorld M p) a b)
    (hv : Occurs M (σ.deliverSlow a v)) (hu : Occurs M (σ.deliverSlow b u)) : v = u := by
  have hsafe := safety_model hdist hb he
  have hab' : ∀ p, Correlated (stripLive σ M) σ.correlationSymb
      (finalWorld (stripLive σ M) p) a b :=
    fun p => (stripLive_correlated M _ _ a b).mpr (hab p)
  exact ThyHBB4C.VM.agreementSlow hsafe hab' hv hu

/-- With a unique proposed value, final `UoO` has no conflicting premise. -/
theorem uoo_unique_final (hdist : DistinctSymbols σ) (hb : BackwardRules M σ)
    (he : Env σ M) {l v : S.Value}
    (hUnique : UniqueOccurrence M σ.propose) (hKnown : Occurs M (σ.propose v)) (p : P) :
    UncontestedOrOutranked M σ (finalWorld M p) l v := by
  have hsafe := safety_model hdist hb he
  obtain ⟨value, _, hOnly⟩ := hUnique
  intro b u n _ hne hbad
  obtain ⟨e, hevent, hvote⟩ := hbad
  have hw : e.time ⪯ (stripLive σ M).history.val := M.time_le_of_mem hevent
  obtain ⟨s, hs, hprop⟩ := vote_provenance hsafe.toBaseProtocol hw hvote
  have hOther : Occurs M (σ.propose u) :=
    ⟨s, History.subset_of_happensBefore (H := M.history) ⟨e.place, e.event, hevent⟩ s hs, hprop⟩
  exact False.elim (hne ((hOnly u hOther).trans (hOnly v hKnown).symm))

/-- A source decision-rank vote outranks all conflicting votes in the final
correlation row. The statement needs only backward and environment rules. -/
theorem uoo_decision_final (hdist : DistinctSymbols σ) (hb : BackwardRules M σ)
    (he : Env σ M) {a b v : S.Value}
    (hab : ∀ p, Correlated M σ.correlationSymb (finalWorld M p) a b)
    (hvote : Occurs M (σ.vote a v (σ.depthBound a))) (p : P) :
    UncontestedOrOutranked M σ (finalWorld M p) b v := by
  have hsafe := safety_model hdist hb he
  let w := finalWorld (stripLive σ M) p
  have hw : w.time ⪯ (stripLive σ M).history.val := PreHistory.happensBeforeEq_refl _
  have habw : Correlated (stripLive σ M) σ.correlationSymb w a b :=
    (stripLive_correlated M _ _ a b).mpr (hab p)
  have haa := hsafe.correlationTrans hw habw (hsafe.correlationSymm hw habw)
  have hvw : ObservedAt (stripLive σ M) w (σ.vote a v (σ.depthBound a)) := hvote
  intro d u k hdb huv hu
  have hdb' : Correlated (stripLive σ M) σ.correlationSymb w d b :=
    (stripLive_correlated M _ _ d b).mpr hdb
  have had := hsafe.correlationTrans hw habw (hsafe.correlationSymm hw hdb')
  have hlt := ThyHBB4C.VM.conflicting_rank_lt hsafe hw haa had (Ne.symm huv)
    (hsafe.depthBound_dominates a) hvw hu
  have hbound := hsafe.depthBound_dominates a
  exact ⟨a, σ.depthBound a, by omega, hab p, hvote⟩

theorem echo_of_unique_proposal (h : ProtocolRules M σ) {v : S.Value}
    (hU : UniqueOccurrence M σ.propose) {w : World P S.EventType}
    (hw : w.time ⪯ M.history.val)
    (hs : ⟪w⟫ ⊨[M] ↕ᶠ (σ.live ∧ᶠ ♢ᶠ↓[[]] (σ.propose v))) :
    ⟪w⟫ ⊨[M] ↕ᶠ (σ.echo v) := by
  obtain ⟨value, _, hOnly⟩ := hU
  obtain ⟨t, ht, _, hboth⟩ := (Sat.sometime M w _).mp hs
  obtain ⟨src, hsrc, hprop⟩ := observedAt_iff.mpr ((Sat.and M t _ _).mp hboth).2
  have hv := hOnly v ⟨src,
    History.subset_of_happensBefore (H := M.history) ⟨t.place, t.event, ht⟩ src hsrc, hprop⟩
  obtain ⟨u, hu⟩ := h.echo! hw hs
  obtain ⟨e, hevent, _, hecho⟩ := (Sat.sometime M w _).mp hu
  obtain ⟨src', hsrc', hprop'⟩ := observedAt_iff.mpr (h.echo? (M.time_le_of_mem hevent) hecho)
  have hu' := hOnly u ⟨src',
    History.subset_of_happensBefore (H := M.history) ⟨e.place, e.event, hevent⟩ src' hsrc', hprop'⟩
  rw [← hu'.trans hv.symm]
  exact hu

/-- Final `UoO` is independent of which observed certificate triggers a step. -/
theorem capped_round_progress (h : ProtocolRules M σ) {l v : S.Value} {Q : Set P}
    (hQ : Q ∈ (M.learner l).quorums)
    (hQlive : ∀ q ∈ Q, ⟪finalWorld M q⟫ ⊨[M] σ.live)
    (huoo : ∀ p, UncontestedOrOutranked M σ (finalWorld M p) l v)
    (hzero : ⊨[M] □ᶠ↓[[l]] (σ.live ∧ᶠ σ.vote l v 0)) :
    ∀ n, n ≤ σ.depthBound l → ⊨[M] □ᶠ↓[[l]] (σ.live ∧ᶠ σ.vote l v n) := by
  intro n
  induction n with
  | zero => intro _; exact hzero
  | succ n ih =>
    intro hn
    exact quorum_advance h.thyLive hQ hQlive _ (σ.vote l v (n + 1))
      (ih (by omega)) (reaches_true Q)
      (fun t ht hl _ hc => h.voteN! ht (by omega) hl (huoo t.place) hc)

theorem deliver_of_live_zero_quorum (h : ProtocolRules M σ) {l v : S.Value} {Q : Set P}
    (hQ : Q ∈ (M.learner l).quorums)
    (hQlive : ∀ q ∈ Q, ⟪finalWorld M q⟫ ⊨[M] σ.live)
    (huoo : ∀ p, UncontestedOrOutranked M σ (finalWorld M p) l v)
    (hzero : ⊨[M] □ᶠ↓[[l]] (σ.live ∧ᶠ σ.vote l v 0)) :
    ⊨[M] σ.live ⇒ᶠ ↕ᶠ (σ.deliverSlow l v) := by
  have hlast := capped_round_progress h hQ hQlive huoo hzero
    (σ.depthBound l) (Nat.le_refl _)
  have hknow := live_eventually_knows_box (M := M) (hTheory := h.thyLive)
    (hAllowed := .event _) (hQuorum := hlast)
  intro p
  apply Sat.imp_intro
  intro hlive
  exact live_step h.thyLive (fun {w} hw hs => h.deliverSlow! hw hs) hlive
    (Sat.imp_elim (M := M) (w := ⟨p, †, M.history.val⟩)
      (φ := σ.live) (ψ := ↕ᶠ (σ.voteCertificate l v (σ.depthBound l)))
      (hknow p) hlive)

theorem livenessOne (hdist : DistinctSymbols σ) (h : ProtocolRules M σ) {l v : S.Value}
    (hLiveQuorum : ∃ Q ∈ (M.learner l).quorums,
      ∀ p ∈ Q, ⟪finalWorld M p⟫ ⊨[M] σ.live)
    (hUnique : UniqueOccurrence M σ.propose)
    (hObserved : ∃ e ∈ M.history.val,
      (⟪e⟫ ⊨[M] σ.live) ∧ ObservedAt M e (σ.propose v))
    (p : P) (hLive : ⟪finalWorld M p⟫ ⊨[M] σ.live) :
    OccursAt M p (σ.deliverSlow l v) := by
  obtain ⟨e, hevent, hlive, hproposal⟩ := hObserved
  have hEvent : ⊨[M] ♢ᶠ↓[[]] (σ.live ∧ᶠ ♢ᶠ↓[[]] (σ.propose v)) :=
    occurs_iff_end_diamondPast.mp ⟨e, hevent,
      Sat.and_intro M e hlive (observedAt_iff.mp hproposal)⟩
  obtain ⟨t, ht, hprop⟩ := hproposal
  have hKnown : Occurs M (σ.propose v) :=
    ⟨t, History.subset_of_happensBefore (H := M.history) ⟨e.place, e.event, hevent⟩ t ht, hprop⟩
  have huoo := uoo_unique_final hdist h.toBackwardRules
    ⟨h.toEnvRules, h.causalMonotone⟩ (l := l) hUnique hKnown
  obtain ⟨Q, hQ, hQlive⟩ := hLiveQuorum
  have hpropKnow := live_eventually_knows_event (M := M) (hTheory := h.thyLive)
    (hLive := quorum_final_iff_end.mp ⟨Q, hQ, hQlive⟩) (hEvent := hEvent)
  have hequorum : ⊨[M] □ᶠ↓[[l]] (σ.live ∧ᶠ σ.echo v) :=
    quorum_step h.thyLive (♢ᶠ↓[[]] (σ.propose v)) (σ.echo v) l hpropKnow
      (fun {w} hw hs => echo_of_unique_proposal h hUnique hw hs)
  have hzero : ⊨[M] □ᶠ↓[[l]] (σ.live ∧ᶠ σ.vote l v 0) :=
    quorum_advance h.thyLive hQ hQlive _ (σ.vote l v 0) hequorum (reaches_true Q)
      (fun t ht hl _ hc => h.vote0E! ht hl (huoo t.place) hc)
  apply (occursAt_iff (w := finalWorld M p)).mpr
  exact Sat.imp_elim (M := M) (w := finalWorld M p)
    (deliver_of_live_zero_quorum h hQ hQlive huoo hzero p) hLive

/-- A delivery certificate meets a final live quorum at a live decision vote. -/
theorem delivery_live_vote (h : ProtocolRules M σ) {a b v : S.Value}
    (hcorr : ∀ p, Correlated M σ.correlationSymb (finalWorld M p) a b)
    (hLiveQuorum : ∃ T ∈ (M.learner b).quorums,
      ∀ p ∈ T, ⟪finalWorld M p⟫ ⊨[M] σ.live)
    {d : World P S.EventType} (hd : d ∈ M.history.val)
    (hcert : ⟪d⟫ ⊨[M] σ.voteCertificate a v (σ.depthBound a)) :
    ⊨[M] ♢ᶠ↓[[]] (σ.live ∧ᶠ σ.vote a v (σ.depthBound a)) := by
  obtain ⟨Q, hQ, hVotes⟩ := quorum_exists_iff.mp hcert
  obtain ⟨T, hT, hLives⟩ := hLiveQuorum
  let w := finalWorld M d.place
  have hinter := h.correlationSeq (PreHistory.happensBeforeEq_refl _) (hcorr d.place)
  obtain ⟨p, hp, _⟩ := (sat_diamond_pair_iff (M := M) (w := w)
    (l := a) (l' := b) (φ := Formula.seq)).mp hinter Q hQ T hT
  obtain ⟨t, ht, hplace, hvote⟩ := hVotes p hp.1
  have htmem : t ∈ M.history.val :=
    History.subset_of_happensBefore (History.happensBefore_of_mem hd) t ht
  have hlt : ⟪t⟫ ⊨[M] σ.live := live_at_event h.thyLive (hLives p hp.2) htmem hplace
  exact occurs_iff_end_diamondPast.mp ⟨t, htmem, Sat.and_intro M t hlt hvote⟩

theorem livenessTwo (hdist : DistinctSymbols σ) (h : ProtocolRules M σ) {a b v : S.Value}
    (hCorrelation : ∀ p, Correlated M σ.correlationSymb (finalWorld M p) a b)
    (hLiveQuorum : ∃ Q ∈ (M.learner b).quorums,
      ∀ p ∈ Q, ⟪finalWorld M p⟫ ⊨[M] σ.live)
    (hDelivered : Occurs M (σ.deliverSlow a v))
    (p : P) (hLive : ⟪finalWorld M p⟫ ⊨[M] σ.live) :
    OccursAt M p (σ.deliverSlow b v) := by
  obtain ⟨d, hd, hdel⟩ := hDelivered
  have hcert := h.deliverSlow? (M.time_le_of_mem hd) hdel
  obtain ⟨g, hg, hv⟩ := quorum_witness hcert
  have hglobalVote : Occurs M (σ.vote a v (σ.depthBound a)) :=
    ⟨g, History.subset_of_happensBefore (History.happensBefore_of_mem hd) g hg, hv⟩
  have huoo := uoo_decision_final hdist h.toBackwardRules
    ⟨h.toEnvRules, h.causalMonotone⟩ hCorrelation hglobalVote
  have hvote := delivery_live_vote h hCorrelation hLiveQuorum hd hcert
  have hlearn : ⊨[M] □ᶠ↓[[b]] (σ.live ∧ᶠ ♢ᶠ↓[[]] (σ.vote a v (σ.depthBound a))) :=
    live_eventually_knows_performed (M := M) (hTheory := h.thyLive)
      (hLive := quorum_final_iff_end.mp hLiveQuorum) (hEvent := hvote)
  obtain ⟨Q, hQ, hall⟩ := quorum_exists_iff.mp (hlearn p)
  have hQlive : ∀ q ∈ Q, ⟪finalWorld M q⟫ ⊨[M] σ.live := by
    intro q hq
    obtain ⟨t, ht, htp, hs⟩ := hall q hq
    have hl := ((Sat.and M t _ _).mp hs).1
    have hEnd := Sat.iff_mp M t (thyLive_liveAlways h.thyLive (M.time_le_of_mem ht)) hl
    have hfinal := (Sat.atEnd M t _).mp hEnd
    rw [htp] at hfinal; exact hfinal
  have hzero : ⊨[M] □ᶠ↓[[b]] (σ.live ∧ᶠ σ.vote b v 0) := by
    intro p0
    refine quorum_exists_iff.mpr ⟨Q, hQ, fun q hq => ?_⟩
    obtain ⟨t, ht, htp, hs⟩ := hall q hq
    obtain ⟨hl, hobs⟩ := (Sat.and M t _ _).mp hs
    have hcorr := h.correlationSymm (PreHistory.happensBeforeEq_refl _) (hCorrelation t.place)
    have hψ := h.vote0V! ht hl (huoo t.place) hcorr hobs
    obtain ⟨e, hevent, hep, hvote⟩ := (Sat.sometime M _ _).mp hψ
    have heq : e.place = q := hep.trans htp
    exact ⟨e, hevent, heq, Sat.and_intro M e
      (live_at_event h.thyLive (hQlive q hq) hevent heq) hvote⟩
  apply (occursAt_iff (w := finalWorld M p)).mpr
  exact Sat.imp_elim (M := M) (w := finalWorld M p)
    (deliver_of_live_zero_quorum h hQ hQlive huoo hzero p) hLive

/-- Completion for the repaired theory; this is distinct from `HBB4.Completion`. -/
def Completion (σ : ThyHBB4C.ProtocolSignature S) (T : Topology S P) (κ : Correlation S P) :
    Prop :=
  ∀ M : Model S P, BackwardRules M σ → Env σ M → M.learner = T → corrOf σ.toBase M = κ →
    ∀ Live : Set P, (∀ p ∈ Live, isSequential (Event := S.EventType) p M.history.val) →
    ∃ M' : Model S P, BackwardRules M' σ ∧ Fair σ M' ∧ Env σ M' ∧
      M'.learner = M.learner ∧ corrOf σ.toBase M' = corrOf σ.toBase M ∧
      (∀ p h, IsLive σ.toBase M' p h ↔ p ∈ Live) ∧
      M.history.val ⊆ M'.history.val ∧
      ∀ w ∈ M'.history.val, w ∉ M.history.val →
        w.place ∈ Live ∧ ∀ v : S.Value, w.event ≠ .some ⟨σ.proposeSymb, [v]⟩

theorem toRules (hb : BackwardRules M σ) (he : Env σ M) (hf : Fair σ M) :
    ProtocolRules M σ :=
  { toBackwardRules := hb, toEnvRules := he.1, toForwardRules := hf.2,
    thyLive := hf.1, causalMonotone := he.2 }

variable (σ)

/-- The repaired theory as an abstract protocol, conditional only on its own
completion property. The obsolete completion property is not assumed. -/
def stableProtocol (hdist : DistinctSymbols σ) (T : Topology S P) (κ : Correlation S P)
    (hcomp : Completion σ T κ) : Protocol S P σ.toBase where
  executions := fun M => BackwardRules M σ
  env := fun M => Env σ M ∧ M.learner = T ∧ corrOf σ.toBase M = κ
  fair := Fair σ
  fair_sequential := by
    intro N hf p hl
    have hax := thyLive_liveSeq hf.1 (t := (p, †, N.history.val))
      (PreHistory.happensBeforeEq_refl _)
    exact (Sat.seq N _).mp (Sat.imp_elim N (p, †, N.history.val) hax hl)
  fair_observes := by
    intro N hf p hl w hw E hE hlw
    have hax := thyLive_knowledgeDiamond hf.1 [] (Formula.ofEvent E) (KnowledgeBody.event E)
      (t := (p, †, N.history.val)) (PreHistory.happensBeforeEq_refl _)
    have hprem : ⟪(p, †, N.history.val)⟫ ⊨[N]
        ⤒ᶠ (♢ᶠ↓[[]] ((Formula.predicate0 σ.liveSymb) ∧ᶠ Formula.ofEvent E)) := by
      apply (Sat.atEnd N _ _).mpr
      apply observedAt_iff.mp
      exact ⟨w, hw, Sat.and_intro N w hlw (ofEvent_iff.mpr ⟨hE, hw⟩)⟩
    have h1 := Sat.imp_elim N _ hax hprem
    have h2 := Sat.imp_elim N _ h1 hl
    obtain ⟨e, he, hep, hs⟩ := (Sat.sometime N _ _).mp h2
    exact ⟨e, he, hep, observedAt_iff.mpr hs⟩
  local_closure := by
    intro N h
    refine backwardRules_of_cover hdist N fun w hw E hE _ => ?_
    obtain ⟨N', hN', hT, hκ, hwN'⟩ := h w hw E hE
    exact ⟨N', hN', hT, hκ, hwN'⟩
  propose_free := by
    intro N N' hN hT hpred w v hev hiff
    have hκ : corrOf σ.toBase N = corrOf σ.toBase N' := by
      funext p h a b
      show ((⟨σ.correlationSymb, [a, b]⟩ : S.AtomicPredType) ∈ N.predInterp p h) =
        ((⟨σ.correlationSymb, [a, b]⟩ : S.AtomicPredType) ∈ N'.predInterp p h)
      rw [hpred]
    refine backwardRules_of_cover hdist N' fun t ht E hE hsym => ⟨N, hN, hT.symm, hκ, ?_⟩
    rcases (hiff t).mp ht with ht | rfl
    · exact ht
    · exfalso
      rw [hev] at hE
      exact hsym (congrArg Signature.Event.sym (MaybeEvent.some.inj hE)).symm
  fair_completion := by
    intro N hN henv Live hLive
    obtain ⟨N', hN', hfair, henv', hT, hκ, hlive, hsub, hnew⟩ :=
      hcomp N hN henv.1 henv.2.1 henv.2.2 Live hLive
    exact ⟨N', hN', hfair, ⟨henv', hT.trans henv.2.1, hκ.trans henv.2.2⟩,
      hT, hκ, hlive, hsub, hnew⟩

theorem stableProtocol_correct (hdist : DistinctSymbols σ) (T : Topology S P)
    (κ : Correlation S P) (hcomp : Completion σ T κ) :
    (stableProtocol σ hdist T κ hcomp).Correct := by
  refine ⟨?_, ?_, ?_⟩
  · intro N hb henv a b v u hab hv hu
    exact agreement hdist hb henv.1 hab hv hu
  · intro N hb henv hfair l v hQ hU hO p hp
    exact livenessOne hdist (toRules hb henv.1 hfair) hQ hU hO p hp
  · intro N hb henv hfair a b v hC hQ hD p hp
    exact livenessTwo hdist (toRules hb henv.1 hfair) hC hQ hD p hp

end ModalDistribution.LowerBound.HBB4.Stable
