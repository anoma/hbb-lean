import ModalDistribution.Examples.ThyHBB4C.Liveness

namespace ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable {M : Model S P} {σ : ProtocolSignature S}

/-- Members of the destination's live quorum are live at all their events. -/
theorem live_at_event_of_live_quorum (h : BaseProtocol M σ) {b : S.Value}
    (hlive : ⊨[M] □ᶠ[[b]] σ.live) {q : P} :
    ∃ T ∈ (M.learner b).quorums, ∀ p ∈ T, ∀ {t : World P S.EventType},
      t ∈ M.history.val → t.place = p → (⟪t⟫ ⊨[M] σ.live) := by
  obtain ⟨T, hT, hLives⟩ := (sat_box_singleton_exists (M := M) (w := ⟨q, †, M.history.val⟩)
    (l := b) (φ := σ.live)).mp (hlive q)
  refine ⟨T, hT, fun p hp t htmem hplace => ?_⟩
  have hlEnd : ⟪t⟫ ⊨[M] ⤒ᶠ σ.live := by
    apply (Sat.atEnd M t _).mpr
    simpa only [hplace] using hLives p hp
  exact Sat.iff_mpr M t (thyLive_liveAlways h.thyLive (M.time_le_of_mem htmem)) hlEnd

/-- A decision-rank delivery certificate meets the destination's live quorum at a
live vote at the delivery rank, which is exactly the transfer premise. -/
theorem delivery_live_vote (h : BaseProtocol M σ) {a b v : S.Value}
    (hcorr : ∀ p : P, Correlated M σ.correlationSymb ⟨p, †, M.history.val⟩ a b)
    (hlive : ⊨[M] □ᶠ[[b]] σ.live)
    {d : World P S.EventType} (hd : d ∈ M.history.val)
    (hcert : ⟪d⟫ ⊨[M] σ.voteCertificate a v (σ.depthBound a)) :
    ⊨[M] ♢ᶠ↓[[]] (σ.live ∧ᶠ σ.vote a v (σ.depthBound a)) := by
  obtain ⟨Q, hQ, hVotes⟩ := (sat_box_singleton_exists (M := M) (w := d)
    (l := a) (φ := ↓ᶠ (σ.vote a v (σ.depthBound a)))).mp hcert
  let w : World P S.EventType := ⟨d.place, †, M.history.val⟩
  obtain ⟨T, hT, hLives⟩ := live_at_event_of_live_quorum h hlive (q := d.place)
  have hinter := h.correlationSeq (PreHistory.happensBeforeEq_refl _) (hcorr d.place)
  obtain ⟨p, hp, _⟩ := (sat_diamond_pair_iff (M := M) (w := w)
    (l := a) (l' := b) (φ := Formula.seq)).mp hinter Q hQ T hT
  obtain ⟨t, ht, hplace, hvote⟩ := (Sat.past (M := M)
    (w := ⟨p, †, d.time⟩) _).mp (hVotes p hp.1)
  have htmem : t ∈ M.history.val :=
    History.subset_of_happensBefore (History.happensBefore_of_mem hd) t ht
  have hlt : ⟪t⟫ ⊨[M] σ.live := hLives p hp.2 htmem hplace
  intro q
  apply (Sat.diamond_nil (M := M) (w := ⟨q, †, M.history.val⟩) _).mpr
  refine ⟨t.place, ?_⟩
  apply (Sat.past (M := M) (w := ⟨t.place, †, M.history.val⟩) _).mpr
  exact ⟨t, htmem, rfl, Sat.and_intro M t hlt hvote⟩

/-- A participant live at the end is live at every possible world of its own. -/
theorem live_at_of_live_final (h : BaseProtocol M σ) {p : P}
    (hl : ⟪(⟨p, †, M.history.val⟩ : World P S.EventType)⟫ ⊨[M] σ.live)
    {t : World P S.EventType} (ht : t.time ⪯ M.history.val) (htp : t.place = p) :
    ⟪t⟫ ⊨[M] σ.live := by
  have hlEnd : ⟪t⟫ ⊨[M] ⤒ᶠ σ.live := by
    apply (Sat.atEnd M t _).mpr
    simpa only [htp] using hl
  exact Sat.iff_mpr M t (thyLive_liveAlways h.thyLive ht) hlEnd

/-- A participant live at the end is sequential in the past of every possible
world (`LiveSeq`). -/
theorem sequential_of_live_final (h : BaseProtocol M σ) {p : P}
    (hl : ⟪(⟨p, †, M.history.val⟩ : World P S.EventType)⟫ ⊨[M] σ.live)
    {d : World P S.EventType} (hdpos : d.time ⪯ M.history.val) :
    isSequential (Event := S.EventType) p d.time := by
  let t : World P S.EventType := ⟨p, †, d.time⟩
  have htpos : t.time ⪯ M.history.val := hdpos
  have hlt : ⟪t⟫ ⊨[M] σ.live := live_at_of_live_final h hl htpos rfl
  exact (Sat.seq M t).mp (Sat.imp_elim (M := M) (w := t) (thyLive_liveSeq h.thyLive htpos) hlt)

/-- The fast-path justification at a delivery gives the destination a live echo
quorum: its live members are sequential there, hence have echoed. -/
theorem live_echo_quorum_of_sequentialEchoes (h : BaseProtocol M σ) {b v : S.Value}
    (hlive : ⊨[M] □ᶠ[[b]] σ.live)
    {d : World P S.EventType} (hd : d ∈ M.history.val)
    (hecho : SequentialEchoes M σ d v) :
    ⊨[M] □ᶠ↓[[b]] (σ.live ∧ᶠ σ.echo v) := by
  intro q
  obtain ⟨T, hT, hLives⟩ := (sat_box_singleton_exists (M := M) (w := ⟨q, †, M.history.val⟩)
    (l := b) (φ := σ.live)).mp (hlive q)
  apply (sat_box_singleton_exists (M := M) (w := ⟨q, †, M.history.val⟩) (l := b) _).mpr
  refine ⟨T, hT, fun p hp => ?_⟩
  have hseq := sequential_of_live_final h (hLives p hp) (M.time_le_of_mem hd)
  obtain ⟨t, ht, hplace, hv⟩ := hecho p hseq
  have htmem : t ∈ M.history.val :=
    History.subset_of_happensBefore (History.happensBefore_of_mem hd) t ht
  apply (Sat.past (M := M) (w := ⟨p, †, M.history.val⟩) _).mpr
  exact ⟨t, htmem, hplace, Sat.and_intro M t
    (live_at_of_live_final h (hLives p hp) (M.time_le_of_mem htmem) hplace) hv⟩

/-- Liveness 2 from a slow delivery. The decision-rank certificate meets the
destination's live quorum at a live vote; a quorum `Q` of live participants comes
to know that vote, and from then on `UoO` holds for them (hypothesis `huoo`: the
decision-rank vote outranks every conflicting vote). They vote at round zero by
`Vote0V!` and climb. -/
theorem livenessTwo_slow_of_uoo (h : BaseProtocol M σ) {a b v : S.Value}
    (huoo : ∀ t ∈ M.history.val, ObservedAt M t (σ.vote a v (σ.depthBound a)) →
      UncontestedOrOutranked M σ t b v)
    (hCorrelation : ∀ p, Correlated M σ.correlationSymb (finalWorld M p) a b)
    (hLiveQuorum : ∃ Q ∈ (M.learner b).quorums,
      ∀ p ∈ Q, ⟪finalWorld M p⟫ ⊨[M] σ.live)
    (hDelivered : Occurs M (σ.deliverSlow a v))
    (p : P) (hLive : ⟪finalWorld M p⟫ ⊨[M] σ.live) :
    OccursAt M p (σ.deliverSlow b v) := by
  obtain ⟨d, hd, hdel⟩ := hDelivered
  have hlive := quorum_final_iff_end.mp hLiveQuorum
  have hcert := h.deliverSlow? (M.time_le_of_mem hd) hdel
  have hvote := delivery_live_vote h hCorrelation hlive hd hcert
  have hlearn : ⊨[M] □ᶠ↓[[b]] (σ.live ∧ᶠ ♢ᶠ↓[[]] (σ.vote a v (σ.depthBound a))) :=
    live_eventually_knows_performed (M := M) (hTheory := h.thyLive) (hLive := hlive) (hEvent := hvote)
  -- the quorum that learns the vote, with the event at which each member knows it
  obtain ⟨Q, hQ, hall⟩ := quorum_exists_iff.mp (hlearn p)
  have hQlive : ∀ q ∈ Q, ⟪finalWorld M q⟫ ⊨[M] σ.live := by
    intro q hq
    obtain ⟨u, hu, huq, hs⟩ := hall q hq
    have hl := ((Sat.and M u _ _).mp hs).1
    have hEnd := Sat.iff_mp M u (thyLive_liveAlways h.thyLive (M.time_le_of_mem hu)) hl
    have := (Sat.atEnd M u _).mp hEnd
    have huq' : u.place = q := huq
    simpa only [huq'] using this
  let good : World P S.EventType → Prop :=
    fun t => ObservedAt M t (σ.vote a v (σ.depthBound a))
  have hreach : Reaches M Q good := by
    intro q hq t ht htq
    obtain ⟨u, hu, huq, hs⟩ := hall q hq
    have hgu : good u := observedAt_iff.mpr ((Sat.and M u _ _).mp hs).2
    have hseq := sequential_of_live_final h (hQlive q hq)
      (d := finalWorld M q) (PreHistory.happensBeforeEq_refl _)
    rcases hseq t u ht hu htq huq with htu | hut | rfl
    · exact ⟨u, hu, huq, Or.inl htu, hgu⟩
    · obtain ⟨g, hg, hv⟩ := hgu
      exact ⟨t, ht, htq, Or.inr rfl, g, accessible_trans (M.time_le_of_mem ht) hg hut, hv⟩
    · exact ⟨t, ht, htq, Or.inr rfl, hgu⟩
  have hzero : ⊨[M] □ᶠ↓[[b]] (σ.live ∧ᶠ σ.vote b v 0) := by
    intro p0
    refine quorum_exists_iff.mpr ⟨Q, hQ, fun q hq => ?_⟩
    obtain ⟨u, hu, huq, hs⟩ := hall q hq
    obtain ⟨hl, hγ⟩ := (Sat.and M u _ _).mp hs
    have hfin : Correlated M σ.correlationSymb (finalWorld M u.place) b a :=
      h.correlationSymm (PreHistory.happensBeforeEq_refl _) (hCorrelation u.place)
    -- correlated at the end, hence at every event of this participant (`⋈⇓`)
    have hcorr : ⟪u⟫ ⊨[M] ⇕ᶠ (σ.correlation b a) :=
      (Sat.everytime M u _).mpr fun t ht htp =>
        h.correlationPast (w := finalWorld M u.place) (PreHistory.happensBeforeEq_refl _) hfin ht htp
    have hψ := h.vote0V! hu hl (huoo u hu (observedAt_iff.mpr hγ)) hcorr hγ
    obtain ⟨e, he, hep, hv⟩ := (Sat.sometime M _ _).mp hψ
    have heq : e.place = q := hep.trans huq
    exact ⟨e, he, heq, Sat.and_intro M e (live_at_event h.thyLive (hQlive q hq) he heq) hv⟩
  apply (occursAt_iff (w := finalWorld M p)).mpr
  exact Sat.imp_elim (M := M) (w := finalWorld M p)
    (deliver_of_live_zero_quorum h hQ hQlive hreach (fun t ht hg => huoo t ht hg) hzero p) hLive

/-- Liveness 2 from a fast delivery: the live destination quorum is sequential,
so it echoed the delivered value, which seeds its round-zero quorum by `Vote0E!`. -/
theorem livenessTwo_fast_of_uoo (h : BaseProtocol M σ) {a b v : S.Value}
    (huoo : ∀ t ∈ M.history.val, UncontestedOrOutranked M σ t b v)
    (hLiveQuorum : ∃ Q ∈ (M.learner b).quorums,
      ∀ p ∈ Q, ⟪finalWorld M p⟫ ⊨[M] σ.live)
    (hDelivered : Occurs M (σ.deliverFast a v))
    (p : P) (hLive : ⟪finalWorld M p⟫ ⊨[M] σ.live) :
    OccursAt M p (σ.deliverSlow b v) := by
  obtain ⟨d, hd, hdel⟩ := hDelivered
  have hlive := quorum_final_iff_end.mp hLiveQuorum
  obtain ⟨Q, hQ, hQlive⟩ := hLiveQuorum
  have hecho := h.deliverFast? (M.time_le_of_mem hd) hdel
  have huoo' : ∀ t ∈ M.history.val, True → UncontestedOrOutranked M σ t b v :=
    fun t ht _ => huoo t ht
  have hzero := zero_quorum_of_live_echo_quorum h hQ hQlive (reaches_true Q) huoo'
    (live_echo_quorum_of_sequentialEchoes h hlive hd (sequentialEchoes_iff.mp hecho))
  apply (occursAt_iff (w := finalWorld M p)).mpr
  exact Sat.imp_elim (M := M) (w := finalWorld M p)
    (deliver_of_live_zero_quorum h hQ hQlive (reaches_true Q) huoo' hzero p) hLive

end ModalDistribution.Examples.ThyHBB4C
