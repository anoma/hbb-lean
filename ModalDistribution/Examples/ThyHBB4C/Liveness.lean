import ModalDistribution.Examples.ThyHBB4C.Semantics
import ModalDistribution.Examples.ThyHBB4C.Safety
import ModalDistribution.Examples.ThyHBB1.Safety
import ModalDistribution.Examples.ThyHBB1.Uniqueness

namespace ModalDistribution.Examples.ThyHBB4C

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable {M : Model S P} {σ : ProtocolSignature S}

/-! ## Using rules of the shape `↕(live ∧ φ) ⇒ ↕ψ` -/

/-- A live quorum with `φ` advances, by a forward rule, to a live quorum with `ψ`. -/
theorem quorum_step (hLive : M ⊨ᵀ ThyLive σ.liveSymb) (φ ψ : Formula S) (l : S.Value)
    (hQuorum : ⊨[M] □ᶠ↓[[l]] (σ.live ∧ᶠ φ))
    (hRule : ∀ {w : World P S.EventType}, w.time ⪯ M.history.val →
      (⟪w⟫ ⊨[M] ↕ᶠ (σ.live ∧ᶠ φ)) → (⟪w⟫ ⊨[M] ↕ᶠ ψ)) :
    ⊨[M] □ᶠ↓[[l]] (σ.live ∧ᶠ ψ) := by
  apply ThyHBB1.boxPast_live_of_eventual_quorum hLive (↕ᶠ (σ.live ∧ᶠ φ)) ψ l
  · intro p
    obtain ⟨Q, hQ, hall⟩ := quorum_exists_iff.mp (hQuorum p)
    refine quorum_exists_iff.mpr ⟨Q, hQ, fun q hq => ?_⟩
    obtain ⟨u, hu, huq, hs⟩ := hall q hq
    refine ⟨u, hu, huq, Sat.and_intro M u ((Sat.and M u _ _).mp hs).1 ?_⟩
    exact (Sat.sometime M u _).mpr ⟨u, hu, rfl, hs⟩
  · intro w hw
    apply Sat.imp_intro
    intro hboth
    exact hRule hw ((Sat.and M w _ _).mp hboth).2

/-- A live participant that at some event has `φ` reaches, by a forward rule, `ψ`. -/
theorem live_step (hLive : M ⊨ᵀ ThyLive σ.liveSymb) {φ ψ : Formula S} {p : P}
    (hRule : ∀ {w : World P S.EventType}, w.time ⪯ M.history.val →
      (⟪w⟫ ⊨[M] ↕ᶠ (σ.live ∧ᶠ φ)) → (⟪w⟫ ⊨[M] ↕ᶠ ψ))
    (hl : ⟪finalWorld M p⟫ ⊨[M] σ.live)
    (hφ : ⟪finalWorld M p⟫ ⊨[M] ↕ᶠ φ) : ⟪finalWorld M p⟫ ⊨[M] ↕ᶠ ψ := by
  obtain ⟨t, ht, htp, hs⟩ := (Sat.sometime M _ _).mp hφ
  have hlt : ⟪t⟫ ⊨[M] σ.live := by
    have hlEnd : ⟪t⟫ ⊨[M] ⤒ᶠ σ.live := by
      apply (Sat.atEnd M t _).mpr
      have htp' : t.place = p := htp
      simpa only [htp'] using hl
    exact Sat.iff_mpr M t (thyLive_liveAlways hLive (M.time_le_of_mem ht)) hlEnd
  exact hRule (PreHistory.happensBeforeEq_refl _)
    ((Sat.sometime M _ _).mpr ⟨t, ht, htp, Sat.and_intro M t hlt hs⟩)

/-- A participant live at the end is live at each of its events. -/
theorem live_at_event (hLive : M ⊨ᵀ ThyLive σ.liveSymb) {p : P}
    (hl : ⟪finalWorld M p⟫ ⊨[M] σ.live) {t : World P S.EventType}
    (ht : t ∈ M.history.val) (htp : t.place = p) : ⟪t⟫ ⊨[M] σ.live := by
  have hlEnd : ⟪t⟫ ⊨[M] ⤒ᶠ σ.live := by
    apply (Sat.atEnd M t _).mpr
    simpa only [htp] using hl
  exact Sat.iff_mpr M t (thyLive_liveAlways hLive (M.time_le_of_mem ht)) hlEnd

/-- The events at which a voting rule can fire for the members of a quorum `Q`:
from any event of a member one reaches (at the same participant, no earlier) an
event where `good` holds. -/
def Reaches (M : Model S P) (Q : Set P) (good : World P S.EventType → Prop) : Prop :=
  ∀ q ∈ Q, ∀ t ∈ M.history.val, t.place = q →
    ∃ t' ∈ M.history.val, t'.place = q ∧ (t ≪ t' ∨ t = t') ∧ good t'

theorem reaches_true (Q : Set P) : Reaches M Q (fun _ => True) :=
  fun _ _ t ht hp => ⟨t, ht, hp, Or.inr rfl, trivial⟩

/-- **One step of the climb.** A live quorum `Q` that comes to know an `l`-quorum
of live `E`-events performs `ψ`, by a rule that fires at `good` events. -/
theorem quorum_advance (hLive : M ⊨ᵀ ThyLive σ.liveSymb) {l : S.Value} {Q : Set P}
    (hQ : Q ∈ (M.learner l).quorums)
    (hQlive : ∀ q ∈ Q, ⟪finalWorld M q⟫ ⊨[M] σ.live)
    (E : S.EventType) (ψ : Formula S)
    (hprev : ⊨[M] □ᶠ↓[[l]] (σ.live ∧ᶠ Formula.ofEvent E))
    {good : World P S.EventType → Prop} (hreach : Reaches M Q good)
    (hrule : ∀ t ∈ M.history.val, (⟪t⟫ ⊨[M] σ.live) → good t →
      (⟪t⟫ ⊨[M] □ᶠ↓[[l]] (Formula.ofEvent E)) → (⟪t⟫ ⊨[M] ↕ᶠ ψ)) :
    ⊨[M] □ᶠ↓[[l]] (σ.live ∧ᶠ ψ) := by
  intro p0
  refine quorum_exists_iff.mpr ⟨Q, hQ, fun q hq => ?_⟩
  have hknow := (live_eventually_knows_box (M := M) (hTheory := hLive)
    (hAllowed := .event E) (hQuorum := hprev)) q
  have hsome := Sat.imp_elim (M := M) (w := ⟨q, †, M.history.val⟩) hknow (hQlive q hq)
  obtain ⟨t, ht, htq, hcert⟩ := (Sat.sometime M _ _).mp hsome
  obtain ⟨t', ht', ht'q, hle, hgood⟩ := hreach q hq t ht htq
  have hcert' : ⟪t'⟫ ⊨[M] □ᶠ↓[[l]] (Formula.ofEvent E) := by
    rcases hle with hlt | rfl
    · exact quorum_lift (M.time_le_of_mem ht') hlt hcert
    · exact hcert
  have hψ := hrule t' ht' (live_at_event hLive (hQlive q hq) ht' ht'q) hgood hcert'
  obtain ⟨e, he, hep, hs⟩ := (Sat.sometime M _ _).mp hψ
  have heq : e.place = q := hep.trans ht'q
  exact ⟨e, he, heq, Sat.and_intro M e (live_at_event hLive (hQlive q hq) he heq) hs⟩

/-- The climb through the rounds: from a live quorum of round-zero votes to a
live quorum of round-`n` votes, for every `n ≤ D(l)`. -/
theorem capped_round_progress (h : BaseProtocol M σ) {l v : S.Value} {Q : Set P}
    (hQ : Q ∈ (M.learner l).quorums)
    (hQlive : ∀ q ∈ Q, ⟪finalWorld M q⟫ ⊨[M] σ.live)
    {good : World P S.EventType → Prop} (hreach : Reaches M Q good)
    (huoo : ∀ t ∈ M.history.val, good t → UncontestedOrOutranked M σ t l v)
    (hzero : ⊨[M] □ᶠ↓[[l]] (σ.live ∧ᶠ σ.vote l v 0)) :
    ∀ n, n ≤ σ.depthBound l →
      ⊨[M] □ᶠ↓[[l]] (σ.live ∧ᶠ σ.vote l v n) := by
  intro n
  induction n with
  | zero => intro _; exact hzero
  | succ n ih =>
    intro hn
    exact quorum_advance h.thyLive hQ hQlive _ (σ.vote l v (n + 1)) (ih (by omega)) hreach
      (fun t ht hl hg hc => h.voteN! ht (by omega) hl (huoo t ht hg) hc)

/-- Once round zero is established, the climb reaches delivery. -/
theorem deliver_of_live_zero_quorum (h : BaseProtocol M σ) {l v : S.Value} {Q : Set P}
    (hQ : Q ∈ (M.learner l).quorums)
    (hQlive : ∀ q ∈ Q, ⟪finalWorld M q⟫ ⊨[M] σ.live)
    {good : World P S.EventType → Prop} (hreach : Reaches M Q good)
    (huoo : ∀ t ∈ M.history.val, good t → UncontestedOrOutranked M σ t l v)
    (hzero : ⊨[M] □ᶠ↓[[l]] (σ.live ∧ᶠ σ.vote l v 0)) :
    ⊨[M] σ.live ⇒ᶠ ↕ᶠ (σ.deliverSlow l v) := by
  have hlast := capped_round_progress h hQ hQlive hreach huoo hzero
    (σ.depthBound l) (Nat.le_refl _)
  have hknow := live_eventually_knows_box (M := M) (hTheory := h.thyLive) (hAllowed := .event _) (hQuorum := hlast)
  intro p
  apply Sat.imp_intro
  intro hlive
  exact live_step h.thyLive (fun {w} hw hs => h.deliverSlow! hw hs) hlive
    (Sat.imp_elim (M := M) (w := ⟨p, †, M.history.val⟩) (φ := σ.live)
      (ψ := ↕ᶠ (σ.voteCertificate l v (σ.depthBound l)))
      (hknow p) hlive)

/-- A live quorum of echoes for `v` yields, by `Vote0E!`, a live quorum of
round-zero votes for `v`. -/
theorem zero_quorum_of_live_echo_quorum (h : BaseProtocol M σ) {l v : S.Value} {Q : Set P}
    (hQ : Q ∈ (M.learner l).quorums)
    (hQlive : ∀ q ∈ Q, ⟪finalWorld M q⟫ ⊨[M] σ.live)
    {good : World P S.EventType → Prop} (hreach : Reaches M Q good)
    (huoo : ∀ t ∈ M.history.val, good t → UncontestedOrOutranked M σ t l v)
    (hequorum : ⊨[M] □ᶠ↓[[l]] (σ.live ∧ᶠ σ.echo v)) :
    ⊨[M] □ᶠ↓[[l]] (σ.live ∧ᶠ σ.vote l v 0) :=
  quorum_advance h.thyLive hQ hQlive _ (σ.vote l v 0) hequorum hreach
    (fun t ht hl hg hc => h.vote0E! ht hl (huoo t ht hg) hc)

/-- With a unique proposal, `Echo!` yields an echo of that very value. -/
theorem echo_of_unique_proposal (h : BaseProtocol M σ) {v : S.Value}
    (hU : UniqueOccurrence M σ.propose) {w : World P S.EventType}
    (hw : w.time ⪯ M.history.val)
    (hs : ⟪w⟫ ⊨[M] ↕ᶠ (σ.live ∧ᶠ ♢ᶠ↓[[]] (σ.propose v))) : ⟪w⟫ ⊨[M] ↕ᶠ (σ.echo v) := by
  obtain ⟨value, _, hOnly⟩ := hU
  -- the proposal observed is the unique one …
  obtain ⟨t, ht, _, hboth⟩ := (Sat.sometime M w _).mp hs
  obtain ⟨src, hsrc, hprop⟩ := observedAt_iff.mpr ((Sat.and M t _ _).mp hboth).2
  have hv := hOnly v ⟨src,
    History.subset_of_happensBefore (H := M.history) ⟨t.place, t.event, ht⟩ src hsrc, hprop⟩
  -- … and so is the one echoed.
  obtain ⟨u, hu⟩ := h.echo! hw hs
  obtain ⟨e, he, _, hecho⟩ := (Sat.sometime M w _).mp hu
  obtain ⟨src', hsrc', hprop'⟩ := observedAt_iff.mpr (h.echo? (M.time_le_of_mem he) hecho)
  have hu' := hOnly u ⟨src',
    History.subset_of_happensBefore (H := M.history) ⟨e.place, e.event, he⟩ src' hsrc', hprop'⟩
  rw [← hu'.trans hv.symm]
  exact hu

/-- A unique proposal known at a live event yields a live quorum of echoes. -/
theorem live_echo_quorum_of_unique_proposal (h : BaseProtocol M σ) {l v : S.Value}
    (hLiveQuorum : ⊨[M] □ᶠ[[l]] σ.live)
    (hUnique : ⊨[M] ∃!ᶠ u ↦ ♢ᶠ↓[[]] (σ.propose u))
    (hEvent : ⊨[M] ♢ᶠ↓[[]] (σ.live ∧ᶠ ♢ᶠ↓[[]] (σ.propose v))) :
    ⊨[M] □ᶠ↓[[l]] (σ.live ∧ᶠ σ.echo v) := by
  have hU := (uniqueOccurrence_iff_end σ.propose).mpr hUnique
  have hprop := live_eventually_knows_event (M := M) (hTheory := h.thyLive)
    (hLive := hLiveQuorum) (hEvent := hEvent)
  exact quorum_step h.thyLive (♢ᶠ↓[[]] (σ.propose v)) (σ.echo v) l hprop
    (fun {w} hw hs => echo_of_unique_proposal h hU hw hs)

/-- Under a unique proposal no competing vote exists, so `UoO` holds everywhere. -/
theorem uoo_of_unique_proposal (h : BaseProtocol M σ) {l v : S.Value}
    (hUnique : UniqueOccurrence M σ.propose)
    (hKnown : Occurs M (σ.propose v)) :
    ∀ t ∈ M.history.val, UncontestedOrOutranked M σ t l v := by
  obtain ⟨value, _, hOnly⟩ := hUnique
  intro t ht b u n _ hne hbad
  obtain ⟨e, he, hvote⟩ := hbad
  have hemem : e ∈ M.history.val :=
    History.subset_of_happensBefore (H := M.history) ⟨t.place, t.event, ht⟩ e he
  obtain ⟨s, hs, hprop⟩ := vote_provenance h (M.time_le_of_mem hemem) hvote
  have hOther : Occurs M (σ.propose u) :=
    ⟨s, History.subset_of_happensBefore (H := M.history) ⟨e.place, e.event, hemem⟩ s hs, hprop⟩
  exact False.elim (hne ((hOnly u hOther).trans (hOnly v hKnown).symm))

/-- Liveness 1: a uniquely proposed value known by a live participant is delivered sometime in the history. -/
theorem livenessOne (h : BaseProtocol M σ) {l v : S.Value}
    (hLiveQuorum : ∃ Q ∈ (M.learner l).quorums,
      ∀ p ∈ Q, ⟪finalWorld M p⟫ ⊨[M] σ.live)
    (hUnique : UniqueOccurrence M σ.propose)
    (hObserved : ∃ e ∈ M.history.val,
      (⟪e⟫ ⊨[M] σ.live) ∧ ObservedAt M e (σ.propose v))
    (p : P) (hLive : ⟪finalWorld M p⟫ ⊨[M] σ.live) :
    OccursAt M p (σ.deliverSlow l v) := by
  obtain ⟨e, he, hlive, hproposal⟩ := hObserved
  have hEvent : ⊨[M] ♢ᶠ↓[[]] (σ.live ∧ᶠ ♢ᶠ↓[[]] (σ.propose v)) :=
    occurs_iff_end_diamondPast.mp ⟨e, he,
      Sat.and_intro M e hlive (observedAt_iff.mp hproposal)⟩
  obtain ⟨t, ht, hprop⟩ := hproposal
  have hKnown : Occurs M (σ.propose v) :=
      ⟨t, History.subset_of_happensBefore (H := M.history) ⟨e.place, e.event, he⟩ t ht, hprop⟩
  have huoo : ∀ t ∈ M.history.val, True → UncontestedOrOutranked M σ t l v :=
    fun t ht _ => uoo_of_unique_proposal (l := l) h hUnique hKnown t ht
  obtain ⟨Q, hQ, hQlive⟩ := hLiveQuorum
  have hequorum := live_echo_quorum_of_unique_proposal h
    (quorum_final_iff_end.mp ⟨Q, hQ, hQlive⟩)
    (uniqueOccurrence_iff_end σ.propose |>.mp hUnique) hEvent
  have hzero := zero_quorum_of_live_echo_quorum h hQ hQlive (reaches_true Q) huoo hequorum
  apply (occursAt_iff (w := finalWorld M p)).mpr
  exact Sat.imp_elim (M := M) (w := finalWorld M p)
    (deliver_of_live_zero_quorum h hQ hQlive (reaches_true Q) huoo hzero p) hLive

/-! ## Fast liveness -/

/-- If everyone is live and exactly one value is proposed, everyone echoes it, at
an event where it is live: everyone observes the proposal (`Knowledge♢`) and
echoes it (`Echo!`). -/
theorem everyone_echoes (h : BaseProtocol M σ) {v : S.Value}
    (hAll : ∀ p : P, ⟪finalWorld M p⟫ ⊨[M] σ.live)
    (hUnique : UniqueOccurrence M σ.propose)
    (hProposed : Occurs M (σ.propose v)) (q : P) :
    ∃ e ∈ M.history.val, e.place = q ∧ (⟪e⟫ ⊨[M] σ.live ∧ᶠ σ.echo v) := by
  obtain ⟨s, hs, hprop⟩ := hProposed
  have hls : ⟪s⟫ ⊨[M] σ.live := live_at_event h.thyLive (hAll s.place) hs rfl
  have hend : (finalWorld M q).time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  have hax := thyLive_knowledgeDiamond h.thyLive [] (σ.propose v) (KnowledgeBody.event _)
    (t := finalWorld M q) hend
  have hprem : ⟪finalWorld M q⟫ ⊨[M] ⤒ᶠ (♢ᶠ↓[[]] (σ.live ∧ᶠ σ.propose v)) := by
    apply (Sat.atEnd M _ _).mpr
    apply observedAt_iff.mp
    exact ⟨s, hs, Sat.and_intro M s hls hprop⟩
  have hknow := Sat.imp_elim M _ (Sat.imp_elim M _ hax hprem) (hAll q)
  obtain ⟨t, ht, htq, hobs⟩ := (Sat.sometime M _ _).mp hknow
  have hsome : ⟪finalWorld M q⟫ ⊨[M] ↕ᶠ (σ.live ∧ᶠ ♢ᶠ↓[[]] (σ.propose v)) :=
    (Sat.sometime M _ _).mpr ⟨t, ht, htq,
      Sat.and_intro M t (live_at_event h.thyLive (hAll q) ht htq) hobs⟩
  obtain ⟨e, he, heq, hev⟩ := (Sat.sometime M _ _).mp
    (echo_of_unique_proposal h hUnique hend hsome)
  exact ⟨e, he, heq, Sat.and_intro M e (live_at_event h.thyLive (hAll q) he heq) hev⟩

/-- A live participant with an event at which everyone has echoed `v` delivers `v`
fast (`DeliverFast!`). -/
theorem deliverFast_of_all_echoed (h : BaseProtocol M σ) {l v : S.Value} {p : P}
    (hl : ⟪finalWorld M p⟫ ⊨[M] σ.live) {t : World P S.EventType}
    (ht : t ∈ M.history.val) (htp : t.place = p)
    (hall : ∀ q : P, ⟪⟨q, †, t.time⟩⟫ ⊨[M] ↓ᶠ (σ.echo v)) :
    OccursAt M p (σ.deliverFast l v) := by
  have hseqE : ⟪t⟫ ⊨[M] σ.seqEchoes v := by
    apply (Sat.boxEmpty M t _).mpr
    intro q
    apply Sat.imp_intro
    intro _
    exact hall q
  apply (occursAt_iff (w := finalWorld M p)).mpr
  apply h.deliverFast! (PreHistory.happensBeforeEq_refl _)
  exact (Sat.sometime M _ _).mpr ⟨t, ht, htp,
    Sat.and_intro M t (live_at_event h.thyLive hl ht htp) hseqE⟩

/-- `KnowsAllEchoed v`: if every participant, while live, echoes `v`, then every
live participant eventually knows that everyone echoed `v`:
`⤒□↓(live ∧ Echo(v)) ⇒ live ⇒ ↕□↓Echo(v)`, where `□↓φ` reads "everyone has, in
the past, `φ`". It is the instance of `Knowledge□` for the empty list of
learners; it is a hypothesis of fast liveness rather than an axiom, so that
`ThyLive` need only speak of quorums. -/
def KnowsAllEchoed (σ : ProtocolSignature S) (v : S.Value) : Formula S :=
  (⤒ᶠ (□ᶠ↓[[]] (σ.live ∧ᶠ σ.echo v))) ⇒ᶠ σ.live ⇒ᶠ ↕ᶠ (□ᶠ↓[[]] (σ.echo v))

/-- **Liveness (fast).** Suppose everyone is live, exactly one value `v` is
proposed, and `KnowsAllEchoed v`: if everyone echoes `v`, every participant comes
to know that everyone did. Then everyone delivers `v` fast, for every learner.
Everyone observes the proposal (`Knowledge♢`) and echoes it (`Echo!`); by the
hypothesis everyone reaches an event at which everyone has echoed, which is the
premise of `DeliverFast!`. -/
theorem livenessFast (h : BaseProtocol M σ) {l v : S.Value}
    (hKnows : ⊨[M] KnowsAllEchoed σ v)
    (hAll : ∀ p : P, ⟪finalWorld M p⟫ ⊨[M] σ.live)
    (hUnique : UniqueOccurrence M σ.propose)
    (hProposed : Occurs M (σ.propose v))
    (p : P) : OccursAt M p (σ.deliverFast l v) := by
  have hprem : ⟪finalWorld M p⟫ ⊨[M] ⤒ᶠ (□ᶠ↓[[]] (σ.live ∧ᶠ σ.echo v)) := by
    apply (Sat.atEnd M _ _).mpr
    apply (Sat.boxEmpty M _ (↓ᶠ (σ.live ∧ᶠ σ.echo v))).mpr
    intro q
    obtain ⟨e, he, heq, hev⟩ := everyone_echoes h hAll hUnique hProposed q
    exact (Sat.past M _ _).mpr ⟨e, he, heq, hev⟩
  have hknow := Sat.imp_elim M _ (Sat.imp_elim M _ (hKnows p) hprem) (hAll p)
  obtain ⟨t, ht, htp, hbox⟩ := (Sat.sometime M _ _).mp hknow
  exact deliverFast_of_all_echoed h (hAll p) ht htp
    ((Sat.boxEmpty M t (↓ᶠ (σ.echo v))).mp hbox)

/-- The Lean `ThyLive` states `Knowledge□` for every list of learners, including
the empty one, so it provides `KnowsAllEchoed`. (The paper's `ThyLive` states it
for a single learner.) -/
theorem knowsAllEchoed_of_thyLive (h : BaseProtocol M σ) (v : S.Value) :
    ⊨[M] KnowsAllEchoed σ v := fun p =>
  thyLive_knowledgeBox h.thyLive [] (σ.echo v) (KnowledgeBody.event _)
    (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _)

/-- **Liveness (fast)** in the paper's notation: if
`⊨ ⤒□↓(live ∧ Echo(v)) ⇒ live ⇒ ↕□↓Echo(v)`, `⊨ □ live` and
`⊨ ∃! u, ♢↓Propose(u)`, then `⊨ ♢↓Propose(v) ⇒ ↕DeliverFast(l, v)`. -/
theorem livenessFast_modal (h : BaseProtocol M σ) {l v : S.Value}
    (hKnows : ⊨[M] KnowsAllEchoed σ v)
    (hAll : ⊨[M] □ᶠ[] σ.live)
    (hUnique : ⊨[M] ∃!ᶠ u ↦ ♢ᶠ↓[[]] (σ.propose u)) :
    ⊨[M] (♢ᶠ↓[[]] (σ.propose v)) ⇒ᶠ ↕ᶠ (σ.deliverFast l v) := by
  intro p
  apply Sat.imp_intro
  intro hobs
  apply (occursAt_iff (w := finalWorld M p)).mp
  exact livenessFast h hKnows (fun q => (Sat.boxEmpty M (finalWorld M q) _).mp (hAll q) q)
    ((uniqueOccurrence_iff_end σ.propose).mpr hUnique)
    (observedAt_final_iff.mp (observedAt_iff.mpr hobs)) p

/-- Liveness 1 in the paper's notation. -/
theorem livenessOne_modal (h : BaseProtocol M σ) {l v : S.Value}
    (hLiveQuorum : ⊨[M] □ᶠ[[l]] σ.live)
    (hUnique : ⊨[M] ∃!ᶠ u ↦ ♢ᶠ↓[[]] (σ.propose u)) :
    ⊨[M] (♢ᶠ↓[[]] (σ.live ∧ᶠ ♢ᶠ↓[[]] (σ.propose v))) ⇒ᶠ
      σ.live ⇒ᶠ ↕ᶠ (σ.deliverSlow l v) := by
  apply occurrence_liveness_iff.mp
  rintro ⟨e, he, hboth⟩ p hlive
  obtain ⟨hl, hp⟩ := (Sat.and ..).mp hboth
  exact livenessOne h (quorum_final_iff_end.mpr hLiveQuorum)
    ((uniqueOccurrence_iff_end σ.propose).mpr hUnique)
    ⟨e, he, hl, observedAt_iff.mpr hp⟩ p hlive

end ModalDistribution.Examples.ThyHBB4C
