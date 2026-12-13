import ModalDistribution.LowerBound.HBB4Analysis.StableFairness

/-!
# Voting obligations judged at the participant's own last tuple

`ThyHBB4C` tests the side condition `UoO` of a voting obligation at the tuple at
which the certificate is seen, and the obligation then stands for ever
(`CompletionAnalysis.lean` shows that this makes fair completion fail).
`HBB4.Stable` tests it at the end of time, with every event of the model in view.

This file states a third placement. The obligation is tested at the
participant's own **last tuple** (`Terminal`): if, at its last tuple, a live
participant sees the certificate and `UoO` holds, then it has cast the vote.
The test looks only at what that participant has itself seen, and a participant
that acts whenever it is obliged meets it. It is exactly the forward rules of
`ThyHBB4C` asked at one tuple per participant instead of at all of them
(`ForwardRules.of_original`).

The rules take a set `Λ` of learners: the values for which votes and deliveries
are owed. The framework has a single sort of values, each with a quorum system,
so without `Λ` a participant could owe events for every value, and there could
be only finitely many values. With `Λ` the learners can be finitely many and the
values that may be proposed unrestricted; `Λ = Set.univ` gives back the rules in
which every value is a learner.

The backward rules and the environment rules are those of `ThyHBB4C`, so
agreement is unchanged (`agreement`). Liveness 1 and Liveness 2 for slow
deliveries are proved here (`livenessOne`, `livenessTwo`), from `ThyLive` and
these weaker obligations.
-/

namespace ModalDistribution.LowerBound.HBB4.Local

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable {M : Model S P} {σ : ThyHBB4C.ProtocolSignature S} {Λ : Set S.Value}

/-- `t` is the last tuple of its participant: every tuple of that participant in
the history is `t` or lies in its past. -/
def Terminal (M : Model S P) (t : World P S.EventType) : Prop :=
  t ∈ M.history.val ∧ ∀ u ∈ M.history.val, u.place = t.place → u ≪ t ∨ u = t

/-- The forward rules of `ThyHBB4C`, with the three voting obligations asked only
at the participant's last tuple. In `Vote0V!` the condition `⇕(l ⋈ l')` becomes
`l ⋈ l'` at that tuple, which is the same thing by `⋈⇓`. `Echo!`, `DeliverSlow!`
and `DeliverFast!` are unchanged.

`Λ` is the set of learners. The framework has one sort of values, and every
value has a quorum system, so the rules must say for which values `l` a
participant is obliged to vote and deliver: those in `Λ`. With `Λ = Set.univ`
every value is a learner, as in `ThyHBB4C`. The values that may be proposed are
not restricted. -/
structure ForwardRules (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S)
    (Λ : Set S.Value) : Prop where
  echo! : ∀ {w}, w.time ⪯ M.history.val → ∀ {v},
    (⟪w⟫ ⊨[M] ↕ᶠ (σ.live ∧ᶠ ♢ᶠ↓[[]] (σ.propose v))) →
    ∃ u, (⟪w⟫ ⊨[M] ↕ᶠ (σ.echo u))
  vote0E! : ∀ {t}, Terminal M t → ∀ {l v}, l ∈ Λ →
    (⟪t⟫ ⊨[M] σ.live) → UncontestedOrOutranked M σ t l v →
    (⟪t⟫ ⊨[M] σ.echoCertificate l v) → (⟪t⟫ ⊨[M] ↕ᶠ (σ.vote l v 0))
  vote0V! : ∀ {t}, Terminal M t → ∀ {l s v}, l ∈ Λ →
    (⟪t⟫ ⊨[M] σ.live) → UncontestedOrOutranked M σ t l v →
    Correlated M σ.correlationSymb t l s →
    (⟪t⟫ ⊨[M] ♢ᶠ↓[[]] (σ.vote s v (σ.depthBound s))) →
    (⟪t⟫ ⊨[M] ↕ᶠ (σ.vote l v 0))
  voteN! : ∀ {t}, Terminal M t → ∀ {l v n}, l ∈ Λ →
    n < σ.depthBound l → (⟪t⟫ ⊨[M] σ.live) →
    UncontestedOrOutranked M σ t l v →
    (⟪t⟫ ⊨[M] σ.voteCertificate l v n) →
    (⟪t⟫ ⊨[M] ↕ᶠ (σ.vote l v (n + 1)))
  deliverSlow! : ∀ {w}, w.time ⪯ M.history.val → ∀ {l v}, l ∈ Λ →
    (⟪w⟫ ⊨[M] ↕ᶠ (σ.live ∧ᶠ σ.voteCertificate l v (σ.depthBound l))) →
    (⟪w⟫ ⊨[M] ↕ᶠ (σ.deliverSlow l v))
  deliverFast! : ∀ {w}, w.time ⪯ M.history.val → ∀ {l v}, l ∈ Λ →
    (⟪w⟫ ⊨[M] ↕ᶠ (σ.live ∧ᶠ σ.seqEchoes v)) →
    (⟪w⟫ ⊨[M] ↕ᶠ (σ.deliverFast l v))

def Fair (σ : ThyHBB4C.ProtocolSignature S) (Λ : Set S.Value) (M : Model S P) : Prop :=
  (M ⊨ᵀ ThyLive σ.liveSymb) ∧ ForwardRules M σ Λ

structure ProtocolRules (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S)
    (Λ : Set S.Value) : Prop
    extends BackwardRules M σ, EnvRules M σ, ForwardRules M σ Λ where
  thyLive : M ⊨ᵀ ThyLive σ.liveSymb
  causalMonotone : CausalMonotonicity M σ

/-- Every model of the forward rules of `ThyHBB4C` is a model of these, whatever
the set of learners: they are the same obligations, asked at fewer tuples and for
fewer values. -/
theorem ForwardRules.of_original (h : ThyHBB4C.ForwardRules M σ) (he : EnvRules M σ) :
    ForwardRules M σ Λ where
  echo! := h.echo!
  vote0E! := by
    intro t ht l v _ hl hu hc
    exact h.vote0E! ht.1 hl hu hc
  vote0V! := by
    intro t ht l s v _ hl hu hcorr ho
    refine h.vote0V! ht.1 hl hu ((Sat.everytime M t _).mpr ?_) ho
    intro u hu' hup
    rcases ht.2 u hu' hup with hlt | rfl
    · exact he.correlationPast (M.time_le_of_mem ht.1) hcorr hlt hup
    · exact hcorr
  voteN! := by
    intro t ht l v n _ hn hl hu hc
    exact h.voteN! ht.1 hn hl hu hc
  deliverSlow! := by
    intro w hw l v _ hs
    exact h.deliverSlow! hw hs
  deliverFast! := by
    intro w hw l v _ hs
    exact h.deliverFast! hw hs

/-! ## The last tuple of a sequential participant -/

/-- A nonempty family of naturals with a uniform bound attains its maximum. -/
private theorem bounded_max {α : Sort _} (good : α → Prop) (rank : α → Nat)
    (hne : ∃ s, good s) (n : Nat) (hbound : ∀ s, good s → rank s ≤ n) :
    ∃ s, good s ∧ ∀ t, good t → rank t ≤ rank s := by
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
      have h1 := hbound s hs
      have h2 : rank s ≠ n + 1 := fun h => hmax ⟨s, hs, h⟩
      omega

/-- A sequential participant with a tuple in the history has a last one. -/
theorem exists_terminal {p : P}
    (hseq : isSequential (Event := S.EventType) p M.history.val)
    {t : World P S.EventType} (ht : t ∈ M.history.val) (hp : t.place = p) :
    ∃ t', Terminal M t' ∧ t'.place = p ∧ (t ≪ t' ∨ t = t') := by
  obtain ⟨m, ⟨hm, hmp⟩, hmax⟩ := bounded_max
    (fun (u : World P S.EventType) => u ∈ M.history.val ∧ u.place = p)
    (fun u => PreHistory.height u.time) ⟨t, ht, hp⟩ (PreHistory.height M.history.val)
    (fun (u : World P S.EventType) (hu : u ∈ M.history.val ∧ u.place = p) => Nat.le_of_lt
      (PreHistory.height_lt_of_happensBefore (History.happensBefore_of_mem hu.1)))
  have key : ∀ u ∈ M.history.val, u.place = p → u ≪ m ∨ u = m := by
    intro u hu hup
    rcases hseq u m hu hm hup hmp with h | h | h
    · exact Or.inl h
    · have h1 := PreHistory.height_lt_of_accessible h
      have h2 := hmax u ⟨hu, hup⟩
      omega
    · exact Or.inr h
  exact ⟨m, ⟨hm, fun u hu hup => key u hu (hup.trans hmp)⟩, hmp, key t ht hp⟩

/-- A participant that is live at the end is sequential. -/
theorem sequential_of_live (hLive : M ⊨ᵀ ThyLive σ.liveSymb) {q : P}
    (hl : ⟪finalWorld M q⟫ ⊨[M] σ.live) :
    isSequential (Event := S.EventType) q M.history.val := by
  have hax := thyLive_liveSeq hLive (t := (q, †, M.history.val))
    (PreHistory.happensBeforeEq_refl _)
  exact (Sat.seq M _).mp (Sat.imp_elim M (q, †, M.history.val) hax hl)

/-- What a participant has observed at some tuple, it has observed at its last. -/
theorem observed_at_terminal {t t' : World P S.EventType} {φ : Formula S}
    (ht' : t' ∈ M.history.val) (hle : t ≪ t' ∨ t = t') (ho : ObservedAt M t φ) :
    ObservedAt M t' φ := by
  rcases hle with hlt | rfl
  · obtain ⟨g, hg, hv⟩ := ho
    exact ⟨g, accessible_trans (M.time_le_of_mem ht') hg hlt, hv⟩
  · exact ho

/-- From any tuple of a member of a live quorum one reaches its last tuple, and
`good` holds there if it holds at every last tuple of a member. -/
theorem reaches_terminal (hLive : M ⊨ᵀ ThyLive σ.liveSymb) {Q : Set P}
    (hQlive : ∀ q ∈ Q, ⟪finalWorld M q⟫ ⊨[M] σ.live)
    {good : World P S.EventType → Prop}
    (hgood : ∀ q ∈ Q, ∀ t, Terminal M t → t.place = q → good t) :
    Reaches M Q (fun t => Terminal M t ∧ good t) := by
  intro q hq t ht htq
  obtain ⟨t', hterm, hp, hle⟩ :=
    exists_terminal (sequential_of_live hLive (hQlive q hq)) ht htq
  exact ⟨t', hterm.1, hp, hle, hterm, hgood q hq t' hterm hp⟩

/-! ## `UoO` at a tuple -/

/-- Agreement uses only the backward and environment rules. -/
theorem agreement (hdist : DistinctSymbols σ) (hb : BackwardRules M σ)
    (he : Env σ M) {a b v u : S.Value}
    (hab : ∀ p, Correlated M σ.correlationSymb (finalWorld M p) a b)
    (hv : Occurs M (σ.deliverSlow a v)) (hu : Occurs M (σ.deliverSlow b u)) : v = u :=
  Stable.agreement hdist hb he hab hv hu

/-- With a unique proposed value, `UoO` holds at every tuple: no conflicting vote
exists. -/
theorem uoo_unique (hdist : DistinctSymbols σ) (hb : BackwardRules M σ)
    (he : Env σ M) {l v : S.Value}
    (hUnique : UniqueOccurrence M σ.propose) (hKnown : Occurs M (σ.propose v))
    {t : World P S.EventType} (ht : t ∈ M.history.val) :
    UncontestedOrOutranked M σ t l v := by
  have hsafe := Stable.safety_model hdist hb he
  obtain ⟨value, _, hOnly⟩ := hUnique
  intro b u n _ hne hbad
  obtain ⟨e, het, hvote⟩ := hbad
  have hevent : e ∈ M.history.val := M.history.time_subset ht e het
  have hw : e.time ⪯ (stripLive σ M).history.val := M.time_le_of_mem hevent
  obtain ⟨s, hs, hprop⟩ := vote_provenance hsafe.toBaseProtocol hw hvote
  have hOther : Occurs M (σ.propose u) :=
    ⟨s, History.subset_of_happensBefore (H := M.history) ⟨e.place, e.event, hevent⟩ s hs, hprop⟩
  exact False.elim (hne ((hOnly u hOther).trans (hOnly v hKnown).symm))

/-- At a tuple that has observed a decision-rank vote for `v` for `a`, the value
`v` is uncontested or outranked for every learner correlated with `a` at the end:
that vote outranks every conflicting one. Only backward and environment rules are
used. -/
theorem uoo_observed (hdist : DistinctSymbols σ) (hb : BackwardRules M σ)
    (he : Env σ M) {a b v : S.Value}
    (hab : ∀ p, Correlated M σ.correlationSymb (finalWorld M p) a b)
    {t : World P S.EventType} (ht : t ∈ M.history.val)
    (hvote : ObservedAt M t (σ.vote a v (σ.depthBound a))) :
    UncontestedOrOutranked M σ t b v := by
  have hsafe := Stable.safety_model hdist hb he
  have hab' : ∀ p, Correlated (stripLive σ M) σ.correlationSymb
      (finalWorld (stripLive σ M) p) a b :=
    fun p => (stripLive_correlated M _ _ a b).mpr (hab p)
  have h := ThyHBB4C.VM.uoo_of_observed_vote hsafe hab' (t := t) ht hvote
  intro d u k hdb huv hu
  obtain ⟨c, m, hm, hc, hobs⟩ := h d u k ((stripLive_correlated M _ t d b).mpr hdb) huv hu
  exact ⟨c, m, hm, (stripLive_correlated M _ t c b).mp hc, hobs⟩

/-! ## Liveness -/

theorem echo_of_unique_proposal (h : ProtocolRules M σ Λ) {v : S.Value}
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

/-- The climb through the ranks. The rule fires at the last tuple of each member
of the live quorum; `good` is whatever makes `UoO` hold there. -/
theorem capped_round_progress (h : ProtocolRules M σ Λ) {l v : S.Value} (hΛ : l ∈ Λ)
    {Q : Set P} (hQ : Q ∈ (M.learner l).quorums)
    (hQlive : ∀ q ∈ Q, ⟪finalWorld M q⟫ ⊨[M] σ.live)
    {good : World P S.EventType → Prop}
    (hreach : Reaches M Q (fun t => Terminal M t ∧ good t))
    (huoo : ∀ t, Terminal M t → good t → UncontestedOrOutranked M σ t l v)
    (hzero : ⊨[M] □ᶠ↓[[l]] (σ.live ∧ᶠ σ.vote l v 0)) :
    ∀ n, n ≤ σ.depthBound l → ⊨[M] □ᶠ↓[[l]] (σ.live ∧ᶠ σ.vote l v n) := by
  intro n
  induction n with
  | zero => intro _; exact hzero
  | succ n ih =>
    intro hn
    exact quorum_advance h.thyLive hQ hQlive _ (σ.vote l v (n + 1))
      (ih (by omega)) hreach
      (fun t _ hl hg hc => h.voteN! hg.1 hΛ (by omega) hl (huoo t hg.1 hg.2) hc)

theorem deliver_of_live_zero_quorum (h : ProtocolRules M σ Λ) {l v : S.Value}
    (hΛ : l ∈ Λ) {Q : Set P} (hQ : Q ∈ (M.learner l).quorums)
    (hQlive : ∀ q ∈ Q, ⟪finalWorld M q⟫ ⊨[M] σ.live)
    {good : World P S.EventType → Prop}
    (hreach : Reaches M Q (fun t => Terminal M t ∧ good t))
    (huoo : ∀ t, Terminal M t → good t → UncontestedOrOutranked M σ t l v)
    (hzero : ⊨[M] □ᶠ↓[[l]] (σ.live ∧ᶠ σ.vote l v 0)) :
    ⊨[M] σ.live ⇒ᶠ ↕ᶠ (σ.deliverSlow l v) := by
  have hlast := capped_round_progress h hΛ hQ hQlive hreach huoo hzero
    (σ.depthBound l) (Nat.le_refl _)
  have hknow := live_eventually_knows_box (M := M) (hTheory := h.thyLive)
    (hAllowed := .event _) (hQuorum := hlast)
  intro p
  apply Sat.imp_intro
  intro hlive
  exact live_step h.thyLive (fun {w} hw hs => h.deliverSlow! hw hΛ hs) hlive
    (Sat.imp_elim (M := M) (w := ⟨p, †, M.history.val⟩)
      (φ := σ.live) (ψ := ↕ᶠ (σ.voteCertificate l v (σ.depthBound l)))
      (hknow p) hlive)

/-- **Liveness 1.** A uniquely proposed value observed by a live participant is
slowly delivered by every live participant, for every learner in `Λ` that has a
live quorum. -/
theorem livenessOne (hdist : DistinctSymbols σ) (h : ProtocolRules M σ Λ) {l v : S.Value}
    (hΛ : l ∈ Λ) (hLiveQuorum : ∃ Q ∈ (M.learner l).quorums,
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
  have henv : Env σ M := ⟨h.toEnvRules, h.causalMonotone⟩
  obtain ⟨Q, hQ, hQlive⟩ := hLiveQuorum
  have hreach : Reaches M Q (fun t => Terminal M t ∧ True) :=
    reaches_terminal h.thyLive hQlive (fun _ _ _ _ _ => trivial)
  have huoo : ∀ t, Terminal M t → True → UncontestedOrOutranked M σ t l v :=
    fun t ht _ => uoo_unique hdist h.toBackwardRules henv hUnique hKnown ht.1
  have hpropKnow := live_eventually_knows_event (M := M) (hTheory := h.thyLive)
    (hLive := quorum_final_iff_end.mp ⟨Q, hQ, hQlive⟩) (hEvent := hEvent)
  have hequorum : ⊨[M] □ᶠ↓[[l]] (σ.live ∧ᶠ σ.echo v) :=
    quorum_step h.thyLive (♢ᶠ↓[[]] (σ.propose v)) (σ.echo v) l hpropKnow
      (fun {w} hw hs => echo_of_unique_proposal h hUnique hw hs)
  have hzero : ⊨[M] □ᶠ↓[[l]] (σ.live ∧ᶠ σ.vote l v 0) :=
    quorum_advance h.thyLive hQ hQlive _ (σ.vote l v 0) hequorum hreach
      (fun t _ hl hg hc => h.vote0E! hg.1 hΛ hl (huoo t hg.1 hg.2) hc)
  apply (occursAt_iff (w := finalWorld M p)).mpr
  exact Sat.imp_elim (M := M) (w := finalWorld M p)
    (deliver_of_live_zero_quorum h hΛ hQ hQlive hreach huoo hzero p) hLive

/-- A delivery certificate meets a final live quorum at a live decision vote. -/
theorem delivery_live_vote (h : ProtocolRules M σ Λ) {a b v : S.Value}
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

/-- **Liveness 2.** If `a` and `b` are correlated at the end, `b` is a learner in
`Λ` with a live quorum, and `v` is slowly delivered for `a`, then every live
participant slowly delivers `v` for `b`. -/
theorem livenessTwo (hdist : DistinctSymbols σ) (h : ProtocolRules M σ Λ) {a b v : S.Value}
    (hΛ : b ∈ Λ) (hCorrelation : ∀ p, Correlated M σ.correlationSymb (finalWorld M p) a b)
    (hLiveQuorum : ∃ Q ∈ (M.learner b).quorums,
      ∀ p ∈ Q, ⟪finalWorld M p⟫ ⊨[M] σ.live)
    (hDelivered : Occurs M (σ.deliverSlow a v))
    (p : P) (hLive : ⟪finalWorld M p⟫ ⊨[M] σ.live) :
    OccursAt M p (σ.deliverSlow b v) := by
  obtain ⟨d, hd, hdel⟩ := hDelivered
  have henv : Env σ M := ⟨h.toEnvRules, h.causalMonotone⟩
  have hcert := h.deliverSlow? (M.time_le_of_mem hd) hdel
  have hvote := delivery_live_vote h hCorrelation hLiveQuorum hd hcert
  have hlearn : ⊨[M] □ᶠ↓[[b]] (σ.live ∧ᶠ ♢ᶠ↓[[]] (σ.vote a v (σ.depthBound a))) :=
    live_eventually_knows_performed (M := M) (hTheory := h.thyLive)
      (hLive := quorum_final_iff_end.mp hLiveQuorum) (hEvent := hvote)
  -- the quorum that learns the vote, with a tuple at which each member knows it
  obtain ⟨Q, hQ, hall⟩ := quorum_exists_iff.mp (hlearn p)
  have hQlive : ∀ q ∈ Q, ⟪finalWorld M q⟫ ⊨[M] σ.live := by
    intro q hq
    obtain ⟨t, ht, htp, hs⟩ := hall q hq
    have hl := ((Sat.and M t _ _).mp hs).1
    have hEnd := Sat.iff_mp M t (thyLive_liveAlways h.thyLive (M.time_le_of_mem ht)) hl
    have hfinal := (Sat.atEnd M t _).mp hEnd
    rw [htp] at hfinal; exact hfinal
  -- so each member has observed it at its last tuple, where `UoO` therefore holds
  let good : World P S.EventType → Prop :=
    fun t => ObservedAt M t (σ.vote a v (σ.depthBound a))
  have hgood : ∀ q ∈ Q, ∀ t, Terminal M t → t.place = q → good t := by
    intro q hq t hterm htq
    obtain ⟨u, hu, hup, hs⟩ := hall q hq
    have ho : ObservedAt M u (σ.vote a v (σ.depthBound a)) :=
      observedAt_iff.mpr ((Sat.and M u _ _).mp hs).2
    exact observed_at_terminal hterm.1 (hterm.2 u hu (hup.trans htq.symm)) ho
  have hreach : Reaches M Q (fun t => Terminal M t ∧ good t) :=
    reaches_terminal h.thyLive hQlive hgood
  have huoo : ∀ t, Terminal M t → good t → UncontestedOrOutranked M σ t b v :=
    fun t ht hg => uoo_observed hdist h.toBackwardRules henv hCorrelation ht.1 hg
  have hzero : ⊨[M] □ᶠ↓[[b]] (σ.live ∧ᶠ σ.vote b v 0) := by
    intro p0
    refine quorum_exists_iff.mpr ⟨Q, hQ, fun q hq => ?_⟩
    obtain ⟨u, hu, hup, _⟩ := hall q hq
    obtain ⟨t, hterm, htq, _⟩ :=
      exists_terminal (sequential_of_live h.thyLive (hQlive q hq)) hu hup
    have hg : good t := hgood q hq t hterm htq
    have hl : ⟪t⟫ ⊨[M] σ.live := live_at_event h.thyLive (hQlive q hq) hterm.1 htq
    have hfin : Correlated M σ.correlationSymb (finalWorld M t.place) b a :=
      h.correlationSymm (PreHistory.happensBeforeEq_refl _) (hCorrelation t.place)
    have hcorr : Correlated M σ.correlationSymb t b a :=
      h.correlationPast (w := finalWorld M t.place) (PreHistory.happensBeforeEq_refl _)
        hfin hterm.1 rfl
    have hψ := h.vote0V! hterm hΛ hl (huoo t hterm hg) hcorr (observedAt_iff.mp hg)
    obtain ⟨e, hevent, hep, hv⟩ := (Sat.sometime M _ _).mp hψ
    have heq : e.place = q := hep.trans htq
    exact ⟨e, hevent, heq, Sat.and_intro M e
      (live_at_event h.thyLive (hQlive q hq) hevent heq) hv⟩
  apply (occursAt_iff (w := finalWorld M p)).mpr
  exact Sat.imp_elim (M := M) (w := finalWorld M p)
    (deliver_of_live_zero_quorum h hΛ hQ hQlive hreach huoo hzero p) hLive

end ModalDistribution.LowerBound.HBB4.Local
