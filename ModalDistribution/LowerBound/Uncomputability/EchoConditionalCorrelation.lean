import ModalDistribution.LowerBound.Clocks.EchoProtocol

/-! # Echo certificates when cross-correlation implies a unique proposal value

Principal quorums provide cascade within one learner. Across distinct learners,
one unique proposal value also suffices: the source certificate intersects a
live target quorum, so a live participant has already observed that proposal.
-/

namespace ModalDistribution.LowerBound.PaddedEcho

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds (signature)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

theorem live_echoes_some {M : Model (signature V) P} (hf : Fair M) {v : V}
    (observed : ∃ e ∈ M.history.val, (⟪e⟫ ⊨[M] symbols.live) ∧ ObservedAt M e (symbols.propose v))
    (p : P) (hp : IsLive symbols M p M.history.val) : ∃ u, OccursAt M p (echo u) := by
  obtain ⟨e,he,hl,hobs⟩ := observed
  have known : ⟪finalWorld M p⟫ ⊨[M]
      ⤒ᶠ (♢ᶠ↓[[]] (symbols.live ∧ᶠ ♢ᶠ↓[[]] (symbols.propose v))) := by
    apply (Sat.atEnd ..).mpr
    exact observedAt_iff.mp ⟨e,he,Sat.and_intro M e hl (observedAt_iff.mp hobs)⟩
  have ax := thyLive_knowledgeDiamond hf.1 [] (♢ᶠ↓[[]] (symbols.propose v))
    (.known _) (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _)
  obtain ⟨t,ht,htp,prop⟩ := (Sat.sometime ..).mp (ax known hp)
  obtain ⟨s,hs,hse⟩ := observedAt_iff.mpr prop
  obtain ⟨z,hz,hze⟩ := observedAt_iff.mpr hse
  obtain ⟨u,q,hq,hqp,hE⟩ := hf.2.1 t ht (live_at_event hf.1 hp ht htp) v
    ⟨z,accessible_trans (M.time_le_of_mem ht) hz hs,(ofEvent_iff.mp hze).1⟩
  exact ⟨u,q,hq,hqp.trans htp,hE⟩

theorem proposal_of_delivery {M : Model (signature V) P} {N : Nat}
    (hr : Rules M.learner N M.history) {a v : V}
    (del : Occurs M (symbols.deliver a v)) : Occurs M (symbols.propose v) := by
  obtain ⟨d,hd,hD⟩ := del
  obtain ⟨Q,hQ,cert⟩ := (delivery_rule hr hd (ofEvent_iff.mp hD).1).1
  obtain ⟨p,hp,_⟩ := (M.learner a).pairwiseInter hQ hQ
  obtain ⟨t,ht,_,hE⟩ := cert p hp
  have htM := M.history.time_subset hd t ht
  obtain ⟨s,hs,hS⟩ := (echo_rule hr htM hE).1
  have hsM := M.history.time_subset htM s hs
  exact ⟨s,hsM,ofEvent_iff.mpr ⟨hS,hsM⟩⟩

theorem live_observation_of_certificate {M : Model (signature V) P} {N : Nat}
    (hr : Rules M.learner N M.history) (he : EnvOK symbols M) (hf : Fair M)
    {a b v : V}
    (hc : ∀ p, Correlated M symbols.correlationSymb (finalWorld M p) a b)
    (liveQ : ∃ Q ∈ (M.learner b).quorums, ∀ p ∈ Q, IsLive symbols M p M.history.val)
    (del : Occurs M (symbols.deliver a v)) :
    ∃ t ∈ M.history.val, (⟪t⟫ ⊨[M] symbols.live) ∧ ObservedAt M t (symbols.propose v) := by
  obtain ⟨d,hd,hD⟩ := del
  obtain ⟨Q,hQ,cert⟩ := (delivery_rule hr hd (ofEvent_iff.mp hD).1).1
  obtain ⟨R,hR,live⟩ := liveQ
  let p : P := Classical.ofNonempty
  obtain ⟨q,hq,_⟩ := (sat_diamond_pair_iff M (finalWorld M p) a b Formula.seq).mp
    (he (PreHistory.happensBeforeEq_refl _) (hc p)) Q hQ R hR
  obtain ⟨t,ht,htq,hE⟩ := cert q hq.1
  have htM := M.history.time_subset hd t ht
  obtain ⟨s,hs,hS⟩ := (echo_rule hr htM hE).1
  have hsM := M.history.time_subset htM s hs
  exact ⟨t,htM,live_at_event hf.1 (live q hq.2) htM htq,
    s,hs,ofEvent_iff.mpr ⟨hS,hsM⟩⟩

theorem cascade_of_unique {M : Model (signature V) P} {N : Nat}
    (hr : Rules M.learner N M.history) (he : EnvOK symbols M) (hf : Fair M)
    (unique : UniqueOccurrence M symbols.propose) {a b v : V}
    (hc : ∀ p, Correlated M symbols.correlationSymb (finalWorld M p) a b)
    (liveQ : ∃ Q ∈ (M.learner b).quorums, ∀ p ∈ Q, IsLive symbols M p M.history.val)
    (del : Occurs M (symbols.deliver a v))
    (p : P) (hp : IsLive symbols M p M.history.val) : OccursAt M p (symbols.deliver b v) := by
  have observed := live_observation_of_certificate hr he hf hc liveQ del
  have every := live_echoes_unique hr hf unique observed
  obtain ⟨Q,hQ,live⟩ := liveQ
  have cert : ⊨[M] □ᶠ↓[[b]] (symbols.live ∧ᶠ echo v) := by
    intro q
    apply quorum_exists_iff.mpr
    refine ⟨Q,hQ,fun r hr => ?_⟩
    obtain ⟨t,ht,htp,hE⟩ := every r (live r hr)
    exact ⟨t,ht,htp,Sat.and_intro M t (live_at_event hf.1 (live r hr) ht htp) hE⟩
  exact deliver_of_live_echo_quorum hf cert p hp

theorem correct_of_cross_cascade
    (Proto : Protocol (signature V) P symbols) (N : Nat)
    (T : Topology (signature V) P) (base : V → Set P)
    (hbase : ∀ l Q, Q ∈ (T l).quorums ↔ base l ⊆ Q)
    (rules : ∀ M ∈ Proto.executions, Rules M.learner N M.history)
    (environment : ∀ M, Proto.env M → M.learner = T ∧ EnvOK symbols M)
    (fairness : ∀ M, Proto.fair M → Fair M)
    (cross : ∀ M ∈ Proto.executions, Proto.env M → Proto.fair M → ∀ a b v,
      a ≠ b →
      (∀ p, Correlated M symbols.correlationSymb (finalWorld M p) a b) →
      (∃ Q ∈ (M.learner b).quorums, ∀ p ∈ Q, IsLive symbols M p M.history.val) →
      Occurs M (symbols.deliver a v) →
      ∀ p, IsLive symbols M p M.history.val → OccursAt M p (symbols.deliver b v)) :
    Proto.Correct := by
  refine ⟨?_,?_,?_⟩
  · intro M exec env a b v u hc hd he
    obtain ⟨d,hd,hD⟩ := hd
    obtain ⟨e,he,hE⟩ := he
    have hr := rules M exec
    exact certificates_agree hr (environment M env).2 hc hd he
      (delivery_rule hr hd (ofEvent_iff.mp hD).1).1
      (delivery_rule hr he (ofEvent_iff.mp hE).1).1
  · intro M exec env fair l v hQ hU hO p hp
    have hf := fairness M fair
    have every := live_echoes_unique (rules M exec) hf hU hO
    obtain ⟨Q,hQ,live⟩ := hQ
    have cert : ⊨[M] □ᶠ↓[[l]] (symbols.live ∧ᶠ echo v) := by
      intro q
      apply quorum_exists_iff.mpr
      refine ⟨Q,hQ,fun r hr => ?_⟩
      obtain ⟨t,ht,htp,hE⟩ := every r (live r hr)
      exact ⟨t,ht,htp,Sat.and_intro M t (live_at_event hf.1 (live r hr) ht htp) hE⟩
    exact deliver_of_live_echo_quorum hf cert p hp
  · intro M exec env fair a b v hc liveQ del p hp
    by_cases same : a = b
    · subst b
      have hr := rules M exec
      have ht := (environment M env).1
      have hf := fairness M fair
      obtain ⟨d,hd,hD⟩ := del
      obtain ⟨Q,hQ,cert⟩ := (delivery_rule hr hd (ofEvent_iff.mp hD).1).1
      obtain ⟨R,hR,live⟩ := liveQ
      have bQ := (hbase a Q).mp (ht ▸ hQ)
      have bR := (hbase a R).mp (ht ▸ hR)
      have baseQ : base a ∈ (M.learner a).quorums := by
        rw [ht]
        exact (hbase a (base a)).mpr (fun _ h => h)
      have all : ⊨[M] □ᶠ↓[[a]] (symbols.live ∧ᶠ echo v) := by
        intro q
        apply quorum_exists_iff.mpr
        refine ⟨base a,baseQ,fun r hr => ?_⟩
        obtain ⟨t,ht,htp,hE⟩ := cert r (bQ hr)
        have htM := M.history.time_subset hd t ht
        exact ⟨t,htM,htp,Sat.and_intro M t
          (live_at_event hf.1 (live r (bR hr)) htM htp) (ofEvent_iff.mpr ⟨hE,htM⟩)⟩
      exact deliver_of_live_echo_quorum hf all p hp
    · exact cross M exec env fair a b v same hc liveQ del p hp

theorem correct_of_no_cross_delivery
    (Proto : Protocol (signature V) P symbols) (N : Nat)
    (T : Topology (signature V) P) (base : V → Set P)
    (hbase : ∀ l Q, Q ∈ (T l).quorums ↔ base l ⊆ Q)
    (rules : ∀ M ∈ Proto.executions, Rules M.learner N M.history)
    (environment : ∀ M, Proto.env M → M.learner = T ∧ EnvOK symbols M)
    (fairness : ∀ M, Proto.fair M → Fair M)
    (cross : ∀ M ∈ Proto.executions, Proto.env M → Proto.fair M → ∀ a b v,
      a ≠ b →
      (∀ p, Correlated M symbols.correlationSymb (finalWorld M p) a b) →
      (∃ Q ∈ (M.learner b).quorums, ∀ p ∈ Q, IsLive symbols M p M.history.val) →
      Occurs M (symbols.deliver a v) → False) : Proto.Correct :=
  correct_of_cross_cascade Proto N T base hbase rules environment fairness
    (fun M exec env fair a b v ne corr live del _ _ =>
      (cross M exec env fair a b v ne corr live del).elim)

theorem correct_of_diagonal_or_unique_after_delivery
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (N : Nat) (hstable : EnvironmentStable T κ N)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values)
    (base : V → Set P)
    (hbase : ∀ l Q, Q ∈ (T l).quorums ↔ base l ⊆ Q)
    (cross : ∀ M : Model (signature V) P, Rules M.learner N M.history →
      M.learner = T → corrOf symbols M = κ → EnvOK symbols M → ∀ a b v,
      (∀ p, Correlated M symbols.correlationSymb (finalWorld M p) a b) →
      Occurs M (symbols.deliver a v) →
      a = b ∨ UniqueOccurrence M symbols.propose) :
    (protocol T κ N hstable participants hparticipants values hvalues).Correct := by
  refine ⟨?_,?_,?_⟩
  · intro M hr henv a b v u hc hd he
    obtain ⟨d,hd,hD⟩ := hd
    obtain ⟨e,he,hE⟩ := he
    exact certificates_agree hr henv.2.2 hc hd he
      (delivery_rule hr hd (ofEvent_iff.mp hD).1).1
      (delivery_rule hr he (ofEvent_iff.mp hE).1).1
  · intro M hr henv hf l v hQ hU hO p hp
    have every := live_echoes_unique hr hf hU hO
    obtain ⟨Q,hQ,live⟩ := hQ
    have cert : ⊨[M] □ᶠ↓[[l]] (symbols.live ∧ᶠ echo v) := by
      intro q
      apply quorum_exists_iff.mpr
      refine ⟨Q,hQ,fun r hr => ?_⟩
      obtain ⟨t,ht,htp,hE⟩ := every r (live r hr)
      exact ⟨t,ht,htp,Sat.and_intro M t (live_at_event hf.1 (live r hr) ht htp) hE⟩
    exact deliver_of_live_echo_quorum hf cert p hp
  · intro M hr henv hf a b v hc liveQ del p hp
    rcases cross M hr henv.1 henv.2.1 henv.2.2 a b v hc del with same | unique
    · subst b
      obtain ⟨d,hd,hD⟩ := del
      obtain ⟨Q,hQ,cert⟩ := (delivery_rule hr hd (ofEvent_iff.mp hD).1).1
      obtain ⟨R,hR,live⟩ := liveQ
      have bQ := (hbase a Q).mp (henv.1 ▸ hQ)
      have bR := (hbase a R).mp (henv.1 ▸ hR)
      have baseQ : base a ∈ (M.learner a).quorums := by
        rw [henv.1]
        exact (hbase a (base a)).mpr (fun _ h => h)
      have all : ⊨[M] □ᶠ↓[[a]] (symbols.live ∧ᶠ echo v) := by
        intro q
        apply quorum_exists_iff.mpr
        refine ⟨base a,baseQ,fun r hr => ?_⟩
        obtain ⟨t,ht,htp,hE⟩ := cert r (bQ hr)
        have htM := M.history.time_subset hd t ht
        exact ⟨t,htM,htp,Sat.and_intro M t
          (live_at_event hf.1 (live r (bR hr)) htM htp) (ofEvent_iff.mpr ⟨hE,htM⟩)⟩
      exact deliver_of_live_echo_quorum hf all p hp
    · exact cascade_of_unique hr henv.2.2 hf unique hc liveQ del p hp

theorem correct_of_diagonal_or_unique
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (N : Nat) (hstable : EnvironmentStable T κ N)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values)
    (base : V → Set P)
    (hbase : ∀ l Q, Q ∈ (T l).quorums ↔ base l ⊆ Q)
    (cross : ∀ M : Model (signature V) P, Rules M.learner N M.history →
      M.learner = T → corrOf symbols M = κ → EnvOK symbols M → ∀ a b,
      (∀ p, Correlated M symbols.correlationSymb (finalWorld M p) a b) →
      a = b ∨ UniqueOccurrence M symbols.propose) :
    (protocol T κ N hstable participants hparticipants values hvalues).Correct :=
  correct_of_diagonal_or_unique_after_delivery T κ N hstable participants hparticipants
    values hvalues base hbase (fun M hr ht hk he a b _ hc _ => cross M hr ht hk he a b hc)

theorem correct_of_diagonal_or_no_conflict
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (N : Nat) (hstable : EnvironmentStable T κ N)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values)
    (base : V → Set P)
    (hbase : ∀ l Q, Q ∈ (T l).quorums ↔ base l ⊆ Q)
    (cross : ∀ M : Model (signature V) P, Rules M.learner N M.history →
      M.learner = T → corrOf symbols M = κ → EnvOK symbols M → ∀ a b,
      (∀ p, Correlated M symbols.correlationSymb (finalWorld M p) a b) →
      a = b ∨ ∀ u v, Occurs M (symbols.propose u) → Occurs M (symbols.propose v) → u = v) :
    (protocol T κ N hstable participants hparticipants values hvalues).Correct := by
  apply correct_of_diagonal_or_unique_after_delivery T κ N hstable participants hparticipants
    values hvalues base hbase
  intro M hr ht hk he a b v hc del
  rcases cross M hr ht hk he a b hc with same | unique
  · exact Or.inl same
  · have proposed := proposal_of_delivery hr del
    exact Or.inr ⟨v,proposed,fun u hu => unique u v hu proposed⟩

/-- info: 'ModalDistribution.LowerBound.PaddedEcho.correct_of_diagonal_or_unique' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correct_of_diagonal_or_unique

end ModalDistribution.LowerBound.PaddedEcho
