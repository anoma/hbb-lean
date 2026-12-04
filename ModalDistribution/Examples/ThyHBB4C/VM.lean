import ModalDistribution.Examples.ThyHBB4C.LivenessTwo
import ModalDistribution.Examples.ThyHBB4C.StrictDepth
import ModalDistribution.Examples.ThyHBB4C.FastPath

/-!
# Correctness of `ThyHBB4C`

`ProtocolVM` isolates the instances of causal monotonicity that the CM proofs
actually use, in a single axiom `VoteMonotonicity`: the target of an observed
vote keeps the observer's correlations at the vote event, for every round-zero
vote (the base case) and for the later vote of a same-signer, same-round switch
between correlated learners (the inductive step). The chains are strict, so no
monotonicity is needed when extending them. Causal monotonicity implies it
(`ProtocolCM.toVM`), and the `CM` namespace at the end re-exports every result.

* **Slow path.** `agreementSlow`, `livenessOne`, `livenessTwoSlow`: the three
  correctness properties for `deliverSlow`, with no further assumption.
* **Fast path.** `agreementFast`: for a learner `a` with `seqQuorum a` valid at
  the end of time, a fast `a`-delivery agrees with every delivery — fast or
  slow — for a correlated learner. `agreement` combines the two; `livenessTwoFast`
  transfers a fast delivery to a slow one.

Each has a `_modal` form in the notation of the paper.
-/

namespace ModalDistribution.Examples.ThyHBB4C.VM
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable {M : Model S P} {σ : ProtocolSignature S}

/-- Conflicting votes of ranks `≥ r` for learners in the observer's row force a
strict chain of index `r + 1` ending at the observer. -/
theorem conflict_yields_strict_depth_chain (h : ProtocolVM M σ) {w : World P S.EventType}
    (hw : w.time ⪯ M.history.val) {a b c v u : S.Value} {r n k : Nat}
    (hb : Correlated M σ.correlationSymb w a b) (hc : Correlated M σ.correlationSymb w a c) (hvu : v ≠ u)
    (hn : r ≤ n) (hk : r ≤ k)
    (hv : ObservedAt M w (σ.vote b v n))
    (hu : ObservedAt M w (σ.vote c u k)) :
    StrictEndingDepthChain M (Correlated M σ.correlationSymb) a w (r + 1) := by
  induction r generalizing w b c v u n k with
  | zero =>
    obtain ⟨V⟩ := minimal_vote h.toBaseProtocol hw hb hn hv
    obtain ⟨U⟩ := minimal_vote h.toBaseProtocol hw hc hk hu
    -- A minimal rank-zero vote is echo-based, or its transfer source lies outside
    -- the observer's row and (by vote monotonicity) inside the row at the vote.
    have classify : ∀ {x}, (X : MinimalVote (M := M) (σ := σ) w a x 0) →
        (⟪w⟫ ⊨[M] σ.echoCertificate X.target x) ∨
          StrictEndingDepthChain M (Correlated M σ.correlationSymb) a w 1 := by
      intro x X
      have hX := predecessor_possible hw X.before
      rcases h.vote0? hX X.vote with he | ⟨s, _, hls, ht⟩
      · exact Or.inl (quorum_lift hw X.before he)
      · by_cases hs : Correlated M σ.correlationSymb w a s
        · obtain ⟨e, he, hv⟩ := observedAt_iff.mpr ht
          exact False.elim (X.minimal e he s _ hs (Nat.zero_le _) hv)
        · have hmono := h.voteMonotone hw X.before X.vote (Or.inl rfl)
          have hta : Correlated M σ.correlationSymb X.event X.target a :=
            hmono a (h.correlationSymm hw X.correlated)
          have hincl : ∀ y, Correlated M σ.correlationSymb w a y →
              Correlated M σ.correlationSymb X.event a y := by
            intro y hy
            exact h.correlationTrans hX (h.correlationSymm hX hta)
              (hmono y (h.correlationTrans hw (h.correlationSymm hw X.correlated) hy))
          have has : Correlated M σ.correlationSymb X.event a s :=
            h.correlationTrans hX (h.correlationSymm hX hta) hls
          exact Or.inr (strictEndingDepthChain_append
            (strictEndingDepthChain_zero hX ⟨X.target, h.correlationSymm hX hta⟩)
            X.before hw ⟨hincl, s, has, hs⟩ ⟨X.target, X.correlated⟩)
    rcases classify V with hV | hV
    · rcases classify U with hU | hU
      · have hVU := h.correlationTrans hw (h.correlationSymm hw V.correlated) U.correlated
        obtain ⟨e, f, he, hf, hp, hve, huf, hord⟩ := quorum_pair h.toBaseProtocol hw hVU hV hU
        have eq : v = u := by
          rcases hord with hef | hfe | rfl
          · exact (h.echoNE (predecessor_possible hw hf) huf
              ((Sat.past _ _ _).mpr ⟨e, hef, hp, hve⟩)).symm
          · exact h.echoNE (predecessor_possible hw he) hve
              ((Sat.past _ _ _).mpr ⟨f, hfe, hp.symm, huf⟩)
          · have heq := ((Sat.ofEvent _ _ _).mp hve).1.symm.trans
              ((Sat.ofEvent _ _ _).mp huf).1
            have ha := congrArg (fun e : MaybeEvent S.EventType =>
              match e with | .none => [] | .some x => x.args) heq
            exact (List.cons.inj ha).1
        exact False.elim (hvu eq)
      · exact hU
    · exact hV
  | succ r ih =>
    obtain ⟨V⟩ := minimal_vote h.toBaseProtocol hw hb hn hv
    obtain ⟨U⟩ := minimal_vote h.toBaseProtocol hw hc hk hu
    have hVU := h.correlationTrans hw (h.correlationSymm hw V.correlated) U.correlated
    obtain ⟨e, f, he, hf, hplace, hve, huf, hord⟩ :=
      quorum_pair_before h.toBaseProtocol hw V.before U.before hVU
        (h.voteN? (predecessor_possible hw V.before) V.vote)
        (h.voteN? (predecessor_possible hw U.before) U.vote)
    have step : ∀ {v u}, v ≠ u →
        (V : MinimalVote (M := M) (σ := σ) w a v (r + 1)) →
        (U : MinimalVote (M := M) (σ := σ) w a u (r + 1)) →
        ∀ e f, e ≪ V.event → f ≪ U.event →
        (⟪e⟫ ⊨[M] σ.vote V.target v r) →
        (⟪f⟫ ⊨[M] σ.vote U.target u r) → e ≪ f → e.place = f.place →
        StrictEndingDepthChain M (Correlated M σ.correlationSymb) a w (r + 1 + 1) := by
      intro v u hvu V U e f he hf hve huf hef hplace
      have hfw := accessible_trans hw hf U.before
      have hfpos := predecessor_possible hw hfw
      have hVUw := h.correlationTrans hw (h.correlationSymm hw V.correlated) U.correlated
      -- Vote monotonicity at the later vote of the switch: `U.target`'s row at `f`
      -- contains its row at `w`.
      have hsw := h.voteMonotone hw hfw huf
        (Or.inr ⟨V.target, v, hvu, hVUw, (Sat.past _ _ _).mpr ⟨e, hef, hplace, hve⟩⟩)
      have hUa : Correlated M σ.correlationSymb f U.target a :=
        hsw a (h.correlationSymm hw U.correlated)
      have hincl : ∀ y, Correlated M σ.correlationSymb w a y →
          Correlated M σ.correlationSymb f a y := by
        intro y hy
        exact h.correlationTrans hfpos (h.correlationSymm hfpos hUa)
          (hsw y (h.correlationTrans hw (h.correlationSymm hw U.correlated) hy))
      have haV := hincl V.target V.correlated
      have haU := h.correlationSymm hfpos hUa
      have hVU := h.correlationTrans hfpos (h.correlationSymm hfpos haV) haU
      have hPast : ObservedAt M f (σ.vote V.target v r) := ⟨e, hef, hve⟩
      obtain ⟨c, k, hrk, hcU, hcv⟩ := h.voteNE hfpos huf
        ((Sat.past _ _ _).mpr ⟨e, hef, hplace, hve⟩) (h.correlationSymm hfpos hVU) hvu
      have hcv := observedAt_iff.mpr hcv
      have hac := h.correlationTrans hfpos haU hcU
      have hnot : ¬ Correlated M σ.correlationSymb w a c := by
        intro hc
        obtain ⟨g, hgf, hgv⟩ := hcv
        exact U.minimal g (accessible_trans (predecessor_possible hw U.before) hgf hf)
          c k hc (by omega) hgv
      have chain := ih hfpos haV hac hvu (Nat.le_refl r) (by omega : r ≤ k) hPast hcv
      exact strictEndingDepthChain_append chain hfw hw ⟨hincl, c, hac, hnot⟩
        ⟨V.target, V.correlated⟩
    rcases hord with hef | hfe | heq
    · exact step hvu V U e f he hf hve huf hef hplace
    · exact step (Ne.symm hvu) U V f e hf he huf hve hfe hplace.symm
    · subst f
      exact False.elim (hvu (vote_value_eq hve huf))

/-- A vote at the depth threshold dominates all conflicting votes in its row. -/
theorem conflicting_rank_lt (h : ProtocolVM M σ) {w : World P S.EventType}
    (hw : w.time ⪯ M.history.val) {a b c v u : S.Value} {n k : Nat}
    (hb : Correlated M σ.correlationSymb w a b) (hc : Correlated M σ.correlationSymb w a c) (hvu : v ≠ u)
    (hn : maxDepth M (Correlated M σ.correlationSymb) a ≤ n)
    (hv : ObservedAt M w (σ.vote b v n))
    (hu : ObservedAt M w (σ.vote c u k)) :
    k < maxDepth M (Correlated M σ.correlationSymb) a := by
  by_cases hk : k < maxDepth M (Correlated M σ.correlationSymb) a
  · exact hk
  have hchain := conflict_yields_strict_depth_chain h hw hb hc hvu hn (by omega) hv hu
  have hbound := strictEndingDepthChain_le hchain
  omega

/-! ## The slow path -/

/-- Slow deliveries observed at a correlated world agree, even with unequal
budgets. -/
theorem agreementSlow_at (h : ProtocolVM M σ) {w : World P S.EventType}
    (hw : w.time ⪯ M.history.val) {a b v u : S.Value}
    (hab : Correlated M σ.correlationSymb w a b)
    (hv : ObservedAt M w (σ.deliverSlow a v))
    (hu : ObservedAt M w (σ.deliverSlow b u)) : v = u := by
  have hba := h.correlationSymm hw hab
  have haa := h.correlationTrans hw hab hba
  have hbb := h.correlationTrans hw hba hab
  have hda := h.depthBound_dominates a
  have hdb := h.depthBound_dominates b
  have hv' := quorum_witness (slow_certificate h.toBaseProtocol hw hv)
  have hu' := quorum_witness (slow_certificate h.toBaseProtocol hw hu)
  by_cases heq : v = u
  · exact heq
  apply False.elim
  by_cases hle : σ.depthBound a ≤ σ.depthBound b
  · have hlt := conflicting_rank_lt h hw haa hab heq (by omega) hv' hu'
    omega
  · have hlt := conflicting_rank_lt h hw hbb hba (Ne.symm heq) (by omega) hu' hv'
    omega

/-- **Agreement (slow).** When every final participant correlates the learners,
slow deliveries agree. -/
theorem agreementSlow (h : ProtocolVM M σ) {a b v u : S.Value}
    (hab : ∀ p, Correlated M σ.correlationSymb (finalWorld M p) a b)
    (hv : Occurs M (σ.deliverSlow a v)) (hu : Occurs M (σ.deliverSlow b u)) : v = u :=
  agreementSlow_at h (PreHistory.happensBeforeEq_refl _) (hab (Classical.ofNonempty)) hv hu

/-- **Liveness 1.** A uniquely proposed value observed by a live participant is
slowly delivered by every live participant. -/
theorem livenessOne (h : ProtocolVM M σ) {l v : S.Value}
    (hLiveQuorum : ∃ Q ∈ (M.learner l).quorums,
      ∀ p ∈ Q, ⟪finalWorld M p⟫ ⊨[M] σ.live)
    (hUnique : UniqueOccurrence M σ.propose)
    (hObserved : ∃ e ∈ M.history.val,
      (⟪e⟫ ⊨[M] σ.live) ∧ ObservedAt M e (σ.propose v))
    (p : P) (hLive : ⟪finalWorld M p⟫ ⊨[M] σ.live) :
    OccursAt M p (σ.deliverSlow l v) :=
  ThyHBB4C.livenessOne h.toBaseProtocol hLiveQuorum hUnique hObserved p hLive

/-- Once the source's decision-rank vote for `v` has been observed, `v` is
uncontested or outranked throughout the row: every conflicting vote has rank below
the source's budget, so that vote outranks it. -/
theorem uoo_of_observed_vote (h : ProtocolVM M σ) {a b v : S.Value}
    (hab : ∀ p, Correlated M σ.correlationSymb (finalWorld M p) a b)
    {t : World P S.EventType} (ht : t ∈ M.history.val)
    (hvote : ObservedAt M t (σ.vote a v (σ.depthBound a))) :
    UncontestedOrOutranked M σ t b v := by
  have hw : t.time ⪯ M.history.val := M.time_le_of_mem ht
  have habt : Correlated M σ.correlationSymb t a b :=
    h.correlationPast (w := finalWorld M t.place) (PreHistory.happensBeforeEq_refl _)
      (hab t.place) ht rfl
  have haa := h.correlationTrans hw habt (h.correlationSymm hw habt)
  have hda := h.depthBound_dominates a
  intro d u k hdb huv hu
  have had := h.correlationTrans hw habt (h.correlationSymm hw hdb)
  have hlt := conflicting_rank_lt h hw haa had (Ne.symm huv) hda hvote hu
  exact ⟨a, σ.depthBound a, by omega, habt, hvote⟩

/-- **Liveness 2 (slow).** A slow delivery transfers between permanently
correlated learners when the destination has a live quorum. -/
theorem livenessTwoSlow (h : ProtocolVM M σ) {a b v : S.Value}
    (hCorrelation : ∀ p, Correlated M σ.correlationSymb (finalWorld M p) a b)
    (hLiveQuorum : ∃ Q ∈ (M.learner b).quorums,
      ∀ p ∈ Q, ⟪finalWorld M p⟫ ⊨[M] σ.live)
    (hDelivered : Occurs M (σ.deliverSlow a v))
    (p : P) (hLive : ⟪finalWorld M p⟫ ⊨[M] σ.live) :
    OccursAt M p (σ.deliverSlow b v) :=
  livenessTwo_slow_of_uoo h.toBaseProtocol
    (fun _ ht hv => uoo_of_observed_vote h hCorrelation ht hv)
    hCorrelation hLiveQuorum hDelivered p hLive

/-! ## The fast path -/

/-- At a world where `a` has a sequential quorum, an observed fast `a`-delivery
agrees with every observed delivery for a learner correlated with `a`. -/
theorem agreementFast_at (h : ProtocolVM M σ) {w : World P S.EventType}
    (hw : w.time ⪯ M.history.val) {a b v u : S.Value}
    (hab : Correlated M σ.correlationSymb w a b)
    (hQa : SequentialQuorumAt M a w)
    (hv : ObservedAt M w (σ.deliverFast a v))
    (hu : ObservedAt M w (σ.deliver b u)) : v = u := by
  have hechoa := fast_echoes h.toBaseProtocol hw hv
  rcases observed_deliver_iff.mp hu with hu | hu
  · -- `b` delivered slowly: its certificate contains a vote, which is for `v`.
    exact (value_of_echo_unanimity_at h.toBaseProtocol h.voteMonotone hw hQa hechoa hab
      (quorum_witness (slow_certificate h.toBaseProtocol hw hu))).symm
  · -- Both fast: a member of `a`'s sequential quorum echoed both values.
    have hechob := fast_echoes h.toBaseProtocol hw hu
    obtain ⟨Q, hQ, hQseq⟩ := hQa
    obtain ⟨q, hq⟩ := Semifilter.quorum_nonempty hQ
    have hseq := hQseq q hq
    obtain ⟨e, he, heq, hve⟩ := hechoa q hseq
    obtain ⟨f, hf, hfq, huf⟩ := hechob q hseq
    exact echo_unique_of_sequential h.toBaseProtocol hw hseq he hf heq hfq hve huf

/-- `seqQuorum a` valid at the end of time, with `a ⋈ b` at every final world,
gives `a` a sequential quorum at every possible world. -/
theorem sequentialQuorumAt_of_valid (h : ProtocolVM M σ) {a b : S.Value}
    (hab : ∀ p, Correlated M σ.correlationSymb (finalWorld M p) a b)
    (hsafe : ⊨[M] σ.seqQuorum a) {w : World P S.EventType} (hw : w.time ⪯ M.history.val) :
    SequentialQuorumAt M a w := by
  let p : P := Classical.ofNonempty
  have hpos : (finalWorld M p).time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  exact sequentialQuorumAt_of_seqQuorum hw (hsafe p)
    (h.correlationTrans hpos (hab p) (h.correlationSymm hpos (hab p)))

/-- **Agreement (fast).** If `seqQuorum a` is valid at the end of time and every
final participant correlates `a` and `b`, a fast `a`-delivery agrees with every
`b`-delivery, fast or slow. -/
theorem agreementFast (h : ProtocolVM M σ) {a b v u : S.Value}
    (hab : ∀ p, Correlated M σ.correlationSymb (finalWorld M p) a b)
    (hsafe : ⊨[M] σ.seqQuorum a)
    (hv : Occurs M (σ.deliverFast a v)) (hu : Occurs M (σ.deliver b u)) : v = u :=
  agreementFast_at h (PreHistory.happensBeforeEq_refl _) (hab (Classical.ofNonempty))
    (sequentialQuorumAt_of_valid h hab hsafe (PreHistory.happensBeforeEq_refl _)) hv hu

/-- **Agreement.** If `seqQuorum` is valid at the end of time for both learners
and every final participant correlates them, all their deliveries agree. -/
theorem agreement (h : ProtocolVM M σ) {a b v u : S.Value}
    (hab : ∀ p, Correlated M σ.correlationSymb (finalWorld M p) a b)
    (hsafea : ⊨[M] σ.seqQuorum a) (hsafeb : ⊨[M] σ.seqQuorum b)
    (hv : Occurs M (σ.deliver a v)) (hu : Occurs M (σ.deliver b u)) : v = u := by
  have hba : ∀ p, Correlated M σ.correlationSymb (finalWorld M p) b a :=
    fun p => h.correlationSymm (PreHistory.happensBeforeEq_refl _) (hab p)
  rcases occurs_deliver_iff.mp hv with hv' | hv'
  · rcases occurs_deliver_iff.mp hu with hu' | hu'
    · exact agreementSlow h hab hv' hu'
    · exact (agreementFast h hba hsafeb hu' hv).symm
  · exact agreementFast h hab hsafea hv' hu

/-- After a fast `a`-delivery (with `seqQuorum a`), `v` is uncontested throughout
the row at every event: no conflicting vote exists. -/
theorem uoo_of_fast (h : ProtocolVM M σ) {a b v : S.Value}
    (hab : ∀ p, Correlated M σ.correlationSymb (finalWorld M p) a b)
    (hsafe : ⊨[M] σ.seqQuorum a)
    (hdel : Occurs M (σ.deliverFast a v))
    {t : World P S.EventType} (ht : t ∈ M.history.val) :
    UncontestedOrOutranked M σ t b v := by
  let w := finalWorld M t.place
  have hw : w.time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  have htw : t.time ⪯ M.history.val := M.time_le_of_mem ht
  have habt : Correlated M σ.correlationSymb t a b :=
    h.correlationPast (w := w) hw (hab t.place) ht rfl
  intro d u k hdb huv hu
  have had := h.correlationTrans htw habt (h.correlationSymm htw hdb)
  obtain ⟨g, hg, hv⟩ := hu
  exact absurd (value_of_echo_unanimity h.toBaseProtocol h.voteMonotone hw
    (sequentialQuorumAt_of_valid h hab hsafe hw) (fast_echoes h.toBaseProtocol hw hdel)
    _ htw (Or.inl ht) rfl hg had hv) huv

/-- **Liveness 2 (fast).** If `seqQuorum a` is valid at the end of time, a fast
`a`-delivery makes every live participant slowly deliver the same value for a
permanently correlated learner with a live quorum. -/
theorem livenessTwoFast (h : ProtocolVM M σ) {a b v : S.Value}
    (hCorrelation : ∀ p, Correlated M σ.correlationSymb (finalWorld M p) a b)
    (hsafe : ⊨[M] σ.seqQuorum a)
    (hLiveQuorum : ∃ Q ∈ (M.learner b).quorums,
      ∀ p ∈ Q, ⟪finalWorld M p⟫ ⊨[M] σ.live)
    (hDelivered : Occurs M (σ.deliverFast a v))
    (p : P) (hLive : ⟪finalWorld M p⟫ ⊨[M] σ.live) :
    OccursAt M p (σ.deliverSlow b v) :=
  livenessTwo_fast_of_uoo h.toBaseProtocol
    (fun _ ht => uoo_of_fast h hCorrelation hsafe hDelivered ht) hLiveQuorum hDelivered p hLive

/-! ## The paper's modal notation -/

/-- **Agreement (slow)**: if `⊨ □(a ⋈ b)` then
`⊨ ♢↓DeliverSlow(a, v) ⇒ ♢↓DeliverSlow(b, u) ⇒ v = u`. -/
theorem agreementSlow_modal (h : ProtocolVM M σ) {a b v u : S.Value}
    (hab : ⊨[M] □ᶠ[] (σ.correlation a b)) :
    ⊨[M] (♢ᶠ↓[[]] (σ.deliverSlow a v)) ⇒ᶠ (♢ᶠ↓[[]] (σ.deliverSlow b u)) ⇒ᶠ (v ≃ᶠ u) :=
  occurrence_agreement_iff.mp (agreementSlow h (correlated_final_iff_end.mpr hab))

/-- **Agreement (fast)**: if `⊨ □(a ⋈ b)` and `⊨ a ⋈ a ⇒ □[a] seq` then
`⊨ ♢↓DeliverFast(a, v) ⇒ ♢↓Deliver(b, u) ⇒ v = u`. -/
theorem agreementFast_modal (h : ProtocolVM M σ) {a b v u : S.Value}
    (hab : ⊨[M] □ᶠ[] (σ.correlation a b)) (hsafe : ⊨[M] σ.seqQuorum a) :
    ⊨[M] (♢ᶠ↓[[]] (σ.deliverFast a v)) ⇒ᶠ (♢ᶠ↓[[]] (σ.deliver b u)) ⇒ᶠ (v ≃ᶠ u) :=
  occurrence_agreement_iff.mp (agreementFast h (correlated_final_iff_end.mpr hab) hsafe)

/-- **Agreement**: if `⊨ □(a ⋈ b)`, `⊨ a ⋈ a ⇒ □[a] seq` and `⊨ b ⋈ b ⇒ □[b] seq` then
`⊨ ♢↓Deliver(a, v) ⇒ ♢↓Deliver(b, u) ⇒ v = u`. -/
theorem agreement_modal (h : ProtocolVM M σ) {a b v u : S.Value}
    (hab : ⊨[M] □ᶠ[] (σ.correlation a b))
    (hsafea : ⊨[M] σ.seqQuorum a) (hsafeb : ⊨[M] σ.seqQuorum b) :
    ⊨[M] (♢ᶠ↓[[]] (σ.deliver a v)) ⇒ᶠ (♢ᶠ↓[[]] (σ.deliver b u)) ⇒ᶠ (v ≃ᶠ u) :=
  occurrence_agreement_iff.mp
    (agreement h (correlated_final_iff_end.mpr hab) hsafea hsafeb)

/-- **Liveness 1**: if `⊨ □[l] live` and `⊨ ∃! u, ♢↓Propose(u)` then
`⊨ ♢↓(live ∧ ♢↓Propose(v)) ⇒ live ⇒ ↕DeliverSlow(l, v)`. -/
theorem livenessOne_modal (h : ProtocolVM M σ) {l v : S.Value}
    (hLiveQuorum : ⊨[M] □ᶠ[[l]] σ.live)
    (hUnique : ⊨[M] ∃!ᶠ u ↦ ♢ᶠ↓[[]] (σ.propose u)) :
    ⊨[M] (♢ᶠ↓[[]] (σ.live ∧ᶠ ♢ᶠ↓[[]] (σ.propose v))) ⇒ᶠ
      σ.live ⇒ᶠ ↕ᶠ (σ.deliverSlow l v) :=
  ThyHBB4C.livenessOne_modal h.toBaseProtocol hLiveQuorum hUnique

/-- **Liveness 2 (slow)**: if `⊨ □(a ⋈ b)` and `⊨ □[b] live` then
`⊨ ♢↓DeliverSlow(a, v) ⇒ live ⇒ ↕DeliverSlow(b, v)`. -/
theorem livenessTwoSlow_modal (h : ProtocolVM M σ) {a b v : S.Value}
    (hCorrelation : ⊨[M] □ᶠ[] (σ.correlation a b))
    (hLiveQuorum : ⊨[M] □ᶠ[[b]] σ.live) :
    ⊨[M] (♢ᶠ↓[[]] (σ.deliverSlow a v)) ⇒ᶠ σ.live ⇒ᶠ ↕ᶠ (σ.deliverSlow b v) :=
  occurrence_liveness_iff.mp (livenessTwoSlow h
    (correlated_final_iff_end.mpr hCorrelation) (quorum_final_iff_end.mpr hLiveQuorum))

/-- **Liveness 2 (fast)**: if `⊨ □(a ⋈ b)`, `⊨ a ⋈ a ⇒ □[a] seq` and `⊨ □[b] live` then
`⊨ ♢↓DeliverFast(a, v) ⇒ live ⇒ ↕DeliverSlow(b, v)`. -/
theorem livenessTwoFast_modal (h : ProtocolVM M σ) {a b v : S.Value}
    (hCorrelation : ⊨[M] □ᶠ[] (σ.correlation a b)) (hsafe : ⊨[M] σ.seqQuorum a)
    (hLiveQuorum : ⊨[M] □ᶠ[[b]] σ.live) :
    ⊨[M] (♢ᶠ↓[[]] (σ.deliverFast a v)) ⇒ᶠ σ.live ⇒ᶠ ↕ᶠ (σ.deliverSlow b v) :=
  occurrence_liveness_iff.mp (livenessTwoFast h
    (correlated_final_iff_end.mpr hCorrelation) hsafe (quorum_final_iff_end.mpr hLiveQuorum))

end ModalDistribution.Examples.ThyHBB4C.VM

namespace ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable {M : Model S P} {σ : ProtocolSignature S}

/-- Causal monotonicity gives vote monotonicity. -/
theorem ProtocolCM.voteMonotone (h : ProtocolCM M σ) : VoteMonotonicity M σ := by
  intro w hw g c v n hg _ _ a ha
  exact h.causalMonotone hw ha hg

/-- CM ⇒ VM. -/
theorem ProtocolCM.toVM (h : ProtocolCM M σ) : ProtocolVM M σ :=
  { h.toBaseProtocol with voteMonotone := h.voteMonotone }

end ModalDistribution.Examples.ThyHBB4C
