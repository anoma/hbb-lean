import ModalDistribution.LowerBound.GuardedRecovery.LearnerEchoRankSafety

/-!
# Full-certificate agreement with learner-indexed roots

Two conflicting rank-`r` certificates force `r + 2` strict correlation-row
changes. The proof minimizes certificates within the observer's correlation
row, then applies the existing vote-conflict theorem to their sequential
intersection signer. Only `VoteRules` and the original environment are required.
-/

namespace ModalDistribution.LowerBound.LearnerEchoCertificateSafety

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open LearnerEchoRankSafety
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable {M : Model S P} {σ : ThyHBB4C.ProtocolSignature S}
variable {Root : World P S.EventType → S.Value → S.Value → Prop}

/-- The higher-rank premise alone supplies a certificate at each smaller rank. -/
theorem cert_of_higher_vote (h : VoteRules M σ Root) {g : World P S.EventType}
    (hg : g.time ⪯ M.history.val) {d u : S.Value} {r m : Nat} (hrm : r < m)
    (hv : ⟪g⟫ ⊨[M] σ.vote d u m) :
    ∃ g', (g' ≪ g ∨ g' = g) ∧ (⟪g'⟫ ⊨[M] σ.voteCertificate d u r) := by
  obtain ⟨i, rfl⟩ : ∃ i, m = r + 1 + i := ⟨m - (r + 1), by omega⟩
  clear hrm
  induction i generalizing g with
  | zero => exact ⟨g, Or.inr rfl, h.voteN? hg hv⟩
  | succ i ih =>
    have hcert := h.voteN? hg hv
    obtain ⟨g₁, hg₁, hv₁⟩ := quorum_witness hcert
    obtain ⟨g', hg', hc⟩ := ih (predecessor_possible hg hg₁) hv₁
    refine ⟨g', Or.inl ?_, hc⟩
    rcases hg' with hg' | rfl
    · exact accessible_trans hg hg' hg₁
    · exact hg₁

private theorem before_of_before_le {w x e : World P S.EventType}
    (hw : w.time ⪯ M.history.val) (he : e ≪ x) (hx : x ≪ w ∨ x = w) : e ≪ w := by
  rcases hx with hx | rfl
  · exact accessible_trans hw he hx
  · exact he

private structure MinimalCertificate (w : World P S.EventType)
    (a v : S.Value) (r : Nat) where
  event : World P S.EventType
  target : S.Value
  before : event ≪ w ∨ event = w
  correlated : Correlated M σ.correlationSymb w a target
  certificate : ⟪event⟫ ⊨[M] σ.voteCertificate target v r
  minimal : ∀ u, u ≪ event → ∀ b, Correlated M σ.correlationSymb w a b →
    ¬ (⟪u⟫ ⊨[M] σ.voteCertificate b v r)

private theorem minimal_certificate {w : World P S.EventType}
    (hw : w.time ⪯ M.history.val) {a b v : S.Value} {r : Nat}
    (hb : Correlated M σ.correlationSymb w a b)
    (hv : ⟪w⟫ ⊨[M] σ.voteCertificate b v r) :
    Nonempty (MinimalCertificate (M := M) (σ := σ) w a v r) := by
  let A := fun e : World P S.EventType => (e ≪ w ∨ e = w) ∧
    ∃ b, Correlated M σ.correlationSymb w a b ∧
      (⟪e⟫ ⊨[M] σ.voteCertificate b v r)
  obtain ⟨e, ⟨hew, b, hb, hv⟩, hmin⟩ :=
    exists_causally_minimal A ⟨w, Or.inr rfl, b, hb, hv⟩
  refine ⟨⟨e, b, hew, hb, hv, ?_⟩⟩
  intro u hue b hb hv
  exact hmin u hue ⟨Or.inl (before_of_before_le hw hue hew), b, hb, hv⟩

private theorem quorum_pair_le (env : HBB4.Env σ M) {w x y : World P S.EventType}
    (hw : w.time ⪯ M.history.val) (hx : x ≪ w ∨ x = w) (hy : y ≪ w ∨ y = w)
    {a b : S.Value} {φ ψ : Formula S} (hab : Correlated M σ.correlationSymb w a b)
    (hφ : ⟪x⟫ ⊨[M] □ᶠ↓[[a]] φ) (hψ : ⟪y⟫ ⊨[M] □ᶠ↓[[b]] ψ) :
    ∃ e f, e ≪ x ∧ f ≪ y ∧ e.place = f.place ∧
      (⟪e⟫ ⊨[M] φ) ∧ (⟪f⟫ ⊨[M] ψ) ∧ (e ≪ f ∨ f ≪ e ∨ e = f) := by
  obtain ⟨Q, hQ, hφ⟩ := quorum_exists_iff.mp hφ
  obtain ⟨T, hT, hψ⟩ := quorum_exists_iff.mp hψ
  obtain ⟨p, hp, hseq⟩ :=
    (sat_diamond_pair_iff (M := M) (w := w) (l := a) (l' := b)
      (φ := Formula.seq)).mp (env.1.correlationSeq hw hab) Q hQ T hT
  obtain ⟨e, he, hep, hφ⟩ := hφ p hp.1
  obtain ⟨f, hf, hfp, hψ⟩ := hψ p hp.2
  exact ⟨e, f, he, hf, hep.trans hfp.symm, hφ, hψ,
    hseq e f (before_of_before_le (w := w) hw he hx)
      (before_of_before_le (w := w) hw hf hy) hep hfp⟩

/-- Conflicting full rank-`r` certificates force two more strict row changes
than their rank. This strengthens the corresponding bound for individual votes
by one. The observer may be a possible final world rather than an actual event. -/
theorem conflict_certificates_strict_depth (h : VoteRules M σ Root) (env : HBB4.Env σ M)
    {w : World P S.EventType} (hw : w.time ⪯ M.history.val)
    {a b c v u : S.Value} {r : Nat}
    (hb : Correlated M σ.correlationSymb w a b)
    (hc : Correlated M σ.correlationSymb w a c) (hvu : v ≠ u)
    (hv : ⟪w⟫ ⊨[M] σ.voteCertificate b v r)
    (hu : ⟪w⟫ ⊨[M] σ.voteCertificate c u r) :
    StrictEndingDepthChain M (Correlated M σ.correlationSymb) a w (r + 2) := by
  obtain ⟨V⟩ := minimal_certificate hw hb hv
  obtain ⟨U⟩ := minimal_certificate hw hc hu
  have hVU := env.1.correlationTrans hw (env.1.correlationSymm hw V.correlated) U.correlated
  obtain ⟨e, f, he, hf, hplace, hve, huf, hord⟩ :=
    quorum_pair_le env hw V.before U.before hVU V.certificate U.certificate
  have step : ∀ {v u}, v ≠ u →
      (V : MinimalCertificate (M := M) (σ := σ) w a v r) →
      (U : MinimalCertificate (M := M) (σ := σ) w a u r) →
      ∀ e f, e ≪ V.event → f ≪ U.event →
      (⟪e⟫ ⊨[M] σ.vote V.target v r) →
      (⟪f⟫ ⊨[M] σ.vote U.target u r) → e ≪ f → e.place = f.place →
      StrictEndingDepthChain M (Correlated M σ.correlationSymb) a w (r + 2) := by
    intro v u hvu V U e f _ hf hve huf hef hplace
    have hfw : f ≪ w := before_of_before_le hw hf U.before
    have hfpos := predecessor_possible hw hfw
    have hsw : ∀ y, Correlated M σ.correlationSymb w U.target y →
        Correlated M σ.correlationSymb f U.target y :=
      fun _ hy => env.2 hw hy hfw
    have hUa : Correlated M σ.correlationSymb f U.target a :=
      hsw a (env.1.correlationSymm hw U.correlated)
    have hincl : ∀ y, Correlated M σ.correlationSymb w a y →
        Correlated M σ.correlationSymb f a y := by
      intro y hy
      exact env.1.correlationTrans hfpos (env.1.correlationSymm hfpos hUa)
        (hsw y (env.1.correlationTrans hw (env.1.correlationSymm hw U.correlated) hy))
    have haV := hincl V.target V.correlated
    have haU := env.1.correlationSymm hfpos hUa
    have hVU := env.1.correlationTrans hfpos (env.1.correlationSymm hfpos haV) haU
    have hPast : ObservedAt M f (σ.vote V.target v r) := ⟨e, hef, hve⟩
    obtain ⟨c, k, hrk, hcU, hcv⟩ := h.voteNE hfpos huf
      ((Sat.past _ _ _).mpr ⟨e, hef, hplace, hve⟩) (env.1.correlationSymm hfpos hVU) hvu
    have hcv := observedAt_iff.mpr hcv
    have hac := env.1.correlationTrans hfpos haU hcU
    have hnot : ¬ Correlated M σ.correlationSymb w a c := by
      intro hc
      obtain ⟨g, hgf, hgv⟩ := hcv
      obtain ⟨z, hzg, hzcert⟩ := cert_of_higher_vote h
        (predecessor_possible hfpos hgf) hrk hgv
      have hzf : z ≪ f := by
        rcases hzg with hzg | rfl
        · exact accessible_trans hfpos hzg hgf
        · exact hgf
      have hUpos : U.event.time ⪯ M.history.val := by
        rcases U.before with hUw | hUw
        · exact predecessor_possible hw hUw
        · simpa [hUw] using hw
      exact U.minimal z (accessible_trans hUpos hzf hf) c hc hzcert
    have chain := LearnerEchoRankSafety.conflict_yields_strict_depth_chain h env hfpos haV hac hvu
      (Nat.le_refl r) (by omega : r ≤ k) hPast hcv
    exact strictEndingDepthChain_append chain hfw hw ⟨hincl, c, hac, hnot⟩
      ⟨V.target, V.correlated⟩
  rcases hord with hef | hfe | heq
  · exact step hvu V U e f he hf hve huf hef hplace
  · exact step (Ne.symm hvu) U V f e hf he huf hve hfe hplace.symm
  · subst f
    exact False.elim (hvu (vote_value_eq hve huf))

/-- Full rank-`r` certificates agree whenever the anchor's realized depth is
at most `r + 1`, including unequal learner budgets and arbitrary topologies. -/
theorem certificates_agree_in_row (h : VoteRules M σ Root) (env : HBB4.Env σ M) {w : World P S.EventType}
    (hw : w.time ⪯ M.history.val) {a b c v u : S.Value} {r : Nat}
    (hb : Correlated M σ.correlationSymb w a b)
    (hc : Correlated M σ.correlationSymb w a c)
    (hd : maxDepth M (Correlated M σ.correlationSymb) a ≤ r + 1)
    (hv : ⟪w⟫ ⊨[M] σ.voteCertificate b v r)
    (hu : ⟪w⟫ ⊨[M] σ.voteCertificate c u r) : v = u := by
  by_cases hEq : v = u
  · exact hEq
  · have hchain := conflict_certificates_strict_depth h env hw hb hc hEq hv hu
    have hbound := strictEndingDepthChain_le hchain
    omega

/-- The two-certificate form with one target used as the depth anchor. -/
theorem certificates_agree_at (h : VoteRules M σ Root) (env : HBB4.Env σ M) {w : World P S.EventType}
    (hw : w.time ⪯ M.history.val) {a b v u : S.Value} {r : Nat}
    (hab : Correlated M σ.correlationSymb w a b)
    (hd : maxDepth M (Correlated M σ.correlationSymb) a ≤ r + 1)
    (hv : ⟪w⟫ ⊨[M] σ.voteCertificate a v r)
    (hu : ⟪w⟫ ⊨[M] σ.voteCertificate b u r) : v = u := by
  have haa := env.1.correlationTrans hw hab (env.1.correlationSymm hw hab)
  exact certificates_agree_in_row h env hw haa hab hd hv hu

/-- info: 'ModalDistribution.LowerBound.LearnerEchoCertificateSafety.certificates_agree_at'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certificates_agree_at

end ModalDistribution.LowerBound.LearnerEchoCertificateSafety
