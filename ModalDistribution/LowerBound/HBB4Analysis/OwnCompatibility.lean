import ModalDistribution.LowerBound.HBB4Analysis.CertificateSafety

/-!
# Exact own-vote compatibility at the earlier certificate threshold

At realized depth at most `r + 1`, an observed rank-`r` conflict exhausts the
anchor's remaining row changes. A sequential signer of a value supported by a
rank-`r` certificate can therefore retain, in that supporting vote's own past,
every higher-value witness needed to accommodate its earlier conflicting votes.
-/

namespace ModalDistribution.LowerBound.HBB4.OwnCompatibility

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable {M : Model S P} {σ : ThyHBB4C.ProtocolSignature S}

/-- Exactly the past-vote part of `VoteNE`, for a proposed vote at `w`. Other
participants' conflicting votes impose no obligation in this predicate. -/
def AdmissibleAt (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S)
    (w : World P S.EventType) (l v : S.Value) (n : Nat) : Prop :=
  ∀ b u, (⟪w⟫ ⊨[M] ↓ᶠ (σ.vote b u n)) →
    Correlated M σ.correlationSymb w l b → u ≠ v →
    ∃ c m, n < m ∧ Correlated M σ.correlationSymb w l c ∧
      ObservedAt M w (σ.vote c v m)

/-- Erasing liveness does not change the exact own-vote guard. -/
theorem admissible_stripLive_iff (M : Model S P) (w : World P S.EventType)
    (l v : S.Value) (n : Nat) :
    AdmissibleAt (stripLive σ M) σ w l v n ↔ AdmissibleAt M σ w l v n := by
  unfold AdmissibleAt
  simp only [stripLive_correlated]
  rfl

private theorem strict_to_ending
    {R : World P S.EventType → S.Value → S.Value → Prop}
    {a : S.Value} {w : World P S.EventType} {n : Nat}
    (h : StrictEndingDepthChain M R a w n) : EndingDepthChain M R a w n := by
  obtain ⟨ws, hp, hc, hr, _, hend⟩ := h
  refine ⟨ws, hp, hc, ?_, hend⟩
  intro i j hij heq
  obtain ⟨b, hbi, hbj⟩ := (hr i j hij).2
  exact hbj (Eq.mp (congrFun heq b) hbi)

/-- A rank-`r` conflict at `w` exhausts a budget of `r + 1`: the entire anchor
row remains equal at every later possible observer `t`. This also covers the
possibility of an empty final row; no reflexivity hypothesis is needed. -/
theorem row_eq_after_conflict (h : ProtocolVM M σ) (hCM : CausalMonotonicity M σ)
    {w t : World P S.EventType} (hw : w.time ⪯ M.history.val)
    (ht : t.time ⪯ M.history.val) (hwt : w ≪ t)
    {a b c v u : S.Value} {r n k : Nat}
    (hab : Correlated M σ.correlationSymb w a b)
    (hac : Correlated M σ.correlationSymb w a c) (hne : v ≠ u)
    (hrn : r ≤ n) (hrk : r ≤ k)
    (hv : ObservedAt M w (σ.vote b v n))
    (hu : ObservedAt M w (σ.vote c u k))
    (hdepth : maxDepth M (Correlated M σ.correlationSymb) a ≤ r + 1) :
    correlationRow (Correlated M σ.correlationSymb) a w =
      correlationRow (Correlated M σ.correlationSymb) a t := by
  have chain := ThyHBB4C.VM.conflict_yields_strict_depth_chain h hw hab hac hne hrn hrk hv hu
  funext x
  apply propext
  constructor
  · intro hx
    apply Classical.byContradiction
    intro hnot
    have hrows : ∀ z, (z ≪ w ∨ z = w) →
        correlationRow (Correlated M σ.correlationSymb) a z ≠
          correlationRow (Correlated M σ.correlationSymb) a t := by
      intro z hz heq
      have hzx : Correlated M σ.correlationSymb z a x := by
        rcases hz with hz | rfl
        · exact hCM hw hx hz
        · exact hx
      exact hnot (Eq.mp (congrFun heq x) hzx)
    have hlong := endingDepthChain_append (strict_to_ending chain) hwt ht hrows
    have hlarge := endingDepthChain_le hlong
    omega
  · intro hx
    exact hCM ht hx hwt

/-- A globally sequential signer of a certificate-supported rank-`r` value
cannot later switch that rank to a different finally correlated value. If an
opposite vote exists, the supporting vote already observed a higher vote for
the supported value, whose target remains finally correlated. -/
theorem own_conflict_has_prior_higher_support
    (h : ProtocolVM M σ) (hCM : CausalMonotonicity M σ)
    {p : P} {a b v u : S.Value} {r : Nat}
    (hseq : isSequential (Event := S.EventType) p M.history.val)
    (hab : Correlated M σ.correlationSymb (finalWorld M p) a b)
    (hdepth : maxDepth M (Correlated M σ.correlationSymb) a ≤ r + 1)
    (hcert : ⟪finalWorld M p⟫ ⊨[M] σ.voteCertificate a v r)
    {s e : World P S.EventType}
    (hs : s ∈ M.history.val) (hsp : s.place = p) (hsv : ⟪s⟫ ⊨[M] σ.vote a v r)
    (he : e ∈ M.history.val) (hep : e.place = p) (heu : ⟪e⟫ ⊨[M] σ.vote b u r)
    (hne : u ≠ v) :
    ∃ c m, r < m ∧
      Correlated M σ.correlationSymb (finalWorld M p) a c ∧
      ObservedAt M s (σ.vote c v m) := by
  let F := finalWorld M p
  have hF : F.time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  have haa := h.correlationTrans hF hab (h.correlationSymm hF hab)
  rcases hseq s e hs he hsp hep with hse | hes | hEq
  · have hE : e.time ⪯ M.history.val := M.time_le_of_mem he
    have habe : Correlated M σ.correlationSymb e a b := hCM hF hab he
    have haae : Correlated M σ.correlationSymb e a a := hCM hF haa he
    obtain ⟨c, m, hrm, hbc, hhigher⟩ := h.voteNE hE heu
      ((Sat.past M e _).mpr ⟨s, hse, hsp.trans hep.symm, hsv⟩)
      (h.correlationSymm hE habe) (Ne.symm hne)
    have hobs : ObservedAt M e (σ.vote c u m) := observedAt_iff.mpr hhigher
    have hac := h.correlationTrans hE habe hbc
    have hrow := row_eq_after_conflict h hCM hE hF he haae hac (Ne.symm hne)
      (Nat.le_refl r) (by omega) ⟨s, hse, hsv⟩ hobs hdepth
    have hacF : Correlated M σ.correlationSymb F a c :=
      Eq.mp (congrFun hrow c) hac
    obtain ⟨g, hge, hgu⟩ := hobs
    obtain ⟨z, hzg, hzcert⟩ := cert_of_higher_vote h.toBaseProtocol
      (predecessor_possible hE hge) hrm hgu
    have hzF : z ≪ F := by
      have hgF : g ≪ F := accessible_trans hF hge he
      rcases hzg with hzg | rfl
      · exact accessible_trans hF hzg hgF
      · exact hgF
    have huCert : ⟪F⟫ ⊨[M] σ.voteCertificate c u r := quorum_lift hF hzF hzcert
    have hvu := CertificateSafety.certificates_agree_at h hF hacF hdepth hcert huCert
    exact False.elim (hne hvu.symm)
  · have hS : s.time ⪯ M.history.val := M.time_le_of_mem hs
    have habs : Correlated M σ.correlationSymb s a b := hCM hF hab hs
    obtain ⟨c, m, hrm, hac, hhigher⟩ := h.voteNE hS hsv
      ((Sat.past M s _).mpr ⟨e, hes, hep.trans hsp.symm, heu⟩) habs hne
    have hobs : ObservedAt M s (σ.vote c v m) := observedAt_iff.mpr hhigher
    have hrow := row_eq_after_conflict h hCM hS hF hs habs hac hne
      (Nat.le_refl r) (by omega) ⟨e, hes, heu⟩ hobs hdepth
    exact ⟨c, m, hrm, Eq.mp (congrFun hrow c) hac, hobs⟩
  · subst e
    exact False.elim (hne (vote_value_eq heu hsv))

/-- Exact own compatibility at the final world follows from an own supporting
vote and its global certificate; no uniqueness claim about other signers'
individual rank-`r` votes is required. -/
theorem admissible_final_of_own_support
    (h : ProtocolVM M σ) (hCM : CausalMonotonicity M σ)
    {p : P} {a l v : S.Value} {r : Nat}
    (hseq : isSequential (Event := S.EventType) p M.history.val)
    (hal : Correlated M σ.correlationSymb (finalWorld M p) a l)
    (hdepth : maxDepth M (Correlated M σ.correlationSymb) a ≤ r + 1)
    (hcert : ⟪finalWorld M p⟫ ⊨[M] σ.voteCertificate a v r)
    {s : World P S.EventType} (hs : s ∈ M.history.val)
    (hsp : s.place = p) (hsv : ⟪s⟫ ⊨[M] σ.vote a v r) :
    AdmissibleAt M σ (finalWorld M p) l v r := by
  intro b u hpast hlb hne
  obtain ⟨e, he, hep, heu⟩ := (Sat.past M _ _).mp hpast
  have hF : (finalWorld M p).time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  have hab := h.correlationTrans hF hal hlb
  obtain ⟨c, m, hrm, hac, hobs⟩ := own_conflict_has_prior_higher_support h hCM hseq hab hdepth
    hcert hs hsp hsv he hep heu hne
  have hlc := h.correlationTrans hF (h.correlationSymm hF hal) hac
  obtain ⟨g, hgs, hgv⟩ := hobs
  exact ⟨c, m, hrm, hlc, g, accessible_trans hF hgs hs, hgv⟩

/-- A local observer of its own supporting vote has all required higher
witnesses locally. The target-side hypothesis says every relevant own vote at
that observer concerns a learner that remains in the final source row. On the
fuse topology, a live fuse votes only for `L` and its own side learner, which
supplies precisely this hypothesis. -/
theorem admissible_local_of_own_support
    (h : ProtocolVM M σ) (hCM : CausalMonotonicity M σ)
    {p : P} {a l v : S.Value} {r : Nat}
    (hseq : isSequential (Event := S.EventType) p M.history.val)
    (hal : Correlated M σ.correlationSymb (finalWorld M p) a l)
    (hdepth : maxDepth M (Correlated M σ.correlationSymb) a ≤ r + 1)
    (hcert : ⟪finalWorld M p⟫ ⊨[M] σ.voteCertificate a v r)
    {s w : World P S.EventType} (hs : s ∈ M.history.val)
    (hsp : s.place = p) (hsv : ⟪s⟫ ⊨[M] σ.vote a v r)
    (hw : w ∈ M.history.val) (hwp : w.place = p) (hsw : s ≪ w)
    (htargets : ∀ {e : World P S.EventType}, e ≪ w → e.place = p → ∀ b u,
      (⟪e⟫ ⊨[M] σ.vote b u r) → Correlated M σ.correlationSymb w l b →
      Correlated M σ.correlationSymb (finalWorld M p) a b) :
    AdmissibleAt M σ w l v r := by
  intro b u hpast hlb hne
  obtain ⟨e, he, hep, heu⟩ := (Sat.past M _ _).mp hpast
  have hep' : e.place = p := hep.trans hwp
  have heH : e ∈ M.history.val := past_mem (M.time_le_of_mem hw) he
  have hab := htargets he hep' b u heu hlb
  obtain ⟨c, m, hrm, hac, hobs⟩ := own_conflict_has_prior_higher_support h hCM hseq hab hdepth
    hcert hs hsp hsv heH hep' heu hne
  have hF : (finalWorld M p).time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  have hlc := h.correlationTrans hF (h.correlationSymm hF hal) hac
  have hlcw := hCM hF hlc hw
  obtain ⟨g, hgs, hgv⟩ := hobs
  exact ⟨c, m, hrm, hlcw, g, accessible_trans (M.time_le_of_mem hw) hgs hsw, hgv⟩

/-- A locally observed higher vote licenses every smaller rank directly. -/
theorem admissible_below_observed_vote {w : World P S.EventType}
    {l a v : S.Value} {n r : Nat} (hnr : n < r)
    (hla : Correlated M σ.correlationSymb w l a)
    (hv : ObservedAt M w (σ.vote a v r)) : AdmissibleAt M σ w l v n := by
  intro _ _ _ _ _
  exact ⟨a, r, hnr, hla, hv⟩

/-- Once a rank-`r` certificate is locally known, no currently correlated
opposite vote above rank `r` can exist at that observer. Such a vote would
already supply a conflicting rank-`r` certificate. This licenses the recovery
vote at rank `r + 1` without an additional observation assumption. -/
theorem admissible_above_certificate (h : ProtocolVM M σ)
    {w : World P S.EventType} (hw : w.time ⪯ M.history.val)
    {l a v : S.Value} {r n : Nat} (hrn : r < n)
    (hla : Correlated M σ.correlationSymb w l a)
    (hdepth : maxDepth M (Correlated M σ.correlationSymb) l ≤ r + 1)
    (hcert : ⟪w⟫ ⊨[M] σ.voteCertificate a v r) : AdmissibleAt M σ w l v n := by
  intro b u hpast hlb hne
  obtain ⟨e, he, _, heu⟩ := (Sat.past M _ _).mp hpast
  obtain ⟨z, hze, hzcert⟩ := cert_of_higher_vote h.toBaseProtocol
    (predecessor_possible hw he) hrn heu
  have hzw : z ≪ w := by
    rcases hze with hze | rfl
    · exact accessible_trans hw hze he
    · exact he
  have huCert : ⟪w⟫ ⊨[M] σ.voteCertificate b u r := quorum_lift hw hzw hzcert
  have hvu := CertificateSafety.certificates_agree_in_row h hw hla hlb hdepth hcert huCert
  exact False.elim (hne hvu.symm)

/-- If every relevant own rank-`r` vote already certifies its side learner,
then a locally observed source vote and its global certificate rule out every
local own blocker. A blocker whose learner later disconnects is excluded by
row exhaustion; one that stays connected is excluded by certificate agreement.
This is the hub's local rank-`r` permission lemma under hub follows. -/
theorem admissible_local_of_certifying_own_votes
    (h : ProtocolVM M σ) (hCM : CausalMonotonicity M σ)
    {p : P} {l a v : S.Value} {r : Nat}
    {w : World P S.EventType} (hw : w ∈ M.history.val) (hwp : w.place = p)
    (hla : Correlated M σ.correlationSymb (finalWorld M p) l a)
    (hdepth : maxDepth M (Correlated M σ.correlationSymb) l ≤ r + 1)
    (hcert : ⟪finalWorld M p⟫ ⊨[M] σ.voteCertificate a v r)
    (hseen : ObservedAt M w (σ.vote a v r))
    (howncert : ∀ {e : World P S.EventType}, e ≪ w → e.place = p → ∀ b u,
      (⟪e⟫ ⊨[M] σ.vote b u r) →
      (⟪w⟫ ⊨[M] σ.voteCertificate b u r)) : AdmissibleAt M σ w l v r := by
  intro b u hpast hlb hne
  obtain ⟨e, he, hep, heu⟩ := (Sat.past M _ _).mp hpast
  have hF : (finalWorld M p).time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  have hwpos := M.time_le_of_mem hw
  have hlaw : Correlated M σ.correlationSymb w l a := hCM hF hla hw
  have hrow := row_eq_after_conflict h hCM hwpos hF hw hlaw hlb (Ne.symm hne)
    (Nat.le_refl r) (Nat.le_refl r) hseen ⟨e, he, heu⟩ hdepth
  have hlbF : Correlated M σ.correlationSymb (finalWorld M p) l b :=
    Eq.mp (congrFun hrow b) hlb
  have huCert := quorum_lift hF hw (howncert he (hep.trans hwp) b u heu)
  have hvu := CertificateSafety.certificates_agree_in_row h hF hla hlbF hdepth hcert huCert
  exact False.elim (hne hvu.symm)

end ModalDistribution.LowerBound.HBB4.OwnCompatibility
