import ModalDistribution.LowerBound.HBB4Analysis.StableFairness
import ModalDistribution.LowerBound.HBB4Analysis.BudgetDepth

/-!
# Agreement one rank earlier for full certificates

Two conflicting rank-`r` certificates force `r + 2` strict correlation-row
changes. The proof minimizes certificates within the observer's correlation
row, then applies the existing vote-conflict theorem to their sequential
intersection signer. No additional participants or event symbols are needed.
-/

namespace ModalDistribution.LowerBound.HBB4.CertificateSafety

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable {M : Model S P} {σ : ThyHBB4C.ProtocolSignature S}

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

private theorem quorum_pair_le (h : BaseProtocol M σ) {w x y : World P S.EventType}
    (hw : w.time ⪯ M.history.val) (hx : x ≪ w ∨ x = w) (hy : y ≪ w ∨ y = w)
    {a b : S.Value} {φ ψ : Formula S} (hab : Correlated M σ.correlationSymb w a b)
    (hφ : ⟪x⟫ ⊨[M] □ᶠ↓[[a]] φ) (hψ : ⟪y⟫ ⊨[M] □ᶠ↓[[b]] ψ) :
    ∃ e f, e ≪ x ∧ f ≪ y ∧ e.place = f.place ∧
      (⟪e⟫ ⊨[M] φ) ∧ (⟪f⟫ ⊨[M] ψ) ∧ (e ≪ f ∨ f ≪ e ∨ e = f) := by
  obtain ⟨Q, hQ, hφ⟩ := quorum_exists_iff.mp hφ
  obtain ⟨T, hT, hψ⟩ := quorum_exists_iff.mp hψ
  obtain ⟨p, hp, hseq⟩ :=
    (sat_diamond_pair_iff (M := M) (w := w) (l := a) (l' := b)
      (φ := Formula.seq)).mp (h.correlationSeq hw hab) Q hQ T hT
  obtain ⟨e, he, hep, hφ⟩ := hφ p hp.1
  obtain ⟨f, hf, hfp, hψ⟩ := hψ p hp.2
  exact ⟨e, f, he, hf, hep.trans hfp.symm, hφ, hψ,
    hseq e f (before_of_before_le (w := w) hw he hx)
      (before_of_before_le (w := w) hw hf hy) hep hfp⟩

/-- Conflicting full rank-`r` certificates force two more strict row changes
than their rank. This strengthens the corresponding bound for individual votes
by one. The observer may be a possible final world rather than an actual event. -/
theorem conflict_certificates_strict_depth (h : ProtocolVM M σ)
    {w : World P S.EventType} (hw : w.time ⪯ M.history.val)
    {a b c v u : S.Value} {r : Nat}
    (hb : Correlated M σ.correlationSymb w a b)
    (hc : Correlated M σ.correlationSymb w a c) (hvu : v ≠ u)
    (hv : ⟪w⟫ ⊨[M] σ.voteCertificate b v r)
    (hu : ⟪w⟫ ⊨[M] σ.voteCertificate c u r) :
    StrictEndingDepthChain M (Correlated M σ.correlationSymb) a w (r + 2) := by
  obtain ⟨V⟩ := minimal_certificate hw hb hv
  obtain ⟨U⟩ := minimal_certificate hw hc hu
  have hVU := h.correlationTrans hw (h.correlationSymm hw V.correlated) U.correlated
  obtain ⟨e, f, he, hf, hplace, hve, huf, hord⟩ :=
    quorum_pair_le h.toBaseProtocol hw V.before U.before hVU V.certificate U.certificate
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
    have hVUw := h.correlationTrans hw (h.correlationSymm hw V.correlated) U.correlated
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
      obtain ⟨z, hzg, hzcert⟩ := cert_of_higher_vote h.toBaseProtocol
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
    have chain := ThyHBB4C.VM.conflict_yields_strict_depth_chain h hfpos haV hac hvu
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
theorem certificates_agree_in_row (h : ProtocolVM M σ) {w : World P S.EventType}
    (hw : w.time ⪯ M.history.val) {a b c v u : S.Value} {r : Nat}
    (hb : Correlated M σ.correlationSymb w a b)
    (hc : Correlated M σ.correlationSymb w a c)
    (hd : maxDepth M (Correlated M σ.correlationSymb) a ≤ r + 1)
    (hv : ⟪w⟫ ⊨[M] σ.voteCertificate b v r)
    (hu : ⟪w⟫ ⊨[M] σ.voteCertificate c u r) : v = u := by
  by_cases hEq : v = u
  · exact hEq
  · have hchain := conflict_certificates_strict_depth h hw hb hc hEq hv hu
    have hbound := strictEndingDepthChain_le hchain
    omega

/-- The two-certificate form with one target used as the depth anchor. -/
theorem certificates_agree_at (h : ProtocolVM M σ) {w : World P S.EventType}
    (hw : w.time ⪯ M.history.val) {a b v u : S.Value} {r : Nat}
    (hab : Correlated M σ.correlationSymb w a b)
    (hd : maxDepth M (Correlated M σ.correlationSymb) a ≤ r + 1)
    (hv : ⟪w⟫ ⊨[M] σ.voteCertificate a v r)
    (hu : ⟪w⟫ ⊨[M] σ.voteCertificate b u r) : v = u := by
  have haa := h.correlationTrans hw hab (h.correlationSymm hw hab)
  exact certificates_agree_in_row h hw haa hab hd hv hu

/-! ## Backward-only models with an arbitrary old delivery threshold

The vote-safety argument needs no slow or fast delivery rule. In the canonical
vocabulary we can read both delivery symbols as unused vote symbols, and set
the auxiliary depth budget to the actual realized depth. The resulting safety
model has exactly the original echo/vote formulas and correlation relation.
-/

section Canonical

open ModalDistribution.LowerBound.BudgetDepth.Rounds

variable {V : Type}

private def voteSize : MaybeEvent (signature V).EventType → Nat
  | .some ⟨.vote n, _⟩ => n + 1
  | _ => 0

/-- A vote rank absent from the finite history. Larger ranks are absent too. -/
def unusedRank (M : Model (signature V) P) : Nat :=
  M.history.val.toList.foldr (fun w n => max (voteSize w.event) n) 0

omit [Nonempty P] in
private theorem voteSize_le_fold (xs : List (World P (signature V).EventType))
    {w : World P (signature V).EventType} (hw : w ∈ xs) :
    voteSize w.event ≤ xs.foldr (fun w n => max (voteSize w.event) n) 0 := by
  induction xs with
  | nil => cases hw
  | cons x xs ih =>
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hw) (Nat.le_max_right _ _)

theorem unusedRank_absent (M : Model (signature V) P) {n : Nat}
    (hn : unusedRank M ≤ n) {w : World P (signature V).EventType}
    (hw : w ∈ M.history.val) (args : List V) :
    w.event ≠ .some ⟨.vote n, args⟩ := by
  intro he
  have hsize := voteSize_le_fold M.history.val.toList (mem_toList.mpr hw)
  rw [he] at hsize
  change n + 1 ≤ unusedRank M at hsize
  omega

/-- Delivery symbols in this auxiliary vocabulary denote no actual event.
Its vote, echo, proposal, live, and correlation symbols are unchanged. -/
noncomputable def safetySymbols (oldBudget : Nat) (M : Model (signature V) P) :
    ThyHBB4C.ProtocolSignature (signature V) :=
  { symbols oldBudget with
    deliverSlowSymb := .vote (unusedRank M)
    deliverFastSymb := .vote (unusedRank M + 1)
    depthBound := fun l => maxDepth M (Correlated M (symbols oldBudget).correlationSymb) l }

/-- Supply the existing vote-safety theorems with an auxiliary VM. The old
delivery threshold can be arbitrary; it need not dominate realized depth.
Only its unchanged echo and vote backward rules are used. -/
theorem auxiliaryVM (oldBudget : Nat) {M : Model (signature V) P}
    (hb : BackwardRules M (symbols oldBudget))
    (hE : EnvOK (symbols oldBudget).toBase M)
    (hC : Coherent (symbols oldBudget).toBase M) :
    ProtocolVM (stripLive (safetySymbols oldBudget M) M) (safetySymbols oldBudget M) := by
  have hdist : DistinctSymbols (safetySymbols oldBudget M) := by
    constructor <;> intros <;> simp [safetySymbols, symbols]
  have hback : BackwardRules M (safetySymbols oldBudget M) := by
    refine ⟨hb.echo?, hb.vote0?, hb.voteN?, ?_, ?_, hb.echoNE, hb.voteNE⟩
    · intro w _ l v hdel
      obtain ⟨he, hw⟩ := ofEvent_iff.mp hdel
      exact (unusedRank_absent M (Nat.le_refl _) hw [l, v] he).elim
    · intro w _ l v hdel
      obtain ⟨he, hw⟩ := ofEvent_iff.mp hdel
      exact (unusedRank_absent M (Nat.le_succ _) hw [l, v] he).elim
  have henv : Env (safetySymbols oldBudget M) M :=
    ⟨⟨fun _ => Nat.le_refl _, hE, hC.symm, hC.trans, hC.past⟩, hC.mono⟩
  exact Stable.safety_model hdist hback henv

/-- The auxiliary safety model also retains full causal monotonicity. -/
theorem auxiliary_causalMonotone (oldBudget : Nat) {M : Model (signature V) P}
    (hC : Coherent (symbols oldBudget).toBase M) :
    CausalMonotonicity (stripLive (safetySymbols oldBudget M) M) (safetySymbols oldBudget M) := by
  intro w hw a b hab u hu
  exact (stripLive_correlated M _ u a b).mpr
    (hC.mono hw ((stripLive_correlated M _ w a b).mp hab) hu)

/-- Certificate Agreement from backward rules, environment coherence, and the
anchor's actual depth bound alone. This does not assume that the old delivery
threshold is a valid depth budget, any forward rule, or any fair completion. -/
theorem certificates_agree_of_backward (oldBudget : Nat) {M : Model (signature V) P}
    (hb : BackwardRules M (symbols oldBudget))
    (hE : EnvOK (symbols oldBudget).toBase M)
    (hC : Coherent (symbols oldBudget).toBase M)
    {w : World P (signature V).EventType} (hw : w.time ⪯ M.history.val)
    {a b c v u : V} {r : Nat}
    (hab : Correlated M (symbols oldBudget).correlationSymb w a b)
    (hac : Correlated M (symbols oldBudget).correlationSymb w a c)
    (hd : maxDepth M (Correlated M (symbols oldBudget).correlationSymb) a ≤ r + 1)
    (hv : ⟪w⟫ ⊨[M] (symbols oldBudget).voteCertificate b v r)
    (hu : ⟪w⟫ ⊨[M] (symbols oldBudget).voteCertificate c u r) : v = u := by
  let τ := safetySymbols oldBudget M
  have hsafe := auxiliaryVM oldBudget hb hE hC
  apply certificates_agree_in_row hsafe hw
    ((stripLive_correlated M _ w a b).mpr hab)
    ((stripLive_correlated M _ w a c).mpr hac)
  · rw [stripLive_maxDepth]
    exact hd
  · exact (cert_iff (M := stripLive τ M) hw b _).mpr ((cert_iff hw b _).mp hv)
  · exact (cert_iff (M := stripLive τ M) hw c _).mpr ((cert_iff hw c _).mp hu)

end Canonical

end ModalDistribution.LowerBound.HBB4.CertificateSafety
