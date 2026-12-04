import ModalDistribution.LowerBound.HBB4Analysis.CertificateSafety

/-!
# Rank-zero agreement across a simultaneous boundary batch

At realized correlation depth zero, a prospective rank-zero vote has the same
value as every other prospective rank-zero vote in its correlation class,
even when the prospective votes have different actors. Their causal past is
the same old history. The old history may have votes of arbitrary ranks.

The statements concern backward-valid support, not a fair-completion axiom.
-/

namespace ModalDistribution.LowerBound.HBB4.ZeroBudgetBatch

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable {M : Model S P} {σ : ThyHBB4C.ProtocolSignature S}

/-- At depth zero, rows at comparable possible worlds are equal. -/
theorem row_eq_of_depth_zero
    {R : World P S.EventType → S.Value → S.Value → Prop} {a : S.Value}
    (hz : maxDepth M R a = 0) {u w : World P S.EventType}
    (hu : u.time ⪯ M.history.val) (hw : w.time ⪯ M.history.val) (huw : u ≪ w) :
    correlationRow R a u = correlationRow R a w := by
  classical
  apply Classical.byContradiction
  intro hne
  have chain : DepthChain M R a 1 := by
    refine ⟨fun i => if i.val = 0 then u else w, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i.val = 0
      · simpa only [hi, if_pos] using hu
      · simpa only [if_neg hi] using hw
    · intro i j hij
      have hi : i.val = 0 := by have := i.isLt; have := j.isLt; omega
      have hj : j.val ≠ 0 := by have := i.isLt; have := j.isLt; omega
      simpa only [hi, if_pos, if_neg hj] using huw
    · intro i j hij
      have hi : i.val = 0 := by have := i.isLt; have := j.isLt; omega
      have hj : j.val ≠ 0 := by have := i.isLt; have := j.isLt; omega
      simpa only [hi, if_pos, if_neg hj] using hne
  have hle := le_maxDepth chain
  omega

/-- A nonempty zero-depth history has the same final row at every observer. -/
theorem final_row_eq_of_depth_zero
    {R : World P S.EventType → S.Value → S.Value → Prop} {a : S.Value}
    (hz : maxDepth M R a = 0) (hne : ∃ g, g ∈ M.history.val) (p q : P) :
    correlationRow R a (finalWorld M p) = correlationRow R a (finalWorld M q) := by
  obtain ⟨g, hg⟩ := hne
  have hp := row_eq_of_depth_zero hz (M.time_le_of_mem hg)
    (PreHistory.happensBeforeEq_refl _) (show g ≪ finalWorld M p from hg)
  have hq := row_eq_of_depth_zero hz (M.time_le_of_mem hg)
    (PreHistory.happensBeforeEq_refl _) (show g ≪ finalWorld M q from hg)
  exact hp.symm.trans hq

private theorem echo_certificates_agree (h : BaseProtocol M σ)
    {w : World P S.EventType} (hw : w.time ⪯ M.history.val)
    {a b v u : S.Value} (hab : Correlated M σ.correlationSymb w a b)
    (hv : ⟪w⟫ ⊨[M] σ.echoCertificate a v)
    (hu : ⟪w⟫ ⊨[M] σ.echoCertificate b u) : v = u := by
  obtain ⟨e, f, hew, hfw, hep, hev, hfu, horder⟩ := quorum_pair h hw hab hv hu
  rcases horder with hef | hfe | rfl
  · exact (h.echoNE (predecessor_possible hw hfw) hfu
      ((Sat.past M f _).mpr ⟨e, hef, hep, hev⟩)).symm
  · exact h.echoNE (predecessor_possible hw hew) hev
      ((Sat.past M e _).mpr ⟨f, hfe, hep.symm, hfu⟩)
  · exact echo_value_eq hev hfu

/-- Every observed vote in a zero-depth row traces to an echo certificate in
that same row. Rank-zero transfers may be followed through arbitrary ranks. -/
theorem echo_certificate_of_vote (h : BaseProtocol M σ)
    (hz : ∀ a, maxDepth M (Correlated M σ.correlationSymb) a = 0)
    {w : World P S.EventType} (hw : w.time ⪯ M.history.val)
    {a b v : S.Value} {n : Nat}
    (hab : Correlated M σ.correlationSymb w a b)
    (hv : ObservedAt M w (σ.vote b v n)) :
    ∃ c, Correlated M σ.correlationSymb w a c ∧
      (⟪w⟫ ⊨[M] σ.echoCertificate c v) := by
  obtain ⟨U⟩ := minimal_vote h hw hab (Nat.zero_le n) hv
  rcases h.vote0? (predecessor_possible hw U.before) U.vote with hc | ⟨s, m, hUs, ho⟩
  · exact ⟨U.target, U.correlated, quorum_lift hw U.before hc⟩
  · obtain ⟨t, ht, htv⟩ := observedAt_iff.mpr ho
    have hrow := row_eq_of_depth_zero (hz U.target)
      (predecessor_possible hw U.before) hw U.before
    have hUs' : Correlated M σ.correlationSymb w U.target s := by
      exact Eq.mp (congrFun hrow s) hUs
    have has := h.correlationTrans hw U.correlated hUs'
    exact False.elim (U.minimal t ht s m has (Nat.zero_le m) htv)

/-- The evidence required by `Vote0?`, evaluated before the proposed event. -/
def ZeroSupport (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S)
    (w : World P S.EventType) (a v : S.Value) : Prop :=
  (⟪w⟫ ⊨[M] σ.echoCertificate a v) ∨
    ∃ b n, Correlated M σ.correlationSymb w a b ∧
      ObservedAt M w (σ.vote b v n)

/-- Prospective rank-zero support also traces to an old echo certificate. -/
theorem echo_certificate_of_zero_support (h : BaseProtocol M σ)
    (hz : ∀ a, maxDepth M (Correlated M σ.correlationSymb) a = 0)
    {w : World P S.EventType} (hw : w.time ⪯ M.history.val)
    {a v : S.Value} (haa : Correlated M σ.correlationSymb w a a)
    (hv : ZeroSupport M σ w a v) :
    ∃ c, Correlated M σ.correlationSymb w a c ∧
      (⟪w⟫ ⊨[M] σ.echoCertificate c v) := by
  rcases hv with hv | ⟨b, n, hab, hv⟩
  · exact ⟨a, haa, hv⟩
  · exact echo_certificate_of_vote h hz hw hab hv

/-- Two prospective rank-zero votes with one common observing world agree in
that world's correlation row. -/
theorem zero_supports_agree (h : BaseProtocol M σ)
    (hz : ∀ a, maxDepth M (Correlated M σ.correlationSymb) a = 0)
    {w : World P S.EventType} (hw : w.time ⪯ M.history.val)
    {a b v u : S.Value} (hab : Correlated M σ.correlationSymb w a b)
    (hv : ZeroSupport M σ w a v) (hu : ZeroSupport M σ w b u) : v = u := by
  have hba := h.correlationSymm hw hab
  obtain ⟨c, hac, hc⟩ := echo_certificate_of_zero_support h hz hw
    (h.correlationTrans hw hab hba) hv
  obtain ⟨d, hbd, hd⟩ := echo_certificate_of_zero_support h hz hw
    (h.correlationTrans hw hba hab) hu
  have hcd := h.correlationTrans hw (h.correlationSymm hw hac)
    (h.correlationTrans hw hab hbd)
  exact echo_certificates_agree h hw hcd hc hd

private theorem echo_certificate_final_transport {p q : P} {a v : S.Value}
    (hv : ⟪finalWorld M p⟫ ⊨[M] σ.echoCertificate a v) :
    ⟪finalWorld M q⟫ ⊨[M] σ.echoCertificate a v := by
  obtain ⟨Q, hQ, hφ⟩ := quorum_exists_iff.mp hv
  exact quorum_exists_iff.mpr ⟨Q, hQ, hφ⟩

/-- Prospective rank-zero votes by different actors, with the same old causal
past, agree whenever the first actor correlates their targets. This includes
simultaneous boundary events that are not yet members of the old history. -/
theorem final_zero_supports_agree (h : BaseProtocol M σ)
    (hz : ∀ a, maxDepth M (Correlated M σ.correlationSymb) a = 0)
    {p q : P} {a b v u : S.Value}
    (hab : Correlated M σ.correlationSymb (finalWorld M p) a b)
    (hv : ZeroSupport M σ (finalWorld M p) a v)
    (hu : ZeroSupport M σ (finalWorld M q) b u) : v = u := by
  have hne : ∃ g, g ∈ M.history.val := by
    rcases hv with hc | ⟨_, _, _, g, hg, _⟩
    · obtain ⟨g, hg, _⟩ := quorum_witness hc
      exact ⟨g, hg⟩
    · exact ⟨g, hg⟩
  have hu' : ZeroSupport M σ (finalWorld M p) b u := by
    rcases hu with hc | ⟨c, n, hbc, hcv⟩
    · exact Or.inl (echo_certificate_final_transport hc)
    · have hrow := final_row_eq_of_depth_zero (hz b) hne q p
      exact Or.inr ⟨c, n, Eq.mp (congrFun hrow c) hbc, hcv⟩
  exact zero_supports_agree h hz (PreHistory.happensBeforeEq_refl _) hab hv hu'

/-- The simultaneous-boundary statement needs only backward rules and the
zero-depth environment. The live predicate is erased solely to instantiate
the existing safety lemmas; no fair completion is assumed. -/
theorem final_zero_supports_agree_of_backward (hdist : DistinctSymbols σ)
    (hb : BackwardRules M σ) (hE : EnvOK σ.toBase M)
    (hC : Coherent σ.toBase M)
    (hz : ∀ a, maxDepth M (Correlated M σ.correlationSymb) a = 0)
    {p q : P} {a b v u : S.Value}
    (hab : Correlated M σ.correlationSymb (finalWorld M p) a b)
    (hv : ZeroSupport M σ (finalWorld M p) a v)
    (hu : ZeroSupport M σ (finalWorld M q) b u) : v = u := by
  have he : Env σ M := ⟨{
    depthBound_dominates := fun a => by rw [hz a]; exact Nat.zero_le _
    correlationSeq := hE
    correlationSymm := hC.symm
    correlationTrans := hC.trans
    correlationPast := hC.past }, hC.mono⟩
  have hsafe := Stable.safety_model hdist hb he
  have hzs : ∀ a, maxDepth (stripLive σ M)
      (Correlated (stripLive σ M) σ.correlationSymb) a = 0 := by
    intro a
    rw [stripLive_maxDepth]
    exact hz a
  have transport : ∀ {p a v}, ZeroSupport M σ (finalWorld M p) a v →
      ZeroSupport (stripLive σ M) σ (finalWorld (stripLive σ M) p) a v := by
    intro p a v hs
    rcases hs with hc | ⟨c, n, hac, hcv⟩
    · exact Or.inl hc
    · exact Or.inr ⟨c, n, (stripLive_correlated M _ _ a c).mpr hac, hcv⟩
  exact final_zero_supports_agree hsafe.toBaseProtocol hzs
    ((stripLive_correlated M _ _ a b).mpr hab) (transport hv) (transport hu)

/-- info: 'ModalDistribution.LowerBound.HBB4.ZeroBudgetBatch.final_zero_supports_agree' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms final_zero_supports_agree

/-- info: 'ModalDistribution.LowerBound.HBB4.ZeroBudgetBatch.final_zero_supports_agree_of_backward' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms final_zero_supports_agree_of_backward

end ModalDistribution.LowerBound.HBB4.ZeroBudgetBatch
