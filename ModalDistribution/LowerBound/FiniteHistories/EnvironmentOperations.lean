import ModalDistribution.LowerBound.FiniteHistories.ExposureEnvironment

/-! # Fixed-interpretation models and causal environment extensions -/
namespace ModalDistribution.LowerBound.EnvironmentOperations
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.HBB4
open scoped Formula PreHistory
variable {S : Signature} {P : Type} [Nonempty P]

/-- The interpretation is fixed before any history is constructed. -/
def model (σ : ThyHBB4.ProtocolSignature S) (T : Topology S P) (κ : Correlation S P)
    (Live : Set P) (H : History P S.EventType) : Model S P where
  history := H
  learner := T
  predInterp := fun p h atom =>
    (atom = ⟨σ.liveSymb, []⟩ ∧ p ∈ Live) ∨
      ∃ a b, atom = ⟨σ.correlationSymb, [a,b]⟩ ∧ κ p h a b

theorem model_correlation (σ : ThyHBB4.ProtocolSignature S) (T : Topology S P)
    (κ : Correlation S P) (Live : Set P) (H : History P S.EventType) :
    corrOf σ (model σ T κ Live H) = κ := by
  funext p h a b
  apply propext
  constructor
  · rintro (⟨he, _⟩ | ⟨c,d,he,hc⟩)
    · exact False.elim (by have := congrArg Signature.AtomicPred.args he; simp at this)
    · have ha := congrArg Signature.AtomicPred.args he
      simp only [List.cons.injEq, and_true] at ha
      obtain ⟨rfl,rfl⟩ := ha
      exact hc
  · exact fun hc => Or.inr ⟨a,b,rfl,hc⟩

theorem model_live (σ : ThyHBB4.ProtocolSignature S) (T : Topology S P)
    (κ : Correlation S P) (Live : Set P) (H : History P S.EventType)
    (p : P) (h : PreHistory P S.EventType) :
    IsLive σ (model σ T κ Live H) p h ↔ p ∈ Live := by
  constructor
  · rintro (⟨_,hp⟩ | ⟨a,b,he,_⟩)
    · exact hp
    · exact False.elim (by have := congrArg Signature.AtomicPred.args he; simp at this)
  · exact fun hp => Or.inl ⟨rfl,hp⟩

/-- `EnvOK` reads only topology, correlation, and stored possible times. -/
theorem envOK_transfer {σ : ThyHBB4.ProtocolSignature S} {M N : Model S P}
    (hT : N.learner = M.learner) (hκ : corrOf σ N = corrOf σ M)
    (hH : N.history.val = M.history.val) (he : EnvOK σ M) : EnvOK σ N := by
  intro w hw a b hc
  have corr : Correlated N σ.correlationSymb w a b ↔ Correlated M σ.correlationSymb w a b := by
    change corrOf σ N w.place w.time a b ↔ corrOf σ M w.place w.time a b
    rw [hκ]
  apply (sat_diamond_pair_iff N w a b Formula.seq).mpr
  intro Q hQ R hR
  rw [hT] at hQ hR
  exact (sat_diamond_pair_iff M w a b Formula.seq).mp
    (he (hH ▸ hw) (corr.mp hc)) Q hQ R hR

variable {σ : ThyHBB4C.ProtocolSignature S}

/-- Environment assumptions do not read the live designation. -/
theorem env_transfer {M N : Model S P} (hT : N.learner = M.learner)
    (hκ : corrOf σ.toBase N = corrOf σ.toBase M) (hH : N.history.val = M.history.val)
    (he : Env σ M) : Env σ N := by
  have corr : Correlated N σ.correlationSymb = Correlated M σ.correlationSymb := by
    funext w a b
    change corrOf σ.toBase N w.place w.time a b = corrOf σ.toBase M w.place w.time a b
    rw [hκ]
  have depth (a : S.Value) : maxDepth N (Correlated N σ.correlationSymb) a ≤
      maxDepth M (Correlated M σ.correlationSymb) a := by
    obtain ⟨ws,hp,hc,hr⟩ := maxDepth_attained N (Correlated N σ.correlationSymb) a
    apply le_maxDepth
    exact ⟨ws, fun i => hH ▸ hp i, hc, corr ▸ hr⟩
  refine ⟨⟨fun a => Nat.le_trans (depth a) (he.1.depthBound_dominates a),
    ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro w hw a b hc
    have hm : w.time ⪯ M.history.val := hH ▸ hw
    rw [corr] at hc
    apply (sat_diamond_pair_iff N w a b Formula.seq).mpr
    intro Q hQ R hR
    rw [hT] at hQ hR
    exact (sat_diamond_pair_iff M w a b Formula.seq).mp
      (he.1.correlationSeq hm hc) Q hQ R hR
  · intro w hw a b hc
    rw [corr] at hc ⊢
    exact he.1.correlationSymm (hH ▸ hw) hc
  · intro w hw a b c hab hbc
    rw [corr] at hab hbc ⊢
    exact he.1.correlationTrans (hH ▸ hw) hab hbc
  · intro w hw a b hc u hu hplace
    rw [corr] at hc ⊢
    exact he.1.correlationPast (hH ▸ hw) hc hu hplace
  · intro w hw a b hc u hu
    rw [corr] at hc ⊢
    exact he.2 (hH ▸ hw) hc hu

/-- Standard environment assumptions restrict to every possible time. -/
theorem env_prefix {M : Model S P} (he : Env σ M) (H : History P S.EventType)
    (hp : H.val ⪯ M.history.val) :
    Env σ {M with history := H} := by
  have hsub : H.val ⊆ M.history.val := by
    rcases hp with hp | hp
    · exact History.subset_of_happensBefore hp
    · exact fun _ ht => hp ▸ ht
  have possible {w : World P S.EventType} (hw : w.time ⪯ H.val) :
      w.time ⪯ M.history.val := by
    rcases hw with ⟨p,e,hm⟩ | hw
    · exact Or.inl ⟨p,e,hsub _ hm⟩
    · exact hw ▸ hp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a
    apply Nat.le_trans (m := maxDepth M (Correlated M σ.correlationSymb) a)
    · obtain ⟨ws,hp',hc,hr⟩ := maxDepth_attained {M with history := H} _ a
      exact le_maxDepth ⟨ws,fun i => possible (hp' i),hc,hr⟩
    · exact he.1.depthBound_dominates a
  · intro w hw a b hc
    exact he.1.correlationSeq (possible hw) hc
  · intro w hw a b hc
    exact he.1.correlationSymm (possible hw) hc
  · intro w hw a b c hab hbc
    exact he.1.correlationTrans (possible hw) hab hbc
  · intro w hw a b hc u hu hplace
    exact he.1.correlationPast (possible hw) hc hu hplace
  · intro w hw a b hc u hu
    exact he.2 (possible hw) hc hu

/-- Globally causal correlation preserves `EnvOK` after a nonempty full-history
layer whenever every participant's sequentiality status is preserved. -/
theorem envOK_flat {M N : Model S P}
    (hT : N.learner = M.learner) (hκ : corrOf σ.toBase N = corrOf σ.toBase M)
    (hx : Exposure.FlatExtension M.history N.history)
    (hne : ∃ t ∈ N.history.val, t.time = M.history.val)
    (hCM : CausalMonotonicity N σ) (he : EnvOK σ.toBase M) :
    EnvOK σ.toBase N := by
  have corr : Correlated N σ.correlationSymb = Correlated M σ.correlationSymb := by
    funext w a b
    change corrOf σ.toBase N w.place w.time a b = corrOf σ.toBase M w.place w.time a b
    rw [hκ]
  intro w hw a b hc
  change Correlated N σ.correlationSymb w a b at hc
  apply (sat_diamond_pair_iff N w a b Formula.seq).mpr
  intro Q hQ R hR
  rw [hT] at hQ hR
  rcases Exposure.possible_flat hx hw with hw | hw
  · rw [corr] at hc
    exact (sat_diamond_pair_iff M w a b Formula.seq).mp (he hw hc) Q hQ R hR
  · obtain ⟨t,ht,hpast⟩ := hne
    have htw : t ≪ w := by change t ∈ w.time; rwa [hw]
    have hct := hCM (Or.inr hw) hc htw
    rw [corr] at hct
    let e : World P S.EventType := (t.place, †, M.history.val)
    have hec : Correlated M σ.correlationSymb e a b := by
      change corrOf σ.toBase M t.place M.history.val a b
      change corrOf σ.toBase M t.place t.time a b at hct
      rwa [hpast] at hct
    obtain ⟨p,hp,hs⟩ := (sat_diamond_pair_iff M e a b Formula.seq).mp
      (he (PreHistory.happensBeforeEq_refl _) hec) Q hQ R hR
    exact ⟨p,hp,hw ▸ (hx.sequential p).mpr hs⟩

end ModalDistribution.LowerBound.EnvironmentOperations
