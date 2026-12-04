import ModalDistribution.LowerBound.EarlyDelivery.CausalActions

/-! # Liveness from final-view saturation of the globally causal compiler -/

namespace ModalDistribution.LowerBound.Causal

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open ModalDistribution.LowerBound.HBB4
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

theorem run_live (C : Context V P) (B : Nat) (Live : Set P)
    (H : History P (signature V).EventType) (p : P)
    (h : PreHistory P (signature V).EventType) :
    IsLive (symbols B).toBase (C.run B Live H) p h ↔ p ∈ Live :=
  EnvironmentOperations.model_live _ _ _ _ _ _ _

theorem present_occurs (C : Context V P) (B : Nat) (Live : Set P)
    (H : History P (signature V).EventType) {p : P} {a : Action V B}
    (hp : Present H p a) : OccursAt (C.run B Live H) p (Formula.ofEvent a.atom) := by
  obtain ⟨t,ht,htp,he⟩ := hp
  exact ⟨t,ht,htp,ofEvent_iff.mpr ⟨he,ht⟩⟩

theorem saturated_rounds (C : Context V P) (B : Nat) (Live : Set P)
    (H : History P (signature V).EventType)
    (hs : C.Standard B H.val)
    (hsat : ∀ p a, C.Enabled B Live H p a → Present H p a)
    {l v : V}
    (huoo : ∀ p, UncontestedOrOutranked (C.run B Live H) (auxiliary B)
      (finalWorld (C.run B Live H) p) l v)
    (hQ : ∃ Q ∈ (C.T l).quorums, ∀ q ∈ Q, q ∈ Live)
    (hzero : ∀ p ∈ Live, Present H p (.vote l v ⟨0,by omega⟩ : Action V B)) :
    ∀ n (hn : n ≤ B), ∀ p ∈ Live, Present H p (.vote l v ⟨n,by omega⟩ : Action V B) := by
  intro n
  induction n with
  | zero => intro _ p hp; exact hzero p hp
  | succ n ih =>
    intro hn p hp
    apply hsat
    refine ⟨hp,?_⟩
    simp only [if_pos hs]
    refine ⟨huoo p,Or.inr ⟨n,rfl,?_⟩⟩
    obtain ⟨Q,hQ,hall⟩ := hQ
    refine ⟨Q,hQ,fun q hq => ?_⟩
    obtain ⟨t,ht,htp,he⟩ := ih (by omega) q (hall q hq)
    exact ⟨t,ht,htp,he⟩

theorem proposal_unique (C : Context V P) (B : Nat) (Live : Set P)
    (H : History P (signature V).EventType) {v : V}
    (hUnique : UniqueOccurrence (C.run B Live H) (symbols B).toBase.propose)
    (hv : ∃ t ∈ H.val, t.event = .some ⟨.propose,[v]⟩) :
    ∀ u, (∃ t ∈ H.val, t.event = .some ⟨.propose,[u]⟩) → u = v := by
  obtain ⟨value,_,honly⟩ := hUnique
  obtain ⟨t,ht,het⟩ := hv
  have hv' := honly v ⟨t,ht,ofEvent_iff.mpr ⟨het,ht⟩⟩
  intro u ⟨s,hs,hes⟩
  have hu' := honly u ⟨s,hs,ofEvent_iff.mpr ⟨hes,hs⟩⟩
  exact hu'.trans hv'.symm

theorem livenessOne_of_saturated (C : Context V P) (B : Nat) (Live : Set P)
    (H : History P (signature V).EventType)
    (hb : ∀ w ∈ H.val, C.Allowed B w)
    (hsat : ∀ p a, C.Enabled B Live H p a → Present H p a)
    {l v : V}
    (hQ : ∃ Q ∈ ((C.run B Live H).learner l).quorums,
      ∀ p ∈ Q, IsLive (symbols B).toBase (C.run B Live H) p H.val)
    (hUnique : UniqueOccurrence (C.run B Live H) (symbols B).toBase.propose)
    (hObserved : ∃ e ∈ H.val, IsLive (symbols B).toBase (C.run B Live H) e.place e.time ∧
      ObservedAt (C.run B Live H) e ((symbols B).toBase.propose v))
    (p : P) (hp : p ∈ Live) :
    OccursAt (C.run B Live H) p ((symbols B).toBase.deliver l v) := by
  let M := C.run B Live H
  obtain ⟨e,he,_,hobs⟩ := hObserved
  obtain ⟨s,hs,hes⟩ := hobs
  have hprop : ∃ t ∈ H.val, t.event = .some ⟨.propose,[v]⟩ :=
    ⟨s,H.time_subset he s hs,(ofEvent_iff.mp hes).1⟩
  have hunique := proposal_unique C B Live H hUnique hprop
  by_cases hstd : C.Standard B H.val
  · have hκ : corrOf (auxiliary B).toBase M = C.κ :=
      EnvironmentOperations.model_correlation _ _ _ _ _
    have hback := standard_backward C B (M := M) hb rfl hκ hstd
    have henv := standard_env C B H Live hstd
    have hKnown : Occurs M ((auxiliary B).propose v) :=
      ⟨s,H.time_subset he s hs,hes⟩
    have huoo := Stable.uoo_unique_final (auxiliary_distinct B) hback henv
      (l := l) hUnique hKnown
    have hecho : ∀ q ∈ Live, Present H q (.echo v : Action V B) := by
      intro q hq
      by_cases hex : ∃ u, Present H q (.echo u : Action V B)
      · obtain ⟨u,t,ht,htq,het⟩ := hex
        obtain ⟨s,hs,hes⟩ := echo_provenance C B (hb t ht) het
        have huv := hunique u ⟨s,H.time_subset ht s hs,hes⟩
        subst u
        exact ⟨t,ht,htq,het⟩
      · exact hsat q (.echo v) ⟨hq,hprop,fun u hu => hex ⟨u,hu⟩⟩
    have hQraw : ∃ Q ∈ (C.T l).quorums, ∀ q ∈ Q, q ∈ Live := by
      obtain ⟨Q,hQ,hall⟩ := hQ
      exact ⟨Q,hQ,fun q hq => (run_live C B Live H q H.val).mp (hall q hq)⟩
    have hzero : ∀ q ∈ Live, Present H q (.vote l v ⟨0,by omega⟩ : Action V B) := by
      intro q hq
      apply hsat
      refine ⟨hq,?_⟩
      simp only [if_pos hstd]
      refine ⟨huoo q,Or.inl ⟨rfl,Or.inl ?_⟩⟩
      obtain ⟨Q,hQ,hall⟩ := hQraw
      refine ⟨Q,hQ,fun r hr => ?_⟩
      exact hecho r (hall r hr)
    have hpresent := saturated_rounds C B Live H hstd hsat huoo hQraw hzero B (Nat.le_refl _) p hp
    have ho := present_occurs C B Live H hpresent
    simp [Action.atom,auxiliary] at ho
    exact ho
  · have hcompatible : C.Compatible p H.val l v := by
      intro a u _ t ht het
      obtain ⟨s,hs,hes⟩ := vote_provenance C B (M := M) hb ht (n := B)
        (by simpa [auxiliary] using het)
      exact (hunique u ⟨s,H.time_subset ht s hs,hes⟩).symm
    have hel : C.Enabled B Live H p (.vote l v ⟨B,by omega⟩) := by
      refine ⟨hp,?_⟩
      simp only [if_neg hstd]
      exact ⟨trivial,hprop,hcompatible⟩
    have ho := present_occurs C B Live H (hsat _ _ hel)
    simp [Action.atom,auxiliary] at ho
    exact ho

theorem livenessTwo_of_saturated (C : Context V P) (B : Nat) (Live : Set P)
    (H : History P (signature V).EventType)
    (hb : ∀ w ∈ H.val, C.Allowed B w) (hStrong : C.Strong H)
    (hsat : ∀ p a, C.Enabled B Live H p a → Present H p a)
    {a b v : V}
    (hCorrelation : ∀ p, Correlated (C.run B Live H) (symbols B).correlationSymb
      (finalWorld (C.run B Live H) p) a b)
    (hQ : ∃ Q ∈ ((C.run B Live H).learner b).quorums,
      ∀ p ∈ Q, IsLive (symbols B).toBase (C.run B Live H) p H.val)
    (hDelivered : Occurs (C.run B Live H) ((symbols B).toBase.deliver a v))
    (p : P) (hp : p ∈ Live) :
    OccursAt (C.run B Live H) p ((symbols B).toBase.deliver b v) := by
  let M := C.run B Live H
  obtain ⟨d,hd,hed⟩ := hDelivered
  have hsource : d.event = .some ⟨.deliverSlow,[a,v]⟩ := (ofEvent_iff.mp hed).1
  have hκ : corrOf (auxiliary B).toBase M = C.κ :=
    EnvironmentOperations.model_correlation _ _ _ _ _
  by_cases hstd : C.Standard B H.val
  · have hback := standard_backward C B (M := M) hb rfl hκ hstd
    have henv := standard_env C B H Live hstd
    have hVote : Occurs M ((auxiliary B).vote a v ((auxiliary B).depthBound a)) :=
      ⟨d,hd,ofEvent_iff.mpr ⟨by simpa [auxiliary,symbols] using hsource,hd⟩⟩
    have huoo := Stable.uoo_decision_final (auxiliary_distinct B) hback henv hCorrelation hVote
    have hQraw : ∃ Q ∈ (C.T b).quorums, ∀ q ∈ Q, q ∈ Live := by
      obtain ⟨Q,hQ,hall⟩ := hQ
      exact ⟨Q,hQ,fun q hq => (run_live C B Live H q H.val).mp (hall q hq)⟩
    have hzero : ∀ q ∈ Live, Present H q (.vote b v ⟨0,by omega⟩ : Action V B) := by
      intro q hq
      apply hsat
      refine ⟨hq,?_⟩
      simp only [if_pos hstd]
      refine ⟨huoo q,Or.inl ⟨rfl,Or.inr ⟨a,?_,d,hd,?_⟩⟩⟩
      · have hc := henv.1.correlationSymm (PreHistory.happensBeforeEq_refl _) (hCorrelation q)
        change corrOf (auxiliary B).toBase M q H.val b a at hc
        rwa [hκ] at hc
      · simpa [auxiliary] using hsource
    have hpresent := saturated_rounds C B Live H hstd hsat huoo hQraw hzero B (Nat.le_refl _) p hp
    have ho := present_occurs C B Live H hpresent
    simp [Action.atom,auxiliary] at ho
    exact ho
  · obtain ⟨s,hs,hes⟩ := vote_provenance C B (M := M) hb hd (n := B)
      (by simpa [auxiliary] using hsource)
    have hcompatible : C.Compatible p H.val b v := by
      intro c u hbc t ht het
      have hc := hCorrelation p
      change corrOf (auxiliary B).toBase M p H.val a b at hc
      rw [hκ] at hc
      exact hStrong p a c v u (.trans (.edge hc) hbc) ⟨d,hd,hsource⟩ ⟨t,ht,het⟩
    have hel : C.Enabled B Live H p (.vote b v ⟨B,by omega⟩) := by
      refine ⟨hp,?_⟩
      simp only [if_neg hstd]
      exact ⟨trivial,⟨s,H.time_subset hd s hs,hes⟩,hcompatible⟩
    have ho := present_occurs C B Live H (hsat _ _ hel)
    simp [Action.atom,auxiliary] at ho
    exact ho

/-- info: 'ModalDistribution.LowerBound.Causal.livenessOne_of_saturated' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms livenessOne_of_saturated

/-- info: 'ModalDistribution.LowerBound.Causal.livenessTwo_of_saturated' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms livenessTwo_of_saturated

end ModalDistribution.LowerBound.Causal
