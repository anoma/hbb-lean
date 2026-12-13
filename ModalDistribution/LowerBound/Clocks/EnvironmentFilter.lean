import ModalDistribution.LowerBound.HBB4Analysis.HBB4Protocol

/-!
# A history-dependent environment can encode an arbitrary delivery delay

This construction distinguishes per-model coherence from a globally causally
monotone correlation function. If a shallow delivery makes two disjoint quorum
systems correlate, `EnvOK` excludes it regardless of the protocol or its depth
budget. The correlation is not globally causally monotone. Thus this is an
environment-admissibility filter, not a row-depth lower-bound argument.
-/

namespace ModalDistribution.LowerBound.EnvironmentFilter

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples
open ModalDistribution.Examples.ThyHBB4
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]

/-- An actual delivery below the threshold occurs in this prehistory. -/
def Shallow (σ : ProtocolSignature S) (N : Nat) (h : PreHistory P S.EventType) : Prop :=
  ∃ d ∈ h, worldDepth d < N ∧
    ∃ l v : S.Value, d.event = .some ⟨σ.deliverSymb, [l, v]⟩

/-- Correlation is identity until a shallow delivery is observed, when it
becomes universal. The observer's identity is irrelevant. -/
def correlation (σ : ProtocolSignature S) (N : Nat) : Correlation S P :=
  fun _ h a b => a = b ∨ Shallow σ N h

omit [Nonempty P] in
theorem not_shallow_empty (σ : ProtocolSignature S) (N : Nat) :
    ¬ Shallow (P := P) σ N (.mk []) := by
  rintro ⟨d, hd, _⟩
  exact List.not_mem_nil hd

omit [Nonempty P] in
theorem correlation_empty (σ : ProtocolSignature S) (N : Nat) (p : P) (a b : S.Value) :
    correlation σ N p (.mk []) a b ↔ a = b := by
  exact ⟨fun h => h.elim id (fun hs => (not_shallow_empty σ N hs).elim), Or.inl⟩

/-- If two learner quorums are disjoint, `EnvOK` alone excludes every delivery
below the chosen threshold. No execution, fairness, coherence, or depth-bound
hypothesis is used. -/
theorem envOK_delivery_depth (σ : ProtocolSignature S) (N : Nat) {M : Model S P}
    (hκ : corrOf σ M = correlation σ N) (hEnv : EnvOK σ M)
    {a b : S.Value} {Q R : Set P}
    (hQ : Q ∈ (M.learner a).quorums) (hR : R ∈ (M.learner b).quorums)
    (hdisjoint : ∀ p, p ∈ Q → p ∈ R → False)
    {d : World P S.EventType} (hd : d ∈ M.history.val) {l v : S.Value}
    (hdel : ⟪d⟫ ⊨[M] σ.deliver l v) : N ≤ worldDepth d := by
  by_cases hdepth : N ≤ worldDepth d
  · exact hdepth
  · have hshallow : Shallow σ N M.history.val :=
      ⟨d, hd, by omega, l, v, (ofEvent_iff.mp hdel).1⟩
    have hcorr : Correlated M σ.correlationSymb (finalWorld M d.place) a b := by
      change corrOf σ M d.place M.history.val a b
      rw [hκ]
      exact Or.inr hshallow
    obtain ⟨p, hp, _⟩ :=
      (sat_diamond_pair_iff (M := M) (w := finalWorld M d.place) (l := a) (l' := b)
        (φ := Formula.seq)).mp
        (hEnv (PreHistory.happensBeforeEq_refl _) hcorr) Q hQ R hR
    exact (hdisjoint p hp.1 hp.2).elim

/-- The filter applies to every abstract protocol whose environment implies
`EnvOK`, including protocols that accept environments beyond their advertised
depth budget. Correctness is unnecessary for this exclusion. -/
theorem protocol_delivery_depth (σ : ProtocolSignature S) (N : Nat)
    (Proto : Protocol S P σ) (hEnv : ∀ M, Proto.env M → EnvOK σ M)
    {M : Model S P} (he : Proto.env M) (hκ : corrOf σ M = correlation σ N)
    {a b : S.Value} {Q R : Set P}
    (hQ : Q ∈ (M.learner a).quorums) (hR : R ∈ (M.learner b).quorums)
    (hdisjoint : ∀ p, p ∈ Q → p ∈ R → False)
    {d : World P S.EventType} (hd : d ∈ M.history.val) {l v : S.Value}
    (hdel : ⟪d⟫ ⊨[M] σ.deliver l v) : N ≤ worldDepth d :=
  envOK_delivery_depth σ N hκ (hEnv M he) hQ hR hdisjoint hd hdel

private def interpretation (σ : ProtocolSignature S) (N : Nat)
    (T : Topology S P) (H : History P S.EventType) : Model S P where
  history := H
  predInterp := fun p h atom =>
    ∃ a b, atom = ⟨σ.correlationSymb, [a, b]⟩ ∧ correlation σ N p h a b
  learner := T

private theorem interpretation_correlation (σ : ProtocolSignature S) (N : Nat)
    (T : Topology S P) (H : History P S.EventType) :
    corrOf σ (interpretation σ N T H) = correlation σ N := by
  funext p h a b
  apply propext
  constructor
  · rintro ⟨a', b', heq, hc⟩
    have ha := congrArg Signature.AtomicPred.args heq
    simp only [List.cons.injEq, and_true] at ha
    obtain ⟨rfl, rfl⟩ := ha
    exact hc
  · intro hc
    exact ⟨a, b, rfl, hc⟩

/-- For a threshold greater than one and two distinct learners, the filter is
not globally causally monotone. A singleton shallow delivery changes identity
correlation at its empty past into universal correlation at the final history.
This model is deliberately excluded by `EnvOK` when the quorums are disjoint. -/
theorem not_causallyMonotone (σ : ProtocolSignature S) (N : Nat) (hN : 2 ≤ N)
    (T : Topology S P) {a b : S.Value} (hab : a ≠ b) :
    ¬ CausallyMonotone (P := P) σ (correlation σ N) := by
  intro hmono
  let p : P := Classical.ofNonempty
  let E : S.EventType := ⟨σ.deliverSymb, [a, a]⟩
  let H := singleHist p (.some E)
  let M := interpretation σ N T H
  let d : World P S.EventType := (p, .some E, .mk [])
  have hd : d ∈ M.history.val := mem_singleHist.mpr rfl
  have hκ : corrOf σ M = correlation σ N := interpretation_correlation σ N T H
  have hshallow : Shallow σ N M.history.val := by
    refine ⟨d, hd, ?_, a, a, rfl⟩
    change 1 < N
    omega
  have hfinal : Correlated M σ.correlationSymb (finalWorld M p) a b := by
    change corrOf σ M p M.history.val a b
    rw [hκ]
    exact Or.inr hshallow
  have hpast := hmono M hκ (PreHistory.happensBeforeEq_refl _) hfinal hd
  have hpast' : correlation σ N p (.mk []) a b := by
    change corrOf σ M p (.mk []) a b at hpast
    rwa [hκ] at hpast
  exact hab ((correlation_empty σ N p a b).mp hpast')

end ModalDistribution.LowerBound.EnvironmentFilter
