import ModalDistribution.LowerBound.Recovery.SimpleRecoveryCompletion
import ModalDistribution.LowerBound.Recovery.SimpleRecoveryLiveness
import ModalDistribution.LowerBound.Recovery.HeterogeneousRecoveryEnvironment

/-! # Correctness of the simplified recovery protocol

Agreement, Liveness 1 and Liveness 2, for learners of type `L` and values of
type `X`, and the scheduling stability that the completion proof needs.
-/

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Simple.Run

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols EventSymbol)
open FrozenRecovery.Concrete (Matches)
open scoped Formula PreHistory

variable {P L X : Type} [Nonempty P]

/-- Correctness with learners and values as separate types: `Protocol.Correct`,
with the two liveness properties asked for every learner `l : L` and every
value `v : X`. Agreement is asked of all deliveries. -/
def Correct {τ : ThyHBB4.ProtocolSignature (Sig L X)} (Proto : Protocol (Sig L X) P τ) : Prop :=
  Proto.Agreement ∧
  (∀ M ∈ Proto.executions, Proto.env M → Proto.fair M → ∀ (l : L) (v : X),
    (∃ Q ∈ (M.learner (.inl l)).quorums, ∀ p ∈ Q, ⟪finalWorld M p⟫ ⊨[M] τ.live) →
    UniqueOccurrence M τ.propose →
    (∃ e ∈ M.history.val, (⟪e⟫ ⊨[M] τ.live) ∧ ObservedAt M e (τ.propose (.inr v))) →
    ∀ p : P, (⟪finalWorld M p⟫ ⊨[M] τ.live) → OccursAt M p (τ.deliver (.inl l) (.inr v))) ∧
  (∀ M ∈ Proto.executions, Proto.env M → Proto.fair M → ∀ (a b : L) (v : X),
    (∀ p, Correlated M τ.correlationSymb (finalWorld M p) (.inl a) (.inl b)) →
    (∃ Q ∈ (M.learner (.inl b)).quorums, ∀ p ∈ Q, ⟪finalWorld M p⟫ ⊨[M] τ.live) →
    Occurs M (τ.deliver (.inl a) (.inr v)) →
    ∀ p : P, (⟪finalWorld M p⟫ ⊨[M] τ.live) → OccursAt M p (τ.deliver (.inl b) (.inr v)))

/-- The simplified recovery protocol is correct. -/
theorem correct (B : L → Nat) (T : Topology (Sig L X) P) (κ : Correlation (Sig L X) P)
    (r : Nat) (bound : ∀ a, rk B a ≤ r) (stable : ExecutionStable B T κ r)
    (tick : Local.Hiding.TickInvariant κ)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (ls : List L) (cover : ∀ a : L, a ∈ ls) :
    Correct (protocolOfExecutionStable B T κ r stable tick participants allP ls cover) := by
  refine ⟨?_,?_,?_⟩
  · intro M hb he a b v u hc hv hu
    exact Simple.agreement hb he.1 hc hv hu
  · intro M hb he hf l v hQ hU hO p hp
    exact Simple.Progress.livenessOne bound hb he.1 (Fair.saturated hf) hQ hU hO hp
  · intro M hb he hf a b v hc hQ hv p hp
    exact Simple.Progress.livenessTwo bound hb he.1 (Fair.saturated hf) hc hQ hv hp

/-- The environment survives the protocol's own extensions, given that it is
unchanged by relabelling deliveries and survives the extensions of `ThyHBB4C`. -/
theorem executionStable_of_deliveryInvariant (B : L → Nat) {T : Topology (Sig L X) P}
    {κ : Correlation (Sig L X) P} {r : Nat}
    (inv : FrozenRecovery.Concrete.DeliveryInvariant.Invariant κ)
    (stable : HeterogeneousRecovery.Concrete.LocalEnvStable T κ (vB B)) : ExecutionStable B T κ r := by
  intro M hm Live H he keep
  apply FrozenRecovery.Concrete.EnvironmentTransfer.pullBudget FrozenRecovery.Concrete.DeliveryInvariant.recode
    FrozenRecovery.Concrete.DeliveryInvariant.recode_injective inv (vB B) Live H
  exact stable M hm.1 hm.2.1 hm.2.2 Live _ (FrozenRecovery.Concrete.DeliveryInvariant.backwardBudget
    inv (vB B) (auxiliary_backward he) (fun u hu a v hv q hq => by
      obtain ⟨l,x,rfl,rfl⟩ := fast_inv (he u hu) hv
      exact own_iff.mp ((permitted_of_matches (he u hu) (a := .fast l x) hv) q hq)))
    (fun p hp => HistoryRelabel.sequential_forward _ (keep p hp))

end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Simple.Run
