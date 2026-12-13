import ModalDistribution.LowerBound.Recovery.SimpleRecoveryFastContracts
import ModalDistribution.LowerBound.Recovery.SimpleRecoveryWitness

/-! # The guarantees of the simplified recovery protocol

Finitely many participants, finitely many learners with individual budgets,
any type of values. One protocol is fixed before the learner and the proposed
value are chosen.
-/

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Simple.Run

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open FrozenRecovery.Concrete (GoodCase)
open HeterogeneousRecovery.Concrete (rankCeiling rank_le_ceiling LocalEnvStable)
open scoped Formula PreHistory

variable {P L X : Type} [Nonempty P]

/-- Every early rank is at most the greatest early rank of a learner. -/
theorem local_bound (B : L → Nat) (learners : List L) (allL : ∀ a : L, a ∈ learners) (a : L) :
    rk B a ≤ rankCeiling B learners :=
  rank_le_ceiling (allL a)

/-- Unfolding the depth in the good-case predicate gives exactly the
advertised expression, including the zero-budget boundary. -/
theorem goodCase_depth (B : L → Nat) (a : L) :
    ((B a - 1)+1)+3 = max 1 (B a)+3 :=
  HeterogeneousRecovery.Concrete.witness_depth (B a)

/-- The protocol itself admits the depth witness, for every learner, value
and quorum with two members. -/
theorem goodCase (T : Topology (Sig L X) P) (κ : Correlation (Sig L X) P)
    (B : L → Nat) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List L) (allL : ∀ a : L, a ∈ learners)
    (stable : ExecutionStable B T κ (rankCeiling B learners))
    (tick : Local.Hiding.TickInvariant κ) (seed : ∃ M, Environment (vB B) T κ 0 M)
    (a : L) (v : X) (Q : Set P) (hQ : Q ∈ (T (.inl a)).quorums)
    (p q : P) (hp : p ∈ Q) (hq : q ∈ Q) (hne : p ≠ q) :
    GoodCase (r := B a-1) (protocolOfExecutionStable B T κ
      (rankCeiling B learners) stable tick participants allP learners allL) T κ Q q (.inl a) (.inr v) := by
  classical
  let ps := participants.filter (fun k => decide (k ∈ Q))
  have hps (k : P) : k ∈ ps ↔ k ∈ Q := by simp [ps,allP]
  exact Witness.goodCase_of_executionStable ps p q a v (rankCeiling B learners) B
    stable tick participants allP learners allL seed (local_bound B learners allL a) hps hQ hp hq hne

/-- All guarantees, for the protocol whose executions are the simplified rules. -/
theorem guarantees_of_executionStable (T : Topology (Sig L X) P) (κ : Correlation (Sig L X) P)
    (B : L → Nat) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List L) (allL : ∀ a : L, a ∈ learners)
    (stable : ExecutionStable B T κ (rankCeiling B learners))
    (tick : Local.Hiding.TickInvariant κ) (seed : ∃ M, Environment (vB B) T κ 0 M) :
    Correct (protocolOfExecutionStable B T κ (rankCeiling B learners) stable tick
        participants allP learners allL) ∧
      FastGuarantees (protocolOfExecutionStable B T κ (rankCeiling B learners) stable tick
        participants allP learners allL) ∧
      (protocolOfExecutionStable B T κ (rankCeiling B learners) stable tick
        participants allP learners allL).HidingCompletion ∧
      (∀ M, (protocolOfExecutionStable B T κ (rankCeiling B learners) stable tick
        participants allP learners allL).fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ (a : L) (v : X) Q, Q ∈ (T (.inl a)).quorums → ∀ p q, p ∈ Q → q ∈ Q → p ≠ q →
        GoodCase (r := B a-1) (protocolOfExecutionStable B T κ (rankCeiling B learners) stable tick
          participants allP learners allL) T κ Q q (.inl a) (.inr v) :=
  ⟨correct B T κ _ (local_bound B learners allL) stable tick participants allP learners allL,
    protocol_fastGuarantees B T κ _ (local_bound B learners allL) stable tick participants allP
      learners allL,
    hidingOfExecutionStable B T κ _ stable tick participants allP learners allL,
    fun _ hf => hf.1,
    goodCase T κ B participants allP learners allL stable tick seed⟩

end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Simple.Run
