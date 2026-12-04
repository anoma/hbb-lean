import ModalDistribution.LowerBound.Recovery.HeterogeneousPooledFastContracts
import ModalDistribution.LowerBound.Recovery.HeterogeneousPooledWitness

/-! # Arbitrary proposed values, a finite learner pool and individual budgets

One protocol is selected before the learner and proposed value. The environment
uses the original correlation and budget function. Enabled actions consult
only correlations between protected learners.
-/

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled.Run

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open FrozenRecovery.Pooled (pool poolCode)
open FrozenRecovery.Concrete (GoodCase)
open HeterogeneousRecovery.Concrete (rankCeiling rank_le_ceiling LocalEnvStable)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

noncomputable def budgetPoolCode (B : V → Nat) (learners : List V) : Code V :=
  {poolCode learners with budget := B}

theorem local_bound (B : V → Nat) (learners : List V) (a : V)
    (ha : a ∈ (budgetPoolCode B learners).targets) :
    (budgetPoolCode B learners).rank a ≤ rankCeiling B learners :=
  rank_le_ceiling ha

/-- Unfolding the depth in the original good-case predicate gives exactly
the advertised expression, including the zero-budget boundary. -/
theorem goodCase_depth (B : V → Nat) (a : V) :
    ((B a - 1)+1)+3 = max 1 (B a)+3 :=
  HeterogeneousRecovery.Concrete.witness_depth (B a)

/-- The selected protocol itself admits the exact witness. Its finite ceiling
is taken over the protected learners only, even for an unbounded budget
assignment on the entire type. -/
theorem goodCase (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V)
    (stable : ExecutionStable (budgetPoolCode B learners) T κ (rankCeiling B learners))
    (tick : Local.Hiding.TickInvariant κ) (seed : ∃ M, Environment B T κ 0 M)
    (a : V) (ha : a ∈ learners) (v : V) (Q : Set P) (hQ : Q ∈ (T a).quorums)
    (p q : P) (hp : p ∈ Q) (hq : q ∈ Q) (hne : p ≠ q) :
    GoodCase (r := B a-1) (protocolOfExecutionStable (budgetPoolCode B learners) T κ
      (rankCeiling B learners) stable tick participants allP learners (fun _ h => h)) T κ Q q a v := by
  classical
  let ps := participants.filter (fun k => decide (k ∈ Q))
  have hps (k : P) : k ∈ ps ↔ k ∈ Q := by simp [ps,allP]
  exact Witness.goodCase_of_executionStable ps p q a v (rankCeiling B learners) (budgetPoolCode B learners)
    stable tick participants allP learners (fun _ h => h) seed ha (local_bound B learners a ha) hps hQ hp hq hne

theorem exists_protocol_of_executionStable (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V)
    (stable : ExecutionStable (budgetPoolCode B learners) T κ (rankCeiling B learners))
    (tick : Local.Hiding.TickInvariant κ) (seed : ∃ M, Environment B T κ 0 M) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      Local.CorrectOn Proto (pool learners) ∧ FastGuarantees Proto (pool learners) ∧
      Proto.HidingCompletion ∧ Proto.env = Environment B T κ 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ a ∈ learners, ∀ (v : V) Q, Q ∈ (T a).quorums → ∀ p q, p ∈ Q → q ∈ Q → p ≠ q →
        GoodCase (r := B a-1) Proto T κ Q q a v := by
  let code := budgetPoolCode B learners
  let r := rankCeiling B learners
  have cover : ∀ a ∈ code.targets, a ∈ learners := fun _ h => h
  let proto := protocolOfExecutionStable code T κ r stable tick participants allP learners cover
  have fast := protocol_fastGuarantees code T κ r (local_bound B learners) stable tick participants allP learners cover
  exact ⟨proto,correctOn code T κ r (local_bound B learners) stable tick participants allP learners cover,
    ⟨fast.backward,fast.agreement,fast.cascade,fast.forward,fast.happy⟩,
    hidingOfExecutionStable code T κ r stable tick participants allP learners cover,rfl,fun _ hf => hf.1,
    goodCase T κ B participants allP learners stable tick seed⟩

/-- The only scheduling stability premise in this theorem concerns the original
unprojected HBB4C backward rules with the original variable depth function. -/
theorem exists_protocol_of_deliveryInvariant (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V)
    (inv : FrozenRecovery.Concrete.DeliveryInvariant.Invariant κ) (stable : LocalEnvStable T κ B)
    (tick : Local.Hiding.TickInvariant κ) (seed : ∃ M, Environment B T κ 0 M) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      Local.CorrectOn Proto (pool learners) ∧ FastGuarantees Proto (pool learners) ∧
      Proto.HidingCompletion ∧ Proto.env = Environment B T κ 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ a ∈ learners, ∀ (v : V) Q, Q ∈ (T a).quorums → ∀ p q, p ∈ Q → q ∈ Q → p ≠ q →
        GoodCase (r := B a-1) Proto T κ Q q a v :=
  exists_protocol_of_executionStable T κ B participants allP learners
    (executionStable_of_deliveryInvariant _ inv stable) tick seed

theorem exists_protocol_of_exposure (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V)
    (exposure : FrozenRecovery.Concrete.EnvironmentTransfer.ExposureBased κ)
    (stable : LocalEnvStable T κ B) (seed : ∃ M, Environment B T κ 0 M) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      Local.CorrectOn Proto (pool learners) ∧ FastGuarantees Proto (pool learners) ∧
      Proto.HidingCompletion ∧ Proto.env = Environment B T κ 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ a ∈ learners, ∀ (v : V) Q, Q ∈ (T a).quorums → ∀ p q, p ∈ Q → q ∈ Q → p ≠ q →
        GoodCase (r := B a-1) Proto T κ Q q a v :=
  exists_protocol_of_deliveryInvariant T κ B participants allP learners
    (FrozenRecovery.Concrete.DeliveryInvariant.invariant_of_exposure exposure) stable
    (FrozenRecovery.Concrete.EnvironmentTransfer.tick_of_exposure exposure) seed

/-- info: 'ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled.Run.exists_protocol_of_deliveryInvariant'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_protocol_of_deliveryInvariant

end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled.Run
