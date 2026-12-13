import ModalDistribution.LowerBound.Recovery.PooledRecoveryWitness
import ModalDistribution.LowerBound.Recovery.PooledRecoveryCorrectness

/-! # Frozen recovery on a finite learner pool with arbitrary proposed values -/

namespace ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled.Run

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open FrozenRecovery.Concrete (Environment)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

theorem honest_environment {code : Code V} {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {r : Nat} (hstable : ExecutionStable code T κ r)
    {seed : Model (signature V) P} (good : Environment T κ r seed)
    (M : Model (signature V) P) (ht : M.learner = T) (hk : corrOf (symbols r).toBase M = κ)
    (he : Executions code r M) (seq : ∀ p, isSequential p M.history.val) :
    Environment T κ r M := by
  refine ⟨?_,ht,hk⟩
  have hrun : Executions code r (PaddedEcho.run T κ ∅ M.history) := by
    intro w hw
    have orig := he w hw
    rw [ht,hk] at orig
    rw [show corrOf (symbols r).toBase (PaddedEcho.run T κ ∅ M.history) = κ from PaddedEcho.run_corr ..]
    exact orig
  have orig := hstable seed good ∅ M.history hrun (fun p _ => seq p)
  exact EnvironmentOperations.env_transfer (M := PaddedEcho.run T κ ∅ M.history) (N := M) ht
    (hk.trans (PaddedEcho.run_corr T κ ∅ M.history).symm) rfl orig

/-- A single protocol attains the claimed depth for arbitrary proposed values
and every protected learner, quorum and pair of distinct quorum participants. -/
theorem goodCase (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (r : Nat) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (stable : ExecutionStable (poolCode learners) T κ r)
    (tick : Local.Hiding.TickInvariant κ) (seed : ∃ M, Environment T κ r M)
    (a v : V) (ha : a ∈ learners) (Q : Set P) (hQ : Q ∈ (T a).quorums)
    (p q : P) (hp : p ∈ Q) (hq : q ∈ Q) (hne : p ≠ q) :
    Concrete.GoodCase (r := r)
      (protocolOfExecutionStable (poolCode learners) T κ r stable tick participants allP learners (fun _ h => h))
      T κ Q q a v := by
  classical
  let ps := participants.filter (fun k => decide (k ∈ Q))
  have hps (k : P) : k ∈ ps ↔ k ∈ Q := by simp [ps,allP]
  obtain ⟨M,hgood⟩ := seed
  exact Witness.fair_exact ps p q a v r (poolCode learners) _ (fun _ h => h)
    (honest_environment stable hgood) ha hps hQ hp hq hne

/-- The pool bounds only learner identifiers. Each input value ranges over the
entire type, including values which are not protected learners. -/
theorem goodCaseProtocol (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (r : Nat) (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V)
    (inv : Concrete.DeliveryInvariant.Invariant κ) (stable : Local.Hiding.EnvStable T κ (r+1))
    (tick : Local.Hiding.TickInvariant κ) (seed : ∃ M, Environment T κ r M) :
    ∃ Proto : Protocol (signature V) P (symbols r).toBase,
      Local.CorrectOn Proto (pool learners) ∧ Proto.HidingCompletion ∧
      (∀ M, Proto.env M ↔ Environment T κ r M) ∧
      (∀ M, Proto.fair M → (M ⊨ᵀ ThyLive (symbols r).liveSymb)) ∧
      ∀ a ∈ learners, ∀ (v : V) Q, Q ∈ (T a).quorums → ∀ p q, p ∈ Q → q ∈ Q → p ≠ q →
        Concrete.GoodCase (r := r) Proto T κ Q q a v := by
  let code := poolCode learners
  have es := executionStable_of_deliveryInvariant code inv stable
  have cover : ∀ a ∈ code.targets, a ∈ learners := fun _ h => h
  let proto := protocolOfExecutionStable code T κ r es tick participants allP learners cover
  exact ⟨proto,correctOn code T κ r es tick participants allP learners cover,
    hidingOfExecutionStable code T κ r es tick participants allP learners cover,
    fun _ => Iff.rfl,fun _ hf => hf.1,
    fun a ha v Q hQ p q hp hq hne =>
      goodCase T κ r participants allP learners es tick seed a v ha Q hQ p q hp hq hne⟩

end ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled.Run
