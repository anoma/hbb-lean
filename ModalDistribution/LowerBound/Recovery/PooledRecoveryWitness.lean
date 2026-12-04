import ModalDistribution.LowerBound.Recovery.HeterogeneousPooledWitness
import ModalDistribution.LowerBound.Recovery.PooledRecoveryCompletion

/-! # Exact slow-delivery witnesses with an arbitrary value type and a uniform budget -/

namespace ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled.Witness

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open Concrete.Witness (history)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] (ps : List P) (p q : P) (a v : V) (r : Nat)
variable {Q : Set P} {T : Topology (signature V) P} {κ : Correlation (signature V) P}
variable (code : Code V)

omit [Nonempty P] in
theorem allowed (ha : a ∈ code.targets) (hps : ∀ b, b ∈ ps ↔ b ∈ Q) (hQ : Q ∈ (T a).quorums)
    {w : World P (signature V).EventType} (hw : w ∈ (history ps p q a v r).val) :
    Allowed code T κ r w :=
  HeterogeneousRecovery.Pooled.Witness.allowed ps p q a v r (code.uniform r) ha (Nat.le_refl r) hps hQ hw

theorem fair_exact (Proto : Protocol (signature V) P (symbols r).toBase)
    (includeExec : ∀ M : Model (signature V) P, Run.Executions code r M → M ∈ Proto.executions)
    (honestEnv : ∀ M : Model (signature V) P, M.learner = T → corrOf (symbols r).toBase M = κ →
      Run.Executions code r M → (∀ b, isSequential b M.history.val) → Proto.env M)
    (ha : a ∈ code.targets) (hps : ∀ b, b ∈ ps ↔ b ∈ Q) (hQ : Q ∈ (T a).quorums)
    (hp : p ∈ Q) (hq : q ∈ Q) (hne : p ≠ q) :
    Concrete.GoodCase (r := r) Proto T κ Q q a v := by
  let M := Local.Hiding.model T κ ∅ (history ps p q a v r)
  have hk : corrOf (symbols r).toBase M = κ := Local.Hiding.model_correlation T κ r _ _
  have ex : Run.Executions code r M := by
    intro w hw
    rw [hk]
    exact allowed ps p q a v r code ha hps hQ hw
  exact Concrete.Witness.fair_exact_of_prefix ps p q a v r Proto (includeExec M ex)
    (honestEnv M rfl hk ex (Concrete.Witness.sequential ps p q a v r)) hps hQ hp hq hne

end ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled.Witness
