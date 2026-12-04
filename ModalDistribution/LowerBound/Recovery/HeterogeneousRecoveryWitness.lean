import ModalDistribution.LowerBound.Recovery.HeterogeneousRecoveryCompletion
import ModalDistribution.LowerBound.Recovery.HeterogeneousRecoveryLiveness
import ModalDistribution.LowerBound.Recovery.FrozenRecoveryEnvironment

/-! # Fair witnesses at each learner's own budget, in the same protocol -/

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Concrete

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds (signature symbols)
open FrozenRecovery.Concrete (GoodCase)
open FrozenRecovery.Concrete.Witness (history sequential)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]
variable (ps : List P) (p q : P) (a v : V) (r : Nat) (code : Code V)
variable {Q : Set P} {T : Topology (signature V) P} {κ : Correlation (signature V) P}

/-- The chosen action ceiling controls only the finite rank alphabet. The witness
for a learner uses precisely that learner's direct decision rank. -/
theorem goodCase_of_executionStable
    (stable : ExecutionStable code T κ r) (tick : Local.Hiding.TickInvariant κ)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (seed : ∃ M, Environment code.budget T κ r M)
    (bound : code.rank a ≤ r) (hps : ∀ b, b ∈ ps ↔ b ∈ Q) (hQ : Q ∈ (T a).quorums)
    (hp : p ∈ Q) (hq : q ∈ Q) (hne : p ≠ q) :
    GoodCase (r := code.rank a) (protocolOfExecutionStable code T κ r stable tick participants allP values allV)
      T κ Q q a v := by
  let Proto := protocolOfExecutionStable code T κ r stable tick participants allP values allV
  let n := code.rank a
  let H := history ps p q a v n
  let M₀ := PaddedEcho.run T κ ∅ H
  have hk : corrOf (symbols r).toBase M₀ = κ := PaddedEcho.run_corr ..
  have hex : Executions code r M₀ := by
    intro w hw
    rw [hk]
    exact allowed ps p q a v r code bound hps hQ hw
  obtain ⟨seed,hs⟩ := seed
  have he : Proto.env M₀ := ⟨stable seed hs ∅ H hex (fun b _ => sequential ps p q a v n b),rfl,hk⟩
  exact FrozenRecovery.Concrete.Witness.fair_exact_of_prefix ps p q a v n Proto hex he hps hQ hp hq hne

end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Concrete
