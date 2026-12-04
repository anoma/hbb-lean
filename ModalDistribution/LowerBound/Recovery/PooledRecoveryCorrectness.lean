import ModalDistribution.LowerBound.Recovery.HeterogeneousPooledCorrectness
import ModalDistribution.LowerBound.Recovery.PooledRecoveryCompletion
import ModalDistribution.LowerBound.Recovery.PooledRecoveryLiveness

/-! # Correctness and original scheduling stability for finitely many learners

These are the uniform-budget instances of `HeterogeneousPooledCorrectness`.
-/

namespace ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled.Run

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

/-- Agreement remains global. Only target learners can deliver, and therefore
any two actual deliveries see the same correlation edge as in the raw model. -/
theorem correctOn (code : Code V) (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (r : Nat) (stable : ExecutionStable code T κ r) (tick : Local.Hiding.TickInvariant κ)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (ls : List V) (cover : ∀ a ∈ code.targets, a ∈ ls) :
    Local.CorrectOn (protocolOfExecutionStable code T κ r stable tick participants allP ls cover) code.targets :=
  HeterogeneousRecovery.Pooled.Run.correctOn (code.uniform r) T κ r (fun _ _ => Nat.le_refl r) stable
    tick participants allP ls cover

theorem executionStable_of_deliveryInvariant (code : Code V) {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {r : Nat}
    (inv : Concrete.DeliveryInvariant.Invariant κ)
    (stable : Local.Hiding.EnvStable T κ (r+1)) : ExecutionStable code T κ r :=
  HeterogeneousRecovery.Pooled.Run.executionStable_of_deliveryInvariant (code.uniform r) inv stable

/-- info: 'ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled.Run.correctOn'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correctOn

/-- info: 'ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled.Run.executionStable_of_deliveryInvariant'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms executionStable_of_deliveryInvariant

end ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled.Run
