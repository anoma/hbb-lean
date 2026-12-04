import ModalDistribution.LowerBound.Uncomputability.HistoryOptimalityObstruction
import ModalDistribution.LowerBound.Recovery.HeterogeneousPooledRecovery

/-! # The nonhalting branch preserves the original fast-path contracts -/

namespace ModalDistribution.LowerBound.HistoryOptimalityObstruction.Finite

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4
open HBB4
open scoped Formula PreHistory

/-- One protocol serves every learner, both values, every quorum and every
designated deliverer, with the original fast-path obligations retained. -/
theorem fast_upper_of_none (R : Nat → Prop) (none : ∀ n, ¬ R n) :
    ∃ Proto : Protocol Sig P σ,
      Local.CorrectOn Proto Set.univ ∧
      HeterogeneousRecovery.Pooled.FastGuarantees Proto Set.univ ∧
      Proto.HidingCompletion ∧ Proto.env = FrozenRecovery.Concrete.Environment T (κ R) 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive σ.liveSymb) ∧
      ∀ a v Q, Q ∈ (T a).quorums → ∀ p q, p ∈ Q → q ∈ Q → p ≠ q →
        FrozenRecovery.Concrete.GoodCase (r := 0) Proto T (κ R) Q q a v := by
  have allFin (k : Nat) (p : Fin k) : p ∈ List.finRange k := List.mem_ofFn.mpr ⟨p,rfl⟩
  have poolEq : FrozenRecovery.Pooled.pool (List.finRange 2) = (Set.univ : Set (Fin 2)) := by
    funext a
    exact propext ⟨fun _ => trivial,fun _ => allFin 2 a⟩
  obtain ⟨proto,correct,fast,hide,env,net,good⟩ :=
    HeterogeneousRecovery.Pooled.Run.exists_protocol_of_deliveryInvariant T (κ R) (fun _ => 1)
      (List.finRange 5) (allFin 5) (List.finRange 2)
      (invariant_of_none R none) (stable R) (tickInvariant R) (seed R)
  rw [show FrozenRecovery.Pooled.pool (V := (BudgetDepth.Rounds.signature (Fin 2)).Value)
    (List.finRange 2) = Set.univ from poolEq] at correct
  rw [poolEq] at fast
  exact ⟨proto,correct,⟨fast.backward,fast.agreement,fast.cascade,fast.forward,fast.happy⟩,
    hide,env,net,fun a v Q hQ p q hp hq hne =>
    good a (allFin 2 a) v Q hQ p q hp hq hne⟩

/-- info: 'ModalDistribution.LowerBound.HistoryOptimalityObstruction.Finite.fast_upper_of_none' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fast_upper_of_none

end ModalDistribution.LowerBound.HistoryOptimalityObstruction.Finite
