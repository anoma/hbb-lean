import ModalDistribution.LowerBound.HeterogeneousRecovery
import ModalDistribution.LowerBound.FrozenRecoveryDeliveryInvariant

/-! # Per-learner environment transfer from the old HBB4C backward rules -/

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Concrete

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open FrozenRecovery.Concrete (GoodCase Action)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

/-- The original HBB4CLocal stability formula with the learner's bound in both
the environmental depth restriction and the old slow-delivery backward rule. -/
def LocalEnvStable (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) : Prop :=
  ∀ M : Model (signature V) P, Env {symbols 0 with depthBound := B} M → M.learner = T →
    corrOf (symbols 0).toBase M = κ →
    ∀ (Live : Set P) (H : History P (signature V).EventType),
      BackwardRules (Local.Hiding.model T κ Live H) {symbols 0 with depthBound := B} →
      (∀ p, isSequential p M.history.val → isSequential p H.val) →
      Env {symbols 0 with depthBound := B} (Local.Hiding.model T κ Live H)

theorem localEnvStable_constant (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : Nat) : LocalEnvStable T κ (fun _ => B) ↔ Local.Hiding.EnvStable T κ B := Iff.rfl

theorem no_fast {code : Code V} {r : Nat} {M : Model (signature V) P}
    (hb : Executions code r M) {w : World P (signature V).EventType}
    (hw : w ∈ M.history.val) (a v : V) : w.event ≠ .some ⟨.deliverFast,[a,v]⟩ := by
  intro he
  rcases hb w hw with hn | ⟨u,hp⟩ | ⟨act,ha,_⟩
  · rw [he] at hn; cases hn
  · rw [he] at hp; cases hp
  · have h := MaybeEvent.some.inj (ha.symm.trans he)
    cases act <;> simp [Action.atom] at h

/-- Relabel only external slow-delivery arguments. Every old non-delivery
backward rule remains true, and the exact variable budget survives pullback. -/
theorem executionStable_of_deliveryInvariant (code : Code V) {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {r : Nat}
    (inv : FrozenRecovery.Concrete.DeliveryInvariant.Invariant κ)
    (stable : LocalEnvStable T κ code.budget) : ExecutionStable code T κ r := by
  intro M hm Live H he keep
  apply FrozenRecovery.Concrete.EnvironmentTransfer.pullBudget
    FrozenRecovery.Concrete.DeliveryInvariant.recode
    FrozenRecovery.Concrete.DeliveryInvariant.recode_injective inv code.budget Live H
  exact stable M hm.1 hm.2.1 hm.2.2 Live _ (FrozenRecovery.Concrete.DeliveryInvariant.backwardBudget
    inv code.budget (auxiliary_backward he) (fun _ hu a v hv => (no_fast he hu a v hv).elim))
    (fun p hp => HistoryRelabel.sequential_forward _ (keep p hp))

theorem exists_protocol_of_deliveryInvariant (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (stable : LocalEnvStable T κ B) (inv : FrozenRecovery.Concrete.DeliveryInvariant.Invariant κ)
    (tick : Local.Hiding.TickInvariant κ) (seed : ∃ M, Environment B T κ 0 M) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      Proto.Correct ∧ Proto.HidingCompletion ∧ Proto.env = Environment B T κ 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ (a v : V) (Q : Set P), Q ∈ (T a).quorums → ∀ p q, p ∈ Q → q ∈ Q → p ≠ q →
        GoodCase (r := B a-1) Proto T κ Q q a v :=
  exists_protocol_of_executionStable T κ B participants allP values allV
    (executionStable_of_deliveryInvariant _ inv stable) tick seed

theorem exists_protocol_of_exposure (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (stable : LocalEnvStable T κ B) (exposure : FrozenRecovery.Concrete.EnvironmentTransfer.ExposureBased κ)
    (seed : ∃ M, Environment B T κ 0 M) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      Proto.Correct ∧ Proto.HidingCompletion ∧ Proto.env = Environment B T κ 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ (a v : V) (Q : Set P), Q ∈ (T a).quorums → ∀ p q, p ∈ Q → q ∈ Q → p ≠ q →
        GoodCase (r := B a-1) Proto T κ Q q a v :=
  exists_protocol_of_deliveryInvariant T κ B participants allP values allV stable
    (FrozenRecovery.Concrete.DeliveryInvariant.invariant_of_exposure exposure)
    (FrozenRecovery.Concrete.EnvironmentTransfer.tick_of_exposure exposure) seed

/-- info: 'ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Concrete.exists_protocol_of_deliveryInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_protocol_of_deliveryInvariant

/-- info: 'ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Concrete.exists_protocol_of_exposure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_protocol_of_exposure

end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Concrete
