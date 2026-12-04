import ModalDistribution.LowerBound.Recovery.HeterogeneousPooledCompletion
import ModalDistribution.LowerBound.Recovery.PooledRecoveryProtocol
import ModalDistribution.LowerBound.Recovery.FrozenRecoveryCompletion

/-!
# Finite hiding completion for pooled frozen-row recovery with a uniform budget

These are the uniform-budget instances of `HeterogeneousPooledCompletion`.
-/

namespace ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled.Run

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open FrozenRecovery.Concrete (Environment)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

/-- Original histories and environment, with only the correlation consulted by the
local permissions restricted to the protected learner pool. -/
abbrev Executions (code : Code V) (r : Nat) (M : Model (signature V) P) : Prop :=
  HeterogeneousRecovery.Pooled.Run.Executions (code.uniform r) r M

abbrev Fair (code : Code V) (r : Nat) (M : Model (signature V) P) : Prop :=
  HeterogeneousRecovery.Pooled.Run.Fair (code.uniform r) r M

/-- Environment preservation only on histories whose actual actions satisfy the
new protocol's local permissions. -/
abbrev ExecutionStable (code : Code V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (r : Nat) : Prop :=
  HeterogeneousRecovery.Pooled.Run.ExecutionStable (code.uniform r) T κ r

namespace Completion

variable (code : Code V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (r : Nat)
    (M₀ : Model (signature V) P) (Live : Set P)
    (Vis : Set (World P (signature V).EventType))

abbrev Eligible (H : History P (signature V).EventType) (p : P) (a : Action V r) : Prop :=
  HeterogeneousRecovery.Pooled.Run.Completion.Eligible (code.uniform r) T κ r Live H p a

abbrev Good (ps : List P) (H : History P (signature V).EventType) : Prop :=
  HeterogeneousRecovery.Pooled.Run.Completion.Good (code.uniform r) T κ r M₀ Live Vis ps H

theorem grow_good (hstable : ExecutionStable code T κ r) (he : Environment T κ r M₀)
    (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (hown : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ Vis)
    (H : History P (signature V).EventType) (hg : Good code T κ r M₀ Live Vis ps H)
    (p : P) (a : Action V r) (ha : Eligible code T κ r Live H p a) :
    ∃ K, Good code T κ r M₀ Live Vis ps K ∧ H.val ⊆ K.val ∧ Present code K p a :=
  HeterogeneousRecovery.Pooled.Run.Completion.grow_good (code.uniform r) T κ r M₀ Live Vis hstable he ps
    hps hown H hg p a ha

end Completion

/-- Finite completion from any admissible prefix, with arbitrary permitted
hidden old worlds and the full original communication theory. -/
theorem completionOfExecutionStable (code : Code V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (r : Nat)
    (hstable : ExecutionStable code T κ r) (htick : Local.Hiding.TickInvariant κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (learners : List V) (hlearners : ∀ a ∈ code.targets, a ∈ learners)
    (M₀ : Model (signature V) P) (hb : Executions code r M₀)
    (he : Environment T κ r M₀) (Live : Set P)
    (Vis : Set (World P (signature V).EventType))
    (hlive : ∀ p ∈ Live, isSequential (Event := (signature V).EventType) p M₀.history.val)
    (hdown : ∀ t ∈ M₀.history.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hown : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ Vis) :
    ∃ M, Executions code r M ∧ Fair code r M ∧ Environment T κ r M ∧
      M.learner = M₀.learner ∧ corrOf (symbols r).toBase M = corrOf (symbols r).toBase M₀ ∧
      (∀ p h, IsLive (symbols r).toBase M p h ↔ p ∈ Live) ∧
      M₀.history.val ⊆ M.history.val ∧
      ∀ w ∈ M.history.val, w ∉ M₀.history.val → w.place ∈ Live ∧
        (∀ v : V, w.event ≠ .some ⟨.propose, [v]⟩) ∧
        ∀ u, u ≪ w → u ∈ M₀.history.val → u ∈ Vis :=
  HeterogeneousRecovery.Pooled.Run.completionOfExecutionStable (code.uniform r) T κ r hstable htick
    participants hparticipants learners hlearners M₀ hb he Live Vis hlive hdown hown

abbrev protocolOfExecutionStable (code : Code V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (r : Nat)
    (hstable : ExecutionStable code T κ r) (htick : Local.Hiding.TickInvariant κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (learners : List V) (hlearners : ∀ a ∈ code.targets, a ∈ learners) :
    Protocol (signature V) P (symbols r).toBase :=
  HeterogeneousRecovery.Pooled.Run.protocolOfExecutionStable (code.uniform r) T κ r hstable htick
    participants hparticipants learners hlearners

theorem hidingOfExecutionStable (code : Code V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (r : Nat)
    (hstable : ExecutionStable code T κ r) (htick : Local.Hiding.TickInvariant κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (learners : List V) (hlearners : ∀ a ∈ code.targets, a ∈ learners) :
    (protocolOfExecutionStable code T κ r hstable htick participants hparticipants learners
      hlearners).HidingCompletion :=
  HeterogeneousRecovery.Pooled.Run.hidingOfExecutionStable (code.uniform r) T κ r hstable htick
    participants hparticipants learners hlearners

end ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled.Run
