import ModalDistribution.LowerBound.Recovery.HeterogeneousRecoveryCompletion
import ModalDistribution.LowerBound.Recovery.FrozenRecoveryProtocol

/-!
# Finite hiding completion for frozen-row recovery with a uniform budget

These are the uniform-budget instances of `HeterogeneousRecoveryCompletion`.
-/

namespace ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

abbrev Environment (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (r : Nat) (M : Model (signature V) P) : Prop :=
  HeterogeneousRecovery.Concrete.Environment (fun _ => r+1) T κ r M

/-- The original environment is preserved when no previously sequential
participant becomes nonsequential, independently of event labels. -/
abbrev EnvStable (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (r : Nat) : Prop :=
  HeterogeneousRecovery.Concrete.EnvStable (fun _ => r+1) T κ r

/-- Environment preservation only on histories whose actual actions satisfy the
new protocol's local permissions. -/
abbrev ExecutionStable (code : Code V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (r : Nat) : Prop :=
  HeterogeneousRecovery.Concrete.ExecutionStable (code.uniform r) T κ r

namespace Completion

variable (code : Code V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (r : Nat)
    (M₀ : Model (signature V) P) (Live : Set P)
    (Vis : Set (World P (signature V).EventType))

abbrev Eligible (H : History P (signature V).EventType) (p : P) (a : Action V r) : Prop :=
  HeterogeneousRecovery.Concrete.Completion.Eligible (code.uniform r) T κ r Live H p a

abbrev Good (ps : List P) (H : History P (signature V).EventType) : Prop :=
  HeterogeneousRecovery.Concrete.Completion.Good (code.uniform r) T κ r M₀ Live Vis ps H

theorem grow_good (hstable : ExecutionStable code T κ r) (he : Environment T κ r M₀)
    (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (hown : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ Vis)
    (H : History P (signature V).EventType) (hg : Good code T κ r M₀ Live Vis ps H)
    (p : P) (a : Action V r) (ha : Eligible code T κ r Live H p a) :
    ∃ K, Good code T κ r M₀ Live Vis ps K ∧ H.val ⊆ K.val ∧ Present code K p a :=
  HeterogeneousRecovery.Concrete.Completion.grow_good (code.uniform r) T κ r M₀ Live Vis hstable he ps hps
    hown H hg p a ha

end Completion

/-- Finite completion from any admissible prefix, with arbitrary permitted
hidden old worlds and the full original communication theory. -/
theorem completionOfExecutionStable (code : Code V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (r : Nat)
    (hstable : ExecutionStable code T κ r) (htick : Local.Hiding.TickInvariant κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values)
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
  HeterogeneousRecovery.Concrete.completionOfExecutionStable (code.uniform r) T κ r hstable htick
    participants hparticipants values hvalues M₀ hb he Live Vis hlive hdown hown

abbrev protocolOfExecutionStable (code : Code V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (r : Nat)
    (hstable : ExecutionStable code T κ r) (htick : Local.Hiding.TickInvariant κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    Protocol (signature V) P (symbols r).toBase :=
  HeterogeneousRecovery.Concrete.protocolOfExecutionStable (code.uniform r) T κ r hstable htick
    participants hparticipants values hvalues

theorem hidingOfExecutionStable (code : Code V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (r : Nat)
    (hstable : ExecutionStable code T κ r) (htick : Local.Hiding.TickInvariant κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    (protocolOfExecutionStable code T κ r hstable htick participants hparticipants values hvalues).HidingCompletion :=
  HeterogeneousRecovery.Concrete.hidingOfExecutionStable (code.uniform r) T κ r hstable htick
    participants hparticipants values hvalues

theorem completion (code : Code V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (r : Nat)
    (hstable : EnvStable T κ r) (htick : Local.Hiding.TickInvariant κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values)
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
  HeterogeneousRecovery.Concrete.completion (code.uniform r) T κ r hstable htick participants
    hparticipants values hvalues M₀ hb he Live Vis hlive hdown hown

abbrev protocol (code : Code V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (r : Nat)
    (hstable : EnvStable T κ r) (htick : Local.Hiding.TickInvariant κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    Protocol (signature V) P (symbols r).toBase :=
  HeterogeneousRecovery.Concrete.protocol (code.uniform r) T κ r hstable htick participants
    hparticipants values hvalues

theorem hidingCompletion (code : Code V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (r : Nat)
    (hstable : EnvStable T κ r) (htick : Local.Hiding.TickInvariant κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    (protocol code T κ r hstable htick participants hparticipants values hvalues).HidingCompletion :=
  HeterogeneousRecovery.Concrete.hidingCompletion (code.uniform r) T κ r hstable htick participants
    hparticipants values hvalues

end ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete
