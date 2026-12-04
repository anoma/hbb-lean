import ModalDistribution.LowerBound.Recovery.FrozenRecovery
import ModalDistribution.LowerBound.Recovery.FrozenRecoveryCrossed

/-! # One protocol for all good-case quorums, learners and values

The protocol is chosen before the learner, value, quorum, proposer or deliverer.
The seed is an environment witness, with no execution, fairness, liveness or
delivery hypothesis. The competitor uses exactly the stated environment.
-/

namespace ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

/-- A single protocol has all three correctness properties, hiding completion,
the exact standard environment, and good witnesses for every eligible pair of
distinct members of every quorum. -/
theorem exists_protocol (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (r : Nat) (stable : EnvStable T κ r) (tick : Local.Hiding.TickInvariant κ)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (seed : ∃ M, Environment T κ r M) :
    ∃ Proto : Protocol (signature V) P (symbols r).toBase,
      Proto.Correct ∧ Proto.HidingCompletion ∧ Proto.env = Environment T κ r ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols r).liveSymb) ∧
      ∀ (a v : V) (Q : Set P), Q ∈ (T a).quorums → ∀ p q, p ∈ Q → q ∈ Q → p ≠ q →
        GoodCase (r := r) Proto T κ Q q a v := by
  let code := finiteCode values allV
  refine ⟨protocol code T κ r stable tick participants allP values allV,
    protocol_correct code T κ r stable tick participants allP values allV,
    hidingCompletion code T κ r stable tick participants allP values allV,rfl,
    (fun _ hf => hf.1),?_⟩
  intro a v Q hQ p q hp hq hne
  exact goodCase T κ r stable tick participants allP values allV seed a v Q hQ p q hp hq hne

/-- On exposure-based correlations the original HBB4CLocal stability hypothesis
supplies both premises of the general construction. -/
theorem exists_protocol_of_exposure (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (r : Nat) (hexposure : EnvironmentTransfer.ExposureBased κ)
    (stable : Local.Hiding.EnvStable T κ (r+1))
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (seed : ∃ M, Environment T κ r M) :
    ∃ Proto : Protocol (signature V) P (symbols r).toBase,
      Proto.Correct ∧ Proto.HidingCompletion ∧ Proto.env = Environment T κ r ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols r).liveSymb) ∧
      ∀ (a v : V) (Q : Set P), Q ∈ (T a).quorums → ∀ p q, p ∈ Q → q ∈ Q → p ≠ q →
        GoodCase (r := r) Proto T κ Q q a v :=
  exists_protocol T κ r (EnvironmentTransfer.of_exposure hexposure stable)
    (EnvironmentTransfer.tick_of_exposure hexposure) participants allP values allV seed

namespace Crossed

open CrossedFuseStable (T κ Learner Q)
open CrossedFuseStable.Learner
open CrossedFuseHiding.Participant

theorem correct : fastProtocol.Correct :=
  protocol_correct (finiteCode values allV) T κ 0 stable CrossedFuseStable.tickInvariant
    participants allP values allV

theorem same_environment : fastProtocol.env = CrossedFuseStable.protocol.env := rfl

/-- Both good runs realize one central row change, precisely the central quorum
is live, and the specified value is the only proposed value. -/
def ChangingGoodCase (Proto : Protocol (signature Learner) CrossedFuseStable.P (symbols 0).toBase)
    (v : Learner) (n : Nat) : Prop :=
  ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧
    (∀ p h, IsLive (symbols 0).toBase M p h ↔ p ∈ Q) ∧ PaddedEcho.HappyCase M c v ∧
    ThyHBB4.maxDepth M (Correlated M (symbols 0).correlationSymb) c = 1 ∧
    (∃ s ∈ M.history.val, s.event = .some ⟨.propose,[v]⟩ ∧
      ∀ w ∈ M.history.val, ∀ u, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
    ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols 0).deliverSlow c v) ∧ d.place = y ∧
      UsesOnly Q d ∧ HonestCone d ∧ AfterProposal (symbols 0).toBase d ∧ worldDepth d = n

/-- On the identical seven-learner topology the old local protocol's slow
deliveries require at least five, and each value attains both five (old) and
four (recovery) in a live-quorum run with a genuine row change. -/
theorem paired_gap (v : Learner) :
    fastProtocol.env = CrossedFuseStable.protocol.env ∧
    (∀ M ∈ CrossedFuseStable.protocol.executions,
      ∀ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols 0).deliverSlow c v) → 5 ≤ worldDepth d) ∧
    ChangingGoodCase CrossedFuseStable.protocol v 5 ∧ ChangingGoodCase fastProtocol v 4 := by
  refine ⟨same_environment,?_,?_,?_⟩
  · intro M hM d hd hv
    exact BudgetDepth.slow_delivery_depth (σ := symbols 1) hM (M.time_le_of_mem hd) hv
  · obtain ⟨M,hM,he,hf,hl,hh,hr,hu,_,hd⟩ := CrossedFuseStable.Witness.exact v
    exact ⟨M,hM,he,hf,hl,hh,hr,hu,hd⟩
  · obtain ⟨M,hM,he,hf,hl,hh,hr,hu,_,hd⟩ := exact_one_change v
    exact ⟨M,hM,he,hf,hl,hh,hr,hu,hd⟩

end Crossed

/-- info: 'ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete.exists_protocol'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_protocol

/-- info: 'ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete.exists_protocol_of_exposure'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_protocol_of_exposure

/-- info: 'ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete.Crossed.paired_gap'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Crossed.paired_gap

end ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete
