import ModalDistribution.LowerBound.Recovery.HeterogeneousPooledRecovery
import ModalDistribution.LowerBound.SeedSearch.SeedProtectedOptimum

/-! # A terminating search range for changing exposure rows

The original pooled recovery protocol bounds each protected target by its
own budget. Taking the maximum of those finitely many ranks gives one
finite bound for the exact protected optimum. The original environment is
retained, including every unprotected learner's correlation and budget.
-/

namespace ModalDistribution.LowerBound.ChangingExposureOptimumBounds

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable rankCeiling rank_le_ceiling)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open SeedProtectedOptimum (RealizableOn)
open TopologyDepth.Synthesis (Target Within)

variable {P V : Type} [Nonempty P]

/-- This bound only inspects the protected learner list. -/
def searchBound (B : V → Nat) (learners : List V) : Nat := rankCeiling B learners + 4

/-- The pre-existing pooled protocol supplies the original fast contracts
and an honest single-proposal witness within the finite search range. -/
theorem bounded_protocol
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (nonempty : ∃ M, Environment B T κ 0 M) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees Proto (fun a => a ∈ learners) ∧
      Proto.HidingCompletion ∧ Proto.env = Environment B T κ 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ x : Target T, x.learner ∈ learners →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧
          Within (searchBound B learners) x M := by
  obtain ⟨Proto,correct,fast,hide,environment,network,witnesses⟩ :=
    HBB4.HeterogeneousRecovery.Pooled.Run.exists_protocol_of_exposure T κ B
      participants allP learners exposure stable nonempty
  refine ⟨Proto,correct,fast,hide,environment,network,?_⟩
  intro x member
  obtain ⟨p,hp,different⟩ := x.other
  obtain ⟨M,execution,valid,fair,_,_,marks,happy,unique,d,hd,delivery,author,
      uses,honest,after,depth⟩ :=
    witnesses x.learner member x.value x.quorum x.quorum_ok
      p x.deliverer hp x.member different
  have bound := rank_le_ceiling (B := B) member
  refine ⟨M,execution,valid,fair,marks,happy,unique,d,hd,delivery,author,uses,honest,after,?_⟩
  unfold searchBound
  omega

theorem upper
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (nonempty : ∃ M, Environment B T κ 0 M) :
    RealizableOn T (Environment B T κ 0) learners (searchBound B learners) := by
  obtain ⟨Proto,correct,_,hide,environment,network,targets⟩ :=
    bounded_protocol T κ B participants allP learners exposure stable nonempty
  exact ⟨Proto,correct,hide,environment,network,targets⟩

/-- info: 'ModalDistribution.LowerBound.ChangingExposureOptimumBounds.upper'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upper

end ModalDistribution.LowerBound.ChangingExposureOptimumBounds
