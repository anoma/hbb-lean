import ModalDistribution.LowerBound.ConstantTotal.DepthThreeClassification
import ModalDistribution.LowerBound.Recovery.HeterogeneousPooledRecovery
import ModalDistribution.LowerBound.ConstantTotal.PairTokenFastCountable

/-! Protected depth-two hub and depth-four upper bounds with arbitrary payloads. -/

namespace ModalDistribution.LowerBound.ConstantTotalArbitraryUpper

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open DepthTwoClassification (T Environment Hub Pair)
open SeedProtectedOptimum (RealizableOn)
open TopologyDepth.Synthesis (Target Within)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

theorem hub_compiler (L : Semifilter P) (hub : Hub L) (anchor : V)
    (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧ Proto.HidingCompletion ∧
      Proto.env = Environment L ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees Proto (fun a => a ∈ learners) ∧
      ∀ x : Target (T L), x.learner ∈ learners →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within 2 x M := by
  obtain ⟨p,common,U,hu,W,hw,only⟩ := hub
  let Proto := HubFast.protocol (T L) κTop p participants allP learners
  have every : ∀ a Q, Q ∈ ((T (V := V) L) a).quorums → p ∈ Q := fun _ => common
  obtain ⟨correct,hide,fast,network,targets⟩ :=
    HubFast.combined (T L) κTop p every participants allP learners
  have environment : Proto.env = Environment L :=
    HubFast.standard_environment_eq (T L) p every (a := anchor) (b := anchor)
      hu hw only 0 participants allP learners
  exact ⟨Proto,correct,hide,environment,network,fast,targets⟩

theorem hub_realizable (L : Semifilter P) (hub : Hub L) (anchor : V)
    (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V) :
    RealizableOn (T L) (Environment L) learners 2 := by
  obtain ⟨Proto,correct,hide,environment,network,_,targets⟩ :=
    hub_compiler L hub anchor participants allP learners
  exact ⟨Proto,correct,hide,environment,network,targets⟩

theorem pair_realizable [DecidableEq P] (L : Semifilter P) (pair : Pair L)
    (anchor : V) (learners : List V) :
    RealizableOn (T L) (Environment L) learners 2 := by
  obtain ⟨p,q,different,cover,full⟩ := pair
  letI : Nonempty V := ⟨anchor⟩
  letI : PairToken.TwoParticipants P := ⟨p,q,different,cover⟩
  exact PairToken.Fast.realizableOn_budget (T L) (fun _ => full) learners (fun _ => 0)

theorem four_compiler (L : Semifilter P)
    (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧ Proto.HidingCompletion ∧
      Proto.env = Environment L ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees Proto (fun a => a ∈ learners) ∧
      ∀ x : Target (T L), x.learner ∈ learners →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within 4 x M := by
  have environment : HBB4.HeterogeneousRecovery.Concrete.Environment (fun _ : V => 0) (T L) κTop 0 =
      Environment (V := V) L :=
    ConstantTotalOptimum.environment_eq_zero (T L) κTop (fun _ => 0) (fun _ _ _ _ => trivial)
  have stable : HBB4.HeterogeneousRecovery.Concrete.LocalEnvStable (T (V := V) L) κTop (fun _ => 0) :=
    (HBB4.HeterogeneousRecovery.Concrete.localEnvStable_constant (T L) κTop 0).mpr
      (HBB4.Local.Hiding.top_envStable (T L) 0)
  obtain ⟨Proto,correct,fast,hide,env,network,targets⟩ :=
    HBB4.HeterogeneousRecovery.Pooled.Run.exists_protocol_of_exposure (T L) κTop (fun _ => 0)
      participants allP learners (by intro p h k same; rfl) stable (by
        change ∃ M, HBB4.HeterogeneousRecovery.Concrete.Environment (fun _ : V => 0) (T L) κTop 0 M
        rw [environment]
        exact DepthThreeClassification.nonempty_environment L)
  refine ⟨Proto,correct,hide,env.trans environment,network,fast,?_⟩
  intro x member
  obtain ⟨p,hp,different⟩ := x.other
  obtain ⟨M,run,valid,fair,_,_,live,happy,unique,d,hd,delivery,place,only,honest,after,depth⟩ :=
    targets x.learner member x.value x.quorum x.quorum_ok p x.deliverer hp x.member different
  exact ⟨M,run,valid,fair,live,happy,unique,d,hd,delivery,place,only,honest,after,Nat.le_of_eq depth⟩

theorem four_realizable (L : Semifilter P)
    (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V) :
    RealizableOn (T L) (Environment L) learners 4 := by
  obtain ⟨Proto,correct,hide,environment,network,_,targets⟩ :=
    four_compiler L participants allP learners
  exact ⟨Proto,correct,hide,environment,network,targets⟩

/-- info: 'ModalDistribution.LowerBound.ConstantTotalArbitraryUpper.four_compiler' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms four_compiler

end ModalDistribution.LowerBound.ConstantTotalArbitraryUpper
