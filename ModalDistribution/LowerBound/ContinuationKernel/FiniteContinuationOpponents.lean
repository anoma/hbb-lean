import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationProjection

/-! # Each rejected continuation guard has one retained opposing decision

The retained seed may be chosen separately for each possible opposing slow
delivery. It need not retain every other slow tuple. The rejecting path is
projected only after its endpoint is known, fixing that endpoint's hereditary
cone. This theorem concerns fixed seed choices, not the existence of a
common choice of witnesses for different proposal payloads.
-/

namespace ModalDistribution.LowerBound.FiniteContinuationOpponents

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable table_exposure)
open ExposureSeedFiniteTest.Executable (worldDecidableEq)
open FiniteFrontierExtension FiniteContinuationKernel FiniteContinuationGuard
open FiniteContinuationRepresentatives FiniteContinuationReachability
open SeedCausalProjection FiniteContinuationProjection
open scoped PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) := worldDecidableEq

abbrev Hist (P V : Type) := History P (signature V).EventType

theorem guard_of_each_opponent (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (A F H : Hist P V) (seedWithin : F.val ⊆ A.val)
    (initial : InitialAnchors A emptyHist H)
    (valid : Environment B T (fromTable table) 0 (PaddedEcho.run T (fromTable table) ∅ H))
    (a v : V)
    (supported : ∀ d ∈ F.val, ∀ c u : V,
      d.event = .some ⟨.deliverSlow,[c,u]⟩ → v ≠ u →
      ∃ F' J, F'.val ⊆ A.val ∧ d ∈ F'.val ∧ Nonempty (Projection F' H J) ∧
        Guard participants values learners bases table B
          (InitialContinuationAnchors.anchors participants values F') F' J a v) :
    Guard participants values learners bases table B A F H a v := by
  classical
  cases result : kernelCheck participants values learners bases table B A F
      (atHistory participants A H a v) with
  | true => exact result
  | false =>
    obtain ⟨R,found⟩ := lookup_complete participants allP A H initial
    have member := lookup_node_mem participants values allV A
      (n := atHistory participants A H a v) found
    obtain ⟨length,_,target,path,valueEq,S,lookupS,d,hd,c,u,label,different,validS,edgeS⟩ :=
      rejected_seed T participants allP values allV learners bases basis table B stable
        A F (atHistory participants A H a v) member result
    obtain ⟨F',J,retainedWithin,retained,⟨proj⟩,guarded⟩ := supported d hd c u label different
    let A' := InitialContinuationAnchors.anchors participants values F'
    have targetSeed := InitialContinuationAnchors.seed_subset participants values F'
    have initialNull := InitialContinuationAnchors.null_initial participants allP values F'
    have start : Tracking T participants values learners bases table B A A' F'
        (atHistory participants A H a v) := ⟨H,J,⟨proj⟩,rfl,valid,guarded⟩
    obtain ⟨K,L,⟨projection⟩,stateK,_,guardedL⟩ :=
      start.path T participants allP values allV learners bases basis table B stable
        A A' F' retainedWithin targetSeed initialNull path
    have foundK : lookup participants A (FiniteContinuationState.summary participants A K) = some S := by
      rwa [stateK]
    have same := lookup_same_state participants allP A K foundK
    let C := coneHist F d hd
    have withinLarge : C.val ⊆ A.val := by
      intro w hw
      rcases mem_coneHist.mp hw with rfl | before
      · exact seedWithin _ hd
      · exact seedWithin w (F.time_subset hd w before)
    have withinSmall : C.val ⊆ F'.val := by
      intro w hw
      rcases mem_coneHist.mp hw with rfl | before
      · exact retained
      · exact F'.time_subset retained w before
    have validKC : Environment B T (fromTable table) 0
        (PaddedEcho.run T (fromTable table) ∅ (unionHist K C)) :=
      (FiniteContinuationSemantics.graft_environment_iff (table_exposure table) stable
        same.summary withinLarge).mpr validS
    have edgeK : ∀ p, fromTable table p (unionHist K C).val target.learner c := by
      intro p
      rw [FiniteContinuationSemantics.graft_correlation_eq (table_exposure table)
        same.summary withinLarge p]
      exact edgeS p
    have validLC := projection.graft_environment (table_exposure table) stable C withinSmall validKC
    have edgeL : ∀ p, fromTable table p (unionHist L C).val target.learner c :=
      fun p => projection.graft_correlation (table_exposure table) stable participants allP
        C withinSmall validKC p p (edgeK p)
    have safe := guardedL.safe T allP allV basis stable targetSeed
    have equal : target.value = u := safe d retained c u label validLC (by
      intro p
      change corrOf (symbols 0).toBase (PaddedEcho.run T (fromTable table) ∅ (unionHist L C))
        p (unionHist L C).val target.learner c
      rw [PaddedEcho.run_corr]
      exact edgeL p)
    exact (different (valueEq.symm.trans equal)).elim

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationOpponents.guard_of_each_opponent' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guard_of_each_opponent

end ModalDistribution.LowerBound.FiniteContinuationOpponents
