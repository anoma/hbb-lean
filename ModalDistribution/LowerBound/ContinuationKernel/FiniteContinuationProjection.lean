import ModalDistribution.LowerBound.ContinuationKernel.SeedCausalEnvironment
import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationCounterexample
import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationGuard

/-! # One-sided projection of finite continuation paths

Ordinary graph steps are first simulated above the current literal source
history. Their projections are admitted anchored-initial extensions.
Canonical normalization maps to canonical normalization with the target
anchors. Thus a target guard follows every source graph path, although the
two finite graphs need not have equal states or equal anchor sets.
-/

namespace ModalDistribution.LowerBound.FiniteContinuationProjection

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable table_exposure environmentCheck_spec)
open ExposureSeedFiniteTest.Executable (worldDecidableEq)
open FiniteFrontierExtension FiniteContinuationKernel FiniteContinuationGuard
open FiniteContinuationRepresentatives FiniteContinuationReachability
open SeedCausalProjection
open FiniteSafetyCounterexample (Path)
open scoped PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) := worldDecidableEq

abbrev Hist (P V : Type) := History P (signature V).EventType

def Tracking (T : Topology (signature V) P)
    (participants : List P) (values learners : List V) (bases : V → List (List P))
    (table : Table P V) (B : V → Nat) (A A' F : Hist P V) (n : Node V) : Prop :=
  ∃ H J, Nonempty (Projection F H J) ∧
    FiniteContinuationState.summary participants A H = n.state ∧
    Environment B T (fromTable table) 0 (PaddedEcho.run T (fromTable table) ∅ H) ∧
    Guard participants values learners bases table B A' F J n.learner n.value

theorem Tracking.successor (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (A A' F : Hist P V) (sourceSeed : F.val ⊆ A.val) (targetSeed : F.val ⊆ A'.val)
    (initialNull : ∀ p, (p,†,PreHistory.empty) ∈ A'.val)
    {n target : Node V}
    (tracked : Tracking T participants values learners bases table B A A' F n)
    (edge : target ∈ successors participants values learners bases table B A n) :
    Tracking T participants values learners bases table B A A' F target := by
  obtain ⟨H,J,⟨proj⟩,state,valid,guarded⟩ := tracked
  cases found : lookup participants A n.state with
  | none => simp only [successors,found,List.not_mem_nil] at edge
  | some R =>
    have foundH : lookup participants A (FiniteContinuationState.summary participants A H) = some R := by
      rwa [state]
    have same := lookup_same_state participants allP A H foundH
    simp only [successors,found] at edge
    rcases List.mem_append.mp edge with extension | normalization
    · obtain ⟨N,step,admitted,rfl⟩ :=
        (extensionNext_spec participants values bases table B A R _ _ target).mp extension
      have stepR := (FiniteContinuationTransitions.next_sound participants A R N step).1
      obtain ⟨N',step',matching⟩ :=
        FiniteContinuationTransitions.step_complete participants allP same.symm stepR
      have keep := (step_initialAnchors
        (FiniteContinuationTransitions.next_sound participants A H N' step').1).1
      have validN := (environmentCheck_spec T participants allP values allV bases basis table B stable
        (PaddedEcho.run T (fromTable table) ∅ N) rfl (PaddedEcho.run_corr ..)).mp admitted
      have validN' := (FiniteContinuationSemantics.environment_iff (table_exposure table) stable
        matching.summary).mp validN
      let proj' := proj.extend N'
      have guarded' := guarded.extend T allP allV basis stable
        (extension_initial_anchors proj A' targetSeed initialNull keep)
        (proj'.environment (table_exposure table) stable validN')
      exact ⟨N',extensionImage proj N',⟨proj'⟩,
        (FiniteContinuationState.summary_eq_iff participants allP A N' N).mpr matching.symm,
        validN',guarded'⟩
    · obtain ⟨nonemptyR,live,listed,kind⟩ :=
        (normalizationNext_spec participants learners bases table A R _ _ target).mp normalization
      have nonemptyH : ∃ w, w ∈ H.val := by
        obtain ⟨w,member⟩ := nonemptyR
        obtain ⟨z,present,_⟩ := same.types.backward w member
        exact ⟨z,present⟩
      have normalizedState := (FiniteContinuationState.summary_eq_iff participants allP A
        (normalized A H live) (normalized A R live)).mpr (same.normalized nonemptyH)
      have validH : Environment B T (fromTable table) 0
          (PaddedEcho.run T (fromTable table) ∅ (normalized A H live)) :=
        ExposureProfileEnvironment.environment_of_sequential_mono (table_exposure table) stable valid
          rfl (PaddedEcho.run_corr ..)
          (fun p hp => (SeedCausalProjection.normalized_sequential A H live p).mpr hp)
      let proj' := proj.normalized A A' sourceSeed nonemptyH live
      rcases kind with rfl | ⟨b,member,checked,rfl⟩
      · exact ⟨normalized A H live,normalized A' J live,⟨proj'⟩,normalizedState,validH,
          guarded.normalize allP (proj.nonempty nonemptyH) live listed⟩
      · obtain ⟨sequentialR,correlatedR,quorum⟩ :=
          (crossCheck_spec T participants allP bases basis table R live _ b).mp checked
        have sequentialJ : ∀ p ∈ live, isSequential p J.val :=
          fun p hp => proj.sequential ((same.summary.sequential p).mpr (sequentialR p hp))
        have correlatedH : ∀ p, fromTable table p H.val n.learner b := by
          intro p
          rw [FiniteContinuationSemantics.correlation_eq (table_exposure table) same.summary p]
          exact correlatedR p
        have correlatedJ : ∀ p, fromTable table p J.val n.learner b :=
          fun p => proj.correlation (table_exposure table) stable participants allP valid p p (correlatedH p)
        exact ⟨normalized A H live,normalized A' J live,⟨proj'⟩,normalizedState,validH,
          guarded.cross T allP basis (proj.nonempty nonemptyH) live listed sequentialJ member correlatedJ quorum⟩

theorem Tracking.path (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (A A' F : Hist P V) (sourceSeed : F.val ⊆ A.val) (targetSeed : F.val ⊆ A'.val)
    (initialNull : ∀ p, (p,†,PreHistory.empty) ∈ A'.val)
    {n target : Node V} {length : Nat}
    (tracked : Tracking T participants values learners bases table B A A' F n)
    (path : Path (successors participants values learners bases table B A) length n target) :
    Tracking T participants values learners bases table B A A' F target := by
  induction path with
  | refl => exact tracked
  | step edge _ ih =>
    exact ih (tracked.successor T participants allP values allV learners bases basis table B stable
      A A' F sourceSeed targetSeed initialNull edge)

/-- A guard with fewer anchors implies the larger-anchor guard whenever
the projection fixes every possible opposing seed delivery. No equality
between the two finite state graphs is assumed. -/
theorem guard_of_projection (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (A A' F F' : Hist P V) (largeSeed : F.val ⊆ A.val)
    (retainedSource : F'.val ⊆ A.val) (targetSeed : F'.val ⊆ A'.val)
    (initialNull : ∀ p, (p,†,PreHistory.empty) ∈ A'.val)
    (retainedSlow : ∀ d ∈ F.val, ∀ a u : V,
      d.event = .some ⟨.deliverSlow,[a,u]⟩ → d ∈ F'.val)
    (H J : Hist P V) (proj : Projection F' H J)
    (initial : InitialAnchors A emptyHist H)
    (valid : Environment B T (fromTable table) 0 (PaddedEcho.run T (fromTable table) ∅ H))
    (a v : V) (guarded : Guard participants values learners bases table B A' F' J a v) :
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
    have start : Tracking T participants values learners bases table B A A' F'
        (atHistory participants A H a v) := ⟨H,J,⟨proj⟩,rfl,valid,guarded⟩
    obtain ⟨K,L,⟨projection⟩,stateK,validK,guardedL⟩ :=
      start.path T participants allP values allV learners bases basis table B stable
        A A' F' retainedSource targetSeed initialNull path
    have foundK : lookup participants A (FiniteContinuationState.summary participants A K) = some S := by
      rwa [stateK]
    have same := lookup_same_state participants allP A K foundK
    have retained : d ∈ F'.val := retainedSlow d hd c u label
    let C := coneHist F d hd
    have withinLarge : C.val ⊆ A.val := by
      intro w hw
      rcases mem_coneHist.mp hw with rfl | before
      · exact largeSeed _ hd
      · exact largeSeed w (F.time_subset hd w before)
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

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationProjection.Tracking.path' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Tracking.path

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationProjection.guard_of_projection' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guard_of_projection

end ModalDistribution.LowerBound.FiniteContinuationProjection
