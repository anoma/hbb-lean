import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationInactive

/-! # Restoring protected learners whose initial rows are empty

The guard graph may omit an initially unrelated learner from its transfer
list. No admitted transfer reaches that learner, and its Happy obligation
has an unconditional guard. Thus completion checks for the active protected
learners imply the checks for the original protected list.
-/

namespace ModalDistribution.LowerBound.FiniteContinuationInactiveLearners

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment
  (Table QuorumBasis fromTable table_exposure environmentCheck_spec)
open HonestExposureProvenance (EmptyRelated)
open FiniteContinuationInactive
open FiniteContinuationGuard FiniteContinuationKernel FiniteContinuationRepresentatives
open FiniteContinuationReachability FiniteFrontierExtension
open scoped PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

abbrev Hist (P V : Type) := History P (signature V).EventType

theorem guard_of_active_coverage
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (oldLearners learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (coverage : ∀ b ∈ learners, EmptyRelated (fromTable table) b b → b ∈ oldLearners)
    (A F H : Hist P V)
    (valid : Environment B T (fromTable table) 0 (PaddedEcho.run T (fromTable table) ∅ H))
    (a v : V) (guarded : Guard participants values oldLearners bases table B A F H a v) :
    Guard participants values learners bases table B A F H a v := by
  let X : Set (Node V) := fun n => ∃ R, lookup participants A n.state = some R ∧
    Environment B T (fromTable table) 0 (PaddedEcho.run T (fromTable table) ∅ R) ∧
    kernelCheck participants values oldLearners bases table B A F n = true
  have ofHistory {N : Hist P V} {b u : V}
      (initialN : InitialAnchors A emptyHist N)
      (validN : Environment B T (fromTable table) 0 (PaddedEcho.run T (fromTable table) ∅ N))
      (yes : kernelCheck participants values oldLearners bases table B A F
        (atHistory participants A N b u) = true) : X (atHistory participants A N b u) := by
    obtain ⟨R,found⟩ := lookup_complete participants allP A N initialN
    have same := lookup_same_state participants allP A N found
    exact ⟨R,found,(FiniteContinuationSemantics.environment_iff (table_exposure table)
      stable same.summary).mp validN,yes⟩
  have subset : ∀ n ∈ X, n ∈ nodes participants values A := by
    rintro n ⟨R,found,_,_⟩
    obtain ⟨represented,key⟩ := lookup_sound participants A found
    rw [← atHistory_eq participants A R n key]
    exact node_mem participants values A R represented (allV _) (allV _)
  have postfixed : FiniteSafetyKernel.Postfixed
      (baseSafe participants values bases table B A F)
      (successors participants values learners bases table B A) X := by
    rintro n ⟨R,found,validR,yes⟩
    have original := kernelCheck_sound participants values oldLearners bases table B A F n yes
    have represented := (lookup_sound participants A found).1
    have initialR := reps_initial participants A represented
    refine ⟨original.2.1,?_⟩
    intro target edge
    simp only [successors,found] at edge
    rcases List.mem_append.mp edge with extension | normalization
    · have oldEdge : target ∈ successors participants values oldLearners bases table B A n := by
        simp only [successors,found]
        exact List.mem_append.mpr (Or.inl extension)
      have yesTarget := original.2.2 target oldEdge
      obtain ⟨N,step,checked,rfl⟩ :=
        (extensionNext_spec participants values bases table B A R _ _ target).mp extension
      have initialN := initialR.trans (step_initialAnchors
        (FiniteContinuationTransitions.next_sound participants A R N step).1)
      have validN := (environmentCheck_spec T participants allP values allV bases basis table B stable
        (PaddedEcho.run T (fromTable table) ∅ N) rfl (PaddedEcho.run_corr ..)).mp checked
      exact ofHistory initialN validN yesTarget
    · obtain ⟨nonempty,live,listed,kind⟩ :=
        (normalizationNext_spec participants learners bases table A R _ _ target).mp normalization
      have initialN := normalized_initial initialR nonempty live
      have validN : Environment B T (fromTable table) 0
          (PaddedEcho.run T (fromTable table) ∅ (normalized A R live)) :=
        ExposureProfileEnvironment.environment_of_sequential_mono (table_exposure table) stable validR
          rfl (PaddedEcho.run_corr ..)
          (fun p seq => (SeedCausalProjection.normalized_sequential A R live p).mpr seq)
      have oldKind : target = atHistory participants A (normalized A R live) n.learner n.value ∨
          ∃ b ∈ oldLearners, crossCheck participants bases table R live n.learner b = true ∧
            target = atHistory participants A (normalized A R live) b n.value := by
        rcases kind with equal | ⟨b,member,checked,equal⟩
        · exact Or.inl equal
        · have edgeR := (crossCheck_spec T participants allP bases basis table R live _ b).mp checked
          have active := right_self_at_empty_of_edge T table B participants allP stable validR
            (edgeR.2.1 (Classical.ofNonempty : P))
          exact Or.inr ⟨b,coverage b member active,checked,equal⟩
      have oldEdge : target ∈ successors participants values oldLearners bases table B A n := by
        simp only [successors,found]
        apply List.mem_append.mpr
        exact Or.inr ((normalizationNext_spec participants oldLearners bases table A R _ _ target).mpr
          ⟨nonempty,live,listed,oldKind⟩)
      have yesTarget := original.2.2 target oldEdge
      rcases oldKind with rfl | ⟨_,_,_,rfl⟩ <;>
        exact ofHistory initialN validN yesTarget
  obtain ⟨R,found,same⟩ := guarded.representative allP
  have start : X (atHistory participants A H a v) :=
    ⟨R,found,(FiniteContinuationSemantics.environment_iff (table_exposure table)
      stable same.summary).mp valid,guarded⟩
  apply decide_eq_true
  exact FiniteSafetyKernel.greatest (nodes participants values A)
    (baseSafe participants values bases table B A F)
    (successors participants values learners bases table B A) X subset postfixed
    (atHistory participants A H a v) start

theorem checks_of_active_coverage
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (oldLearners learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (coverage : ∀ b ∈ learners, EmptyRelated (fromTable table) b b → b ∈ oldLearners)
    (A F : Hist P V)
    (checks : FiniteContinuationChecks.Checks T table B participants values oldLearners bases A F) :
    FiniteContinuationChecks.Checks T table B participants values learners bases A F := by
  have normalizedValid (H : Hist P V) (live : List P)
      (valid : Environment B T (fromTable table) 0 (PaddedEcho.run T (fromTable table) ∅ H)) :
      Environment B T (fromTable table) 0 (PaddedEcho.run T (fromTable table) ∅ (normalized A H live)) :=
    ExposureProfileEnvironment.environment_of_sequential_mono (table_exposure table) stable valid
      rfl (PaddedEcho.run_corr ..)
      (fun p seq => (SeedCausalProjection.normalized_sequential A H live p).mpr seq)
  constructor
  · intro H represented live listed nonempty d hd a v label b member C valid seq visible edges quorum
    have active := right_self_at_empty_of_edge T table B participants allP stable valid
      (edges (Classical.ofNonempty : P))
    have validH : Environment B T (fromTable table) 0 (PaddedEcho.run T (fromTable table) ∅ H) :=
      ExposureProfileEnvironment.environment_of_sequential_mono (table_exposure table) stable valid
        rfl (PaddedEcho.run_corr ..)
        (fun _ => isSequential_of_events_in (fun _ hw _ => mem_unionHist.mpr (Or.inl hw)))
    exact guard_of_active_coverage T table B participants allP values allV oldLearners learners bases
      basis stable coverage A F (normalized A H live) (normalizedValid H live validH) b v
      (checks.cascade H represented live listed nonempty d hd a v label b
        (coverage b member active) valid seq visible edges quorum)
  · intro H represented live listed nonempty b member v valid seq quorum unique
    by_cases active : EmptyRelated (fromTable table) b b
    · exact guard_of_active_coverage T table B participants allP values allV oldLearners learners bases
        basis stable coverage A F (normalized A H live) (normalizedValid H live valid) b v
        (checks.happy H represented live listed nonempty b (coverage b member active) v
          valid seq quorum unique)
    · exact guard_of_inactive T table B participants allP values allV learners bases basis stable
        A F (normalized A H live)
        (normalized_initial (reps_initial participants A represented) nonempty live)
        (normalizedValid H live valid) b v active

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationInactiveLearners.checks_of_active_coverage' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checks_of_active_coverage

end ModalDistribution.LowerBound.FiniteContinuationInactiveLearners
