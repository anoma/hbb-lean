import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationProjection
import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationChecks

/-! # Completion checks survive seed enrichment without new slow decisions

Every newly permitted tuple may have arbitrary auxiliary syntax and an
arbitrary hereditary past. The sole label restriction is that each proper
slow-delivery tuple in the enlarged seed was already in the retained seed.
The proof projects entire continuation paths, including canonical live
normalizations, so it does not identify the two anchor-state graphs.
-/

namespace ModalDistribution.LowerBound.FiniteContinuationEnrichment

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable table_exposure)
open ExposureSeedFiniteTest.Executable (worldDecidableEq)
open FiniteFrontierExtension FiniteContinuationGuard FiniteContinuationChecks
open FiniteContinuationRepresentatives FiniteContinuationReachability
open SeedCausalProjection FiniteContinuationProjection
open scoped PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) := worldDecidableEq

abbrev Hist (P V : Type) := History P (signature V).EventType

theorem checks_of_retained_slow (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (A A' F F' : Hist P V) (largeSeed : F.val ⊆ A.val)
    (retainedSource : F'.val ⊆ A.val) (targetSeed : F'.val ⊆ A'.val)
    (initialNull : ∀ p, (p,†,PreHistory.empty) ∈ A'.val)
    (retainedSlow : ∀ d ∈ F.val, ∀ a u : V,
      d.event = .some ⟨.deliverSlow,[a,u]⟩ → d ∈ F'.val)
    (checks : Checks T table B participants values learners bases A' F') :
    Checks T table B participants values learners bases A F := by
  have targetInitial (H : Hist P V) : InitialAnchors A' emptyHist (SeedConeProjection.image F' H) :=
    (nullProjection F' H).initial_anchors A' targetSeed initialNull
      (fun w member => (mem_emptyHist w member).elim)
  have lift (H : Hist P V) (represented : H ∈ reps participants A)
      (nonempty : ∃ w, w ∈ H.val) (live : List P)
      (valid : Environment B T (fromTable table) 0 (PaddedEcho.run T (fromTable table) ∅ H))
      (b v : V)
      (guarded : Guard participants values learners bases table B A' F'
        (normalized A' (SeedConeProjection.image F' H) live) b v) :
      Guard participants values learners bases table B A F (normalized A H live) b v := by
    apply guard_of_projection T participants allP values allV learners bases basis table B stable
      A A' F F' largeSeed retainedSource targetSeed initialNull retainedSlow
      (normalized A H live) (normalized A' (SeedConeProjection.image F' H) live)
      ((nullProjection F' H).normalized A A' retainedSource nonempty live)
      (normalized_initial (reps_initial participants A represented) nonempty live)
    · exact ExposureProfileEnvironment.environment_of_sequential_mono (table_exposure table) stable
        valid rfl (PaddedEcho.run_corr ..)
        (fun p hp => (SeedCausalProjection.normalized_sequential A H live p).mpr hp)
    · exact guarded
  constructor
  · intro H represented live listed nonempty d hd a v label b member C valid sequential visible edge quorum
    let proj := nullProjection F' H
    have retained : d ∈ F'.val := retainedSlow d hd a v label
    have coneWithin : C.val ⊆ F'.val := by
      intro w hw
      rcases mem_coneHist.mp hw with rfl | before
      · exact retained
      · exact F'.time_subset retained w before
    have validH : Environment B T (fromTable table) 0 (PaddedEcho.run T (fromTable table) ∅ H) :=
      ExposureProfileEnvironment.environment_of_sequential_mono (table_exposure table) stable valid
        rfl (PaddedEcho.run_corr ..)
        (fun _ => isSequential_of_events_in (fun w hw _ => mem_unionHist.mpr (Or.inl hw)))
    have projectedValid := proj.graft_environment (table_exposure table) stable C coneWithin valid
    have projectedSequential : ∀ p ∈ live,
        isSequential p (unionHist (SeedConeProjection.image F' H) C).val :=
      fun p hp => proj.graft_sequential C coneWithin (sequential p hp)
    have projectedVisible : ∀ w ∈ C.val, w.place ∈ live → w ∈ (SeedConeProjection.image F' H).val :=
      fun w hw hp => proj.retained_visible (coneWithin w hw) (visible w hw hp)
    have projectedEdge : ∀ p, fromTable table p (unionHist (SeedConeProjection.image F' H) C).val a b :=
      fun p => proj.graft_correlation (table_exposure table) stable participants allP
        C coneWithin valid p p (edge p)
    have guarded := checks.cascade_of_history allP stable targetSeed (targetInitial H)
      (proj.nonempty nonempty) live listed retained label member projectedValid
      projectedSequential projectedVisible projectedEdge quorum
    exact lift H represented nonempty live validH b v guarded
  · intro H represented live listed nonempty b member v valid sequential quorum unique
    let proj := nullProjection F' H
    have projectedUnique : ∀ w ∈ (SeedConeProjection.image F' H).val, ∀ u : V,
        w.event = .some ⟨.propose,[u]⟩ → u = v :=
      fun w hw u label => unique w (proj.proper_fixed hw label).2 u label
    have guarded := checks.happy_of_history allP stable (targetInitial H)
      (proj.nonempty nonempty) live listed member (proj.environment (table_exposure table) stable valid)
      (fun p hp => proj.sequential (sequential p hp)) quorum projectedUnique
    exact lift H represented nonempty live valid b v guarded

/-- Initial auxiliary seed actions can be added without changing completion
feasibility. The retained and enlarged seeds use their own finite anchors. -/
theorem enrich (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (F F' : Hist P V) (within : F.val ⊆ F'.val)
    (noNewSlow : ∀ d ∈ F'.val, ∀ a u : V,
      d.event = .some ⟨.deliverSlow,[a,u]⟩ → d ∈ F.val)
    (checks : Checks T table B participants values learners bases
      (InitialContinuationAnchors.anchors participants values F) F) :
    Checks T table B participants values learners bases
      (InitialContinuationAnchors.anchors participants values F') F' :=
  checks_of_retained_slow T participants allP values allV learners bases basis table B stable
    (InitialContinuationAnchors.anchors participants values F')
    (InitialContinuationAnchors.anchors participants values F) F' F
    (InitialContinuationAnchors.seed_subset participants values F')
    (fun w hw => InitialContinuationAnchors.seed_subset participants values F' w (within w hw))
    (InitialContinuationAnchors.seed_subset participants values F)
    (InitialContinuationAnchors.null_initial participants allP values F) noNewSlow checks

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationEnrichment.enrich' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms enrich

end ModalDistribution.LowerBound.FiniteContinuationEnrichment
