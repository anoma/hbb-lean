import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationOpponents
import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationChecks

/-! # Pairwise completion checks for a fixed family of seed histories

If each pair of histories in a fixed finite family passes the original
completion checks, their union passes those checks. A happy-test failure
uses one opposing history; a cascade-test failure uses its source history
and one opposing history. The family is fixed throughout the statement.
Pair-specific choices of protocol witnesses are not identified with a
single family satisfying all these tests.
-/

namespace ModalDistribution.LowerBound.FiniteContinuationPairChecks

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable table_exposure)
open ExposureSeedFiniteTest.Executable (worldDecidableEq)
open FiniteFrontierExtension FiniteContinuationGuard FiniteContinuationChecks
open FiniteContinuationRepresentatives FiniteContinuationReachability
open SeedCausalProjection FiniteContinuationOpponents
open scoped PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) := worldDecidableEq

abbrev Hist (P V : Type) := History P (signature V).EventType

theorem checks_of_pairs (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (A F : Hist P V) (seedWithin : F.val ⊆ A.val) (family : List (Hist P V))
    (within : ∀ G ∈ family, G.val ⊆ F.val)
    (covers : ∀ d ∈ F.val, ∀ a v : V, d.event = .some ⟨.deliverSlow,[a,v]⟩ →
      ∃ G ∈ family, d ∈ G.val)
    (pairs : ∀ G ∈ family, ∀ K ∈ family,
      Checks T table B participants values learners bases
        (InitialContinuationAnchors.anchors participants values (unionHist G K)) (unionHist G K)) :
    Checks T table B participants values learners bases A F := by
  have pairWithin (G : Hist P V) (hg : G ∈ family) (K : Hist P V) (hk : K ∈ family) :
      (unionHist G K).val ⊆ A.val := by
    intro w hw
    apply seedWithin w
    exact (mem_unionHist.mp hw).elim (within G hg w) (within K hk w)
  have projectedInitial (S H : Hist P V) :
      InitialAnchors (InitialContinuationAnchors.anchors participants values S)
        emptyHist (SeedConeProjection.image S H) :=
    SeedConeProjection.anchored participants allP values S H
  have normalizedValid (H : Hist P V) (live : List P)
      (valid : Environment B T (fromTable table) 0 (PaddedEcho.run T (fromTable table) ∅ H)) :
      Environment B T (fromTable table) 0
        (PaddedEcho.run T (fromTable table) ∅ (normalized A H live)) :=
    ExposureProfileEnvironment.environment_of_sequential_mono (table_exposure table) stable valid
      rfl (PaddedEcho.run_corr ..)
      (fun p hp => (SeedCausalProjection.normalized_sequential A H live p).mpr hp)
  constructor
  · intro H represented live listed nonempty d hd a v label b member C valid sequential visible edge quorum
    obtain ⟨G,inFamily,sourceInG⟩ := covers d hd a v label
    have validH : Environment B T (fromTable table) 0 (PaddedEcho.run T (fromTable table) ∅ H) :=
      ExposureProfileEnvironment.environment_of_sequential_mono (table_exposure table) stable valid
        rfl (PaddedEcho.run_corr ..)
        (fun _ => isSequential_of_events_in (fun w hw _ => mem_unionHist.mpr (Or.inl hw)))
    apply guard_of_each_opponent T participants allP values allV learners bases basis table B stable
      A F (normalized A H live) seedWithin
      (normalized_initial (reps_initial participants A represented) nonempty live)
      (normalizedValid H live validH) b v
    intro e he c u opposing _
    obtain ⟨K,inFamilyK,opponentInK⟩ := covers e he c u opposing
    let S := unionHist G K
    let A' := InitialContinuationAnchors.anchors participants values S
    let proj := nullProjection S H
    have source : d ∈ S.val := mem_unionHist.mpr (Or.inl sourceInG)
    have coneWithin : C.val ⊆ S.val := by
      intro w hw
      rcases mem_coneHist.mp hw with rfl | before
      · exact source
      · exact S.time_subset source w before
    have projectedValid := proj.graft_environment (table_exposure table) stable C coneWithin valid
    have projectedSequential : ∀ p ∈ live,
        isSequential p (unionHist (SeedConeProjection.image S H) C).val :=
      fun p hp => proj.graft_sequential C coneWithin (sequential p hp)
    have projectedVisible : ∀ w ∈ C.val, w.place ∈ live → w ∈ (SeedConeProjection.image S H).val :=
      fun w hw hp => proj.retained_visible (coneWithin w hw) (visible w hw hp)
    have projectedEdge : ∀ p, fromTable table p (unionHist (SeedConeProjection.image S H) C).val a b :=
      fun p => proj.graft_correlation (table_exposure table) stable participants allP
        C coneWithin valid p p (edge p)
    have guarded := (pairs G inFamily K inFamilyK).cascade_of_history allP stable
      (InitialContinuationAnchors.seed_subset participants values S) (projectedInitial S H)
      (proj.nonempty nonempty) live listed source label member projectedValid
      projectedSequential projectedVisible projectedEdge quorum
    exact ⟨S,normalized A' (SeedConeProjection.image S H) live,pairWithin G inFamily K inFamilyK,
      mem_unionHist.mpr (Or.inr opponentInK),
      ⟨proj.normalized A A' (pairWithin G inFamily K inFamilyK) nonempty live⟩,guarded⟩
  · intro H represented live listed nonempty b member v valid sequential quorum unique
    apply guard_of_each_opponent T participants allP values allV learners bases basis table B stable
      A F (normalized A H live) seedWithin
      (normalized_initial (reps_initial participants A represented) nonempty live)
      (normalizedValid H live valid) b v
    intro d hd a u label _
    obtain ⟨G,inFamily,opponentInG⟩ := covers d hd a u label
    let S := unionHist G G
    let A' := InitialContinuationAnchors.anchors participants values S
    let proj := nullProjection S H
    have projectedUnique : ∀ w ∈ (SeedConeProjection.image S H).val, ∀ u : V,
        w.event = .some ⟨.propose,[u]⟩ → u = v :=
      fun w hw u label => unique w (proj.proper_fixed hw label).2 u label
    have guarded := (pairs G inFamily G inFamily).happy_of_history allP stable
      (projectedInitial S H) (proj.nonempty nonempty) live listed member
      (proj.environment (table_exposure table) stable valid)
      (fun p hp => proj.sequential (sequential p hp)) quorum projectedUnique
    exact ⟨S,normalized A' (SeedConeProjection.image S H) live,pairWithin G inFamily G inFamily,
      mem_unionHist.mpr (Or.inl opponentInG),
      ⟨proj.normalized A A' (pairWithin G inFamily G inFamily) nonempty live⟩,guarded⟩

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationPairChecks.checks_of_pairs' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checks_of_pairs

end ModalDistribution.LowerBound.FiniteContinuationPairChecks
