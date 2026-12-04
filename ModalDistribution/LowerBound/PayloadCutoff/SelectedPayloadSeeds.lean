import ModalDistribution.LowerBound.PayloadCutoff.SelectedPayloadDepth
import ModalDistribution.LowerBound.PayloadCutoff.UnarySeedFamilies

/-! # Accepted seeds from a selected payload target set

The selected payload list only determines the target roots extracted from
the original protocol. Correctness, free proposals, the environment and the
finite continuation checks still quantify the full ambient value type.
-/

namespace ModalDistribution.LowerBound.SelectedPayloadSeeds

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable table_exposure)
open ChangingExposureParameters (Parameters)
open InitialContinuationAnchors (anchors)
open TopologyDepth.Synthesis (Target Within)
open SeedTargetEnumeration (Key Eligible target)
open ExposureSeedProjection (SeedPermissions)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

abbrev Hist (P V : Type) := History P (signature V).EventType
abbrev W (P V : Type) := World P (signature V).EventType

omit [Nonempty P] [DecidableEq V] in
theorem enumerate_payload (participants : List P) (payloads learners : List V)
    (bases : V → List (List P)) {k : Key P V}
    (member : k ∈ SeedTargetEnumeration.enumerate participants payloads learners bases) :
    k.value ∈ payloads := by
  obtain ⟨a,_,rest⟩ := List.mem_flatMap.mp (List.mem_filter.mp member).1
  obtain ⟨v,present,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨quorum,_,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp rest
  exact present

theorem select_targets
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (payloads learners : List V) (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (correct : HBB4.Local.CorrectOn Proto (fun a => a ∈ learners))
    (stable : LocalEnvStable T (fromTable table) B)
    (environment : Proto.env = Environment B T (fromTable table) 0)
    (v u : V) (different : v ≠ u) (cap : Nat)
    (targets : ∀ x : Target T, x.learner ∈ learners → x.value ∈ payloads →
      ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within cap x M) :
    ∃ seeds : List (W P V),
      seeds.length = (SeedTargetEnumeration.enumerate participants payloads learners bases).length ∧
      (∀ d ∈ seeds, isHereditarilyTransitive d.time) ∧
      (∀ d ∈ seeds, HonestCone d) ∧ (∀ d ∈ seeds, worldDepth d ≤ cap) ∧
      ∃ F : Hist P V, SeedHistoryFinite.build seeds = some F ∧
        SeedPermissions Proto T (fromTable table) F ∧
        HonestExposureProvenance.SeedInput (fromTable table) F (fun a => a ∈ learners) ∧
        ∀ x : Target T, x.learner ∈ learners → x.value ∈ payloads → SeedReady.SeedTarget F cap x := by
  let keys := SeedTargetEnumeration.enumerate participants payloads learners bases
  have eligible : ∀ k ∈ keys, Eligible T k := fun _ member =>
    SeedTargetEnumeration.enumerate_eligible T bases basis participants payloads learners member
  obtain ⟨seeds,count,formed,honest,depth,F,built,permissions,input,serves⟩ :=
    ChangingExposureWitnessExtraction.select_and_build Proto correct T (fromTable table) B
      (table_exposure table) stable environment v u different cap keys eligible
      (fun k member => targets (target T k (eligible k member))
        (SeedTargetEnumeration.enumerate_learner participants payloads learners bases member)
        (enumerate_payload participants payloads learners bases member))
  refine ⟨seeds,count,formed,honest,depth,F,built,permissions,input,?_⟩
  intro x learner value
  obtain ⟨k,member,matching⟩ := UnarySeedFamilies.complete_at T bases basis participants allP
    payloads learners x learner value
  exact SeedTargetEnumeration.target_eq matching (eligible k member) ▸ serves k member

theorem normalized_seed
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners payloads : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (v u : V) (different : v ≠ u) {cap : Nat}
    (realized : SelectedPayloadDepth.RealizableOn T (Environment B T (fromTable table) 0)
      learners payloads cap) :
    ∃ F : Hist P V, GuardedLearnerFast.Compiler.NormalizedSeed F ∧
      Parameters T table B participants values learners bases F ∧
      ∀ x : Target T, x.learner ∈ learners → x.value ∈ payloads → SeedReady.SeedTarget F cap x := by
  obtain ⟨Proto,correct,hidden,environment,_,targets⟩ := realized
  obtain ⟨seeds,_,formed,honest,depth,F,built,permissions,input,serves⟩ :=
    select_targets Proto T table B participants allP payloads learners bases basis correct stable
      environment v u different cap targets
  obtain ⟨f,labels,fixed,candidates⟩ :=
    SeedHistoryFinite.normalized_assignments participants allP values allV seeds cap formed honest depth
  let e : EventLabelAutomorphism.Iso V := ⟨labels,fixed⟩
  let normalized := seeds.map (SeedNormalizationTransport.world f e)
  have formedNormalized : ∀ d ∈ normalized, isHereditarilyTransitive d.time := by
    intro d member
    obtain ⟨w,old,rfl⟩ := List.mem_map.mp member
    exact SeedNormalizationTransport.hereditary f e w (formed w old)
  obtain ⟨G,builtG⟩ := SeedHistoryFinite.build_complete normalized formedNormalized
  have image : SeedNormalizationTransport.MemberImage f e F G :=
    SeedNormalizationTransport.image_of_covers f e
      (SeedHistoryFinite.build_sound built).1 (SeedHistoryFinite.build_sound builtG).1
  let Next := SeedNormalizationTransport.protocol f e Proto
  have nextCorrect : HBB4.Local.CorrectOn Next (fun a => a ∈ learners) :=
    SeedNormalizationTransport.correctOn f e Proto _ correct
  have nextHidden : Next.HidingCompletion := SeedNormalizationTransport.hiding_completion f e Proto hidden
  have nextEnvironment : Next.env = Environment B T (fromTable table) 0 :=
    SeedNormalizationTransport.environment_eq f e Proto T (fromTable table) B
      (table_exposure table) stable environment
  have nextSeed : SeedPermissions Next T (fromTable table) G :=
    SeedNormalizationTransport.seedPermissions f e Proto T (fromTable table) (table_exposure table)
      image permissions
  refine ⟨G,GuardedLearnerFast.Compiler.normalized_of_assignment candidates builtG,
    ⟨ChangingExposureParameters.seedInput_of_image f e image input,?_,?_⟩,?_⟩
  · exact SeedClass.originalSeedAgreement_of_extension Next T (fromTable table) B
      nextCorrect.1 nextEnvironment G nextSeed
  · exact FiniteContinuationChecks.checks_of_protocol Next T participants allP values allV learners
      bases basis table B stable (anchors participants values G) G
      (InitialContinuationAnchors.seed_subset participants values G)
      (InitialContinuationAnchors.permissions Next T (fromTable table) participants values G nextSeed)
      nextEnvironment nextCorrect nextHidden
  · intro x member value
    exact SeedNormalizationTransport.seedTarget f e image (serves x member value)

/-- info: 'ModalDistribution.LowerBound.SelectedPayloadSeeds.normalized_seed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalized_seed

end ModalDistribution.LowerBound.SelectedPayloadSeeds
