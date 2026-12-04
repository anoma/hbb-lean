import ModalDistribution.LowerBound.ExposureOptimum.ChangingExposureOptimumSearch
import ModalDistribution.LowerBound.ExposureOptimum.ChangingExposureWitnessExtraction
import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationChecksNecessary
import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationSingleton
import ModalDistribution.LowerBound.SeedSearch.SeedProtectedOptimum

/-! # Completeness of finite search under changing exposure rows

Every arbitrary original realization yields one finite target-seed family.
Global bijections normalize its list syntax and auxiliary labels while
conjugating the original protocol. The normalized protocol supplies all
finite continuation obligations. No prescribed continuation algorithm is
assumed in this direction.
-/

namespace ModalDistribution.LowerBound.ChangingExposureOptimumComplete

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable table_exposure)
open SeedOptimumSearch (assignments)
open ChangingExposureOptimumSearch (Accepted)
open SeedProtectedOptimum (RealizableOn)
open InitialContinuationAnchors (anchors)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

def CompleteOn (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (values learners : List V) (bases : V → List (List P)) : Prop :=
  ∀ cap, RealizableOn T (Environment B T (fromTable table) 0) learners cap →
    ∃ seeds ∈ assignments participants values learners bases cap,
      Accepted T table B participants values learners bases cap seeds

theorem complete_two_values
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B) (v u : V) (different : v ≠ u) :
    CompleteOn T table B participants values learners bases := by
  intro cap realized
  obtain ⟨Proto,correct,hide,env,_,targets⟩ := realized
  obtain ⟨seeds,count,formed,honest,depth,F,built,permissions,input,serves⟩ :=
    ChangingExposureWitnessExtraction.select_all_targets Proto T (fromTable table) B
      participants allP values allV learners bases basis correct (table_exposure table) stable env
      v u different cap targets
  obtain ⟨f,labels,fixed,candidates⟩ :=
    SeedHistoryFinite.normalized_assignments participants allP values allV seeds cap formed honest depth
  let e : EventLabelAutomorphism.Iso V := ⟨labels,fixed⟩
  let normalized := seeds.map (SeedNormalizationTransport.world f e)
  have normalizedFormed : ∀ d ∈ normalized, isHereditarilyTransitive d.time := by
    intro d hd
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hd
    exact SeedNormalizationTransport.hereditary f e s (formed s hs)
  obtain ⟨G,builtG⟩ := SeedHistoryFinite.build_complete normalized normalizedFormed
  have image : SeedNormalizationTransport.MemberImage f e F G :=
    SeedNormalizationTransport.image_of_covers f e
      (SeedHistoryFinite.build_sound built).1 (SeedHistoryFinite.build_sound builtG).1
  let Next := SeedNormalizationTransport.protocol f e Proto
  have nextCorrect : HBB4.Local.CorrectOn Next (fun a => a ∈ learners) :=
    SeedNormalizationTransport.correctOn f e Proto _ correct
  have nextHide : Next.HidingCompletion :=
    SeedNormalizationTransport.hiding_completion f e Proto hide
  have nextEnv : Next.env = Environment B T (fromTable table) 0 :=
    SeedNormalizationTransport.environment_eq f e Proto T (fromTable table) B
      (table_exposure table) stable env
  have nextSeed : ExposureSeedProjection.SeedPermissions Next T (fromTable table) G :=
    SeedNormalizationTransport.seedPermissions f e Proto T (fromTable table)
      (table_exposure table) image permissions
  have nextAnchors : ExposureSeedProjection.SeedPermissions Next T (fromTable table)
      (anchors participants values G) :=
    InitialContinuationAnchors.permissions Next T (fromTable table) participants values G nextSeed
  refine ⟨normalized,?_,G,builtG,?_,?_⟩
  · change normalized ∈ SeedHistoryFinite.boundedAssignments participants values
      (SeedTargetEnumeration.enumerate participants values learners bases).length cap
    change normalized ∈ SeedHistoryFinite.boundedAssignments participants values seeds.length cap
      at candidates
    rwa [count] at candidates
  · exact ⟨ChangingExposureParameters.seedInput_of_image f e image input,
      SeedClass.originalSeedAgreement_of_extension Next T (fromTable table) B
        nextCorrect.1 nextEnv G nextSeed,
      FiniteContinuationChecks.checks_of_protocol Next T participants allP values allV learners
        bases basis table B stable (anchors participants values G) G
        (InitialContinuationAnchors.seed_subset participants values G) nextAnchors
        nextEnv nextCorrect nextHide⟩
  · intro x member
    exact SeedNormalizationTransport.seedTarget f e image (serves x member)

theorem complete_singleton [Subsingleton V]
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B) :
    CompleteOn T table B participants values learners bases := by
  intro cap realized
  obtain ⟨seeds,member,F,built,input,_,_,targets⟩ :=
    SeedProtectedOptimum.complete_singleton T (fromTable table) B participants allP values allV
      learners bases basis cap realized
  refine ⟨seeds,member,F,built,⟨?_,?_,?_⟩,targets⟩
  · intro d hd a v label _
    exact input d hd a v label
  · intro d hd e he a b v u dl el _ _
    exact Subsingleton.elim (α := V) v u
  · exact FiniteContinuationSingleton.checks T participants allP values allV learners bases basis
      table B stable (anchors participants values F) F

/-- Completeness covers every finite supplied value list, including the empty
and singleton cases, with the original protected learner set unchanged. -/
theorem complete
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B) :
    CompleteOn T table B participants values learners bases := by
  classical
  by_cases distinct : ∃ v u : V, v ≠ u
  · obtain ⟨v,u,different⟩ := distinct
    exact complete_two_values T table B participants allP values allV learners bases basis stable v u different
  · letI : Subsingleton V := ⟨fun v u => Classical.byContradiction (fun different => distinct ⟨v,u,different⟩)⟩
    exact complete_singleton T table B participants allP values allV learners bases basis stable

theorem select_complete
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B) {cap : Nat}
    (realized : RealizableOn T (Environment B T (fromTable table) 0) learners cap) :
    (ChangingExposureOptimumSearch.select participants values learners bases table B cap).isSome = true :=
  (ChangingExposureOptimumSearch.select_spec T participants allP values allV learners bases basis
    table B stable cap).mpr
    (complete T table B participants allP values allV learners bases basis stable cap realized)

/-- info: 'ModalDistribution.LowerBound.ChangingExposureOptimumComplete.complete_two_values'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms complete_two_values

/-- info: 'ModalDistribution.LowerBound.ChangingExposureOptimumComplete.complete'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms complete

end ModalDistribution.LowerBound.ChangingExposureOptimumComplete
