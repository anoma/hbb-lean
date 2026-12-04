import ModalDistribution.LowerBound.ExposureOptimum.ProtectedDeliverySanitizer
import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerFastCompiler
import ModalDistribution.LowerBound.ExposureOptimum.ChangingExposureOptimumComplete
import ModalDistribution.LowerBound.ExposureOptimum.InactiveLearnerSeeds
import ModalDistribution.LowerBound.SeedSearch.SeedProtectedOptimumBounds

/-! # Removing foreign payloads from honest target seed cones

First retain only protected learners whose initial self-correlation holds.
Compile the resulting finite seed and erase all other proper slow deliveries
by the checked label swap. Re-extraction then gives proposal provenance for
every proper slow tuple. Direct depth-two seeds restore the initially
unrelated protected learners. The original cap and environment are preserved.
-/

namespace ModalDistribution.LowerBound.UnarySeedSanitization

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable table_exposure)
open HonestExposureProvenance (EmptyRelated)
open ChangingExposureParameters (Parameters emptyRelatedCheck emptyRelatedCheck_spec)
open InitialContinuationAnchors (anchors)
open SeedProtectedOptimum (RealizableOn)
open TopologyDepth.Synthesis (Target Within)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

abbrev Hist (P V : Type) := History P (signature V).EventType

def active (participants : List P) (table : Table P V) (learners : List V) : List V :=
  learners.filter fun a => emptyRelatedCheck participants table a a

def inactive (participants : List P) (table : Table P V) (learners : List V) : List V :=
  learners.filter fun a => !(emptyRelatedCheck participants table a a)

omit [Nonempty P] in
theorem mem_active (participants : List P) (allP : ∀ p, p ∈ participants)
    (table : Table P V) (learners : List V) (a : V) :
    a ∈ active participants table learners ↔
      a ∈ learners ∧ EmptyRelated (fromTable table) a a := by
  simp only [active,List.mem_filter,emptyRelatedCheck_spec participants allP]

omit [Nonempty P] in
theorem mem_inactive (participants : List P) (allP : ∀ p, p ∈ participants)
    (table : Table P V) (learners : List V) (a : V) :
    a ∈ inactive participants table learners ↔
      a ∈ learners ∧ ¬ EmptyRelated (fromTable table) a a := by
  simp only [inactive,List.mem_filter]
  have spec := emptyRelatedCheck_spec participants allP table a a
  apply and_congr_right
  intro _
  constructor
  · intro no related
    rw [spec.mpr related] at no
    cases no
  · intro no
    cases flag : emptyRelatedCheck participants table a a with
    | false => rfl
    | true => exact (no (spec.mp flag)).elim

/-- A finite seed for the initially active protected learners, with no
proper slow tuple outside that list and full proposal provenance. -/
theorem active_seed
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (v₀ v₁ : V) (different : v₀ ≠ v₁) {cap : Nat}
    (realized : RealizableOn T (Environment B T (fromTable table) 0) learners cap) :
    ∃ F : Hist P V,
      GuardedLearnerFast.Compiler.NormalizedSeed F ∧
      Parameters T table B participants values (active participants table learners) bases F ∧
      SeedReady.SeedInput F ∧
      (∀ d ∈ F.val, ∀ a v, d.event = .some ⟨.deliverSlow,[a,v]⟩ →
        a ∈ active participants table learners ∧ EmptyRelated (fromTable table) a a) ∧
      ∀ x : Target T, x.learner ∈ active participants table learners → SeedReady.SeedTarget F cap x := by
  let kept := active participants table learners
  have restricted : RealizableOn T (Environment B T (fromTable table) 0) kept cap :=
    SeedProtectedOptimum.realizableOn_mono T _ kept learners
      (fun a member => ((mem_active participants allP table learners a).mp member).1) realized
  obtain ⟨roots,listed,F₀,built,parameters,targets⟩ :=
    ChangingExposureOptimumComplete.complete T table B participants allP values allV kept bases basis
      stable cap restricted
  have normal : GuardedLearnerFast.Compiler.NormalizedSeed F₀ :=
    GuardedLearnerFast.Compiler.normalized_of_assignment listed built
  let h := GuardedLearnerFast.Compiler.assumptions F₀ T participants allP values allV kept bases basis
    table B stable normal parameters
  let keep : V → Bool := fun a => decide (a ∈ kept)
  let Next := ProtectedDeliverySanitizer.protocol keep
    ((GuardedLearnerFast.Compiler.config F₀ T participants values allV kept bases table B).ceiling+2)
    (GuardedLearnerFast.protocol h)
  obtain ⟨correct,hidden,environment,_,nextTargets,only⟩ :=
    ProtectedDeliverySanitizer.compiled h parameters.2.1 nonempty keep
      (fun a yes => (show a ∈ kept from of_decide_eq_true yes))
      (fun x yes => targets x (of_decide_eq_true yes))
  have nextCorrect : HBB4.Local.CorrectOn Next (fun a => a ∈ kept) := by
    simp only [keep,decide_eq_true_eq] at correct; exact correct
  have sourceTargets : ∀ x : Target T, x.learner ∈ kept →
      ∃ M ∈ Next.executions, Next.env M ∧ Next.fair M ∧ Within cap x M :=
    fun x member => nextTargets x (decide_eq_true member)
  obtain ⟨seeds,_,formed,honest,depth,F,builtF,permissions,input,serves⟩ :=
    ChangingExposureWitnessExtraction.select_all_targets Next T (fromTable table) B participants allP
      values allV kept bases basis nextCorrect (table_exposure table) stable environment
      v₀ v₁ different cap sourceTargets
  have onlyActive : ∀ d ∈ F.val, ∀ a v, d.event = .some ⟨.deliverSlow,[a,v]⟩ →
      a ∈ kept ∧ EmptyRelated (fromTable table) a a := by
    intro d member a v label
    obtain ⟨M,execution,_,_,present⟩ := permissions d member ⟨.deliverSlow,[a,v]⟩ label
    have retained : a ∈ kept := of_decide_eq_true (only M execution d present a v label)
    exact ⟨retained,((mem_active participants allP table learners a).mp retained).2⟩
  have fullInput : SeedReady.SeedInput F := by
    intro d member a v label
    have retained := onlyActive d member a v label
    exact input d member a v label ⟨a,retained.1,retained.2⟩
  obtain ⟨f,labels,fixed,candidates⟩ :=
    SeedHistoryFinite.normalized_assignments participants allP values allV seeds cap formed honest depth
  let e : EventLabelAutomorphism.Iso V := ⟨labels,fixed⟩
  let normalized := seeds.map (SeedNormalizationTransport.world f e)
  have normalizedFormed : ∀ d ∈ normalized, isHereditarilyTransitive d.time := by
    intro d member
    obtain ⟨w,listed,rfl⟩ := List.mem_map.mp member
    exact SeedNormalizationTransport.hereditary f e w (formed w listed)
  obtain ⟨G,builtG⟩ := SeedHistoryFinite.build_complete normalized normalizedFormed
  have image : SeedNormalizationTransport.MemberImage f e F G :=
    SeedNormalizationTransport.image_of_covers f e
      (SeedHistoryFinite.build_sound builtF).1 (SeedHistoryFinite.build_sound builtG).1
  let Last := SeedNormalizationTransport.protocol f e Next
  have lastCorrect : HBB4.Local.CorrectOn Last (fun a => a ∈ kept) :=
    SeedNormalizationTransport.correctOn f e Next _ nextCorrect
  have lastHidden : Last.HidingCompletion :=
    SeedNormalizationTransport.hiding_completion f e Next hidden
  have lastEnvironment : Last.env = Environment B T (fromTable table) 0 :=
    SeedNormalizationTransport.environment_eq f e Next T (fromTable table) B
      (table_exposure table) stable environment
  have lastPermissions : ExposureSeedProjection.SeedPermissions Last T (fromTable table) G :=
    SeedNormalizationTransport.seedPermissions f e Next T (fromTable table)
      (table_exposure table) image permissions
  refine ⟨G,GuardedLearnerFast.Compiler.normalized_of_assignment candidates builtG,
    ⟨ChangingExposureParameters.seedInput_of_image f e image input,?_,?_⟩,
    SeedNormalizationTransport.seedInput f e image fullInput,?_,?_⟩
  · exact SeedClass.originalSeedAgreement_of_extension Last T (fromTable table) B
      lastCorrect.1 lastEnvironment G lastPermissions
  · exact FiniteContinuationChecks.checks_of_protocol Last T participants allP values allV kept
      bases basis table B stable (anchors participants values G) G
      (InitialContinuationAnchors.seed_subset participants values G)
      (InitialContinuationAnchors.permissions Last T (fromTable table) participants values G lastPermissions)
      lastEnvironment lastCorrect lastHidden
  · intro d member a v label
    obtain ⟨w,old,rfl⟩ := (image d).mp member
    exact onlyActive w old a v
      ((SeedNormalizationTransport.critical_label f e w ⟨.deliverSlow,[a,v]⟩ trivial).mp label)
  · intro x member
    exact SeedNormalizationTransport.seedTarget f e image (serves x member)

/-- Restore every original protected target while preserving the same cap.
Every proper slow tuple in the result has its own proposed payload in its
strict past, including the direct seeds for initially unrelated learners. -/
theorem full_seed
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (v₀ v₁ : V) (different : v₀ ≠ v₁) {cap : Nat}
    (realized : RealizableOn T (Environment B T (fromTable table) 0) learners cap) :
    ∃ F : Hist P V, GuardedLearnerFast.Compiler.NormalizedSeed F ∧
      Parameters T table B participants values learners bases F ∧
      SeedReady.SeedInput F ∧
      (∀ d ∈ F.val, ∀ a v, d.event = .some ⟨.deliverSlow,[a,v]⟩ → a ∈ learners) ∧
      ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget F cap x := by
  obtain ⟨F,normal,parameters,input,only,targets⟩ :=
    active_seed T table B participants allP values allV learners bases basis stable nonempty
      v₀ v₁ different realized
  let inactive := UnarySeedSanitization.inactive participants table learners
  let G := unionHist F (InactiveLearnerSeeds.seed participants values inactive)
  have parametersG : Parameters T table B participants values learners bases G :=
    InactiveLearnerSeeds.parameters T table B participants allP values allV
      (active participants table learners) learners inactive bases basis stable
      (fun a member self => (mem_active participants allP table learners a).mpr ⟨member,self⟩)
      (fun a member => ((mem_inactive participants allP table learners a).mp member).2)
      F only parameters
  refine ⟨G,?_,parametersG,?_,?_,?_⟩
  · intro d member
    rcases mem_unionHist.mp member with old | direct
    · exact normal d old
    · obtain ⟨p,_,q,_,a,_,v,_,equal | equal⟩ :=
        (InactiveLearnerSeeds.mem_seed participants values inactive d).mp direct
      all_goals subst d; exact Or.inl trivial
  · intro d member a v label
    rcases mem_unionHist.mp member with old | direct
    · exact input d old a v label
    · exact (InactiveLearnerSeeds.slow participants values inactive direct label).2
  · intro d member a v label
    rcases mem_unionHist.mp member with old | direct
    · exact ((mem_active participants allP table learners a).mp (only d old a v label).1).1
    · exact ((mem_inactive participants allP table learners a).mp
        (InactiveLearnerSeeds.slow participants values inactive direct label).1).1
  · intro x member
    by_cases self : EmptyRelated (fromTable table) x.learner x.learner
    · obtain ⟨d,present,witness⟩ := targets x
        ((mem_active participants allP table learners x.learner).mpr ⟨member,self⟩)
      exact ⟨d,mem_unionHist.mpr (Or.inl present),witness⟩
    · have two : 2 ≤ cap := SeedProtectedOptimum.lower_two T _ learners realized ⟨x,member⟩
      obtain ⟨d,present,witness⟩ := InactiveLearnerSeeds.target T participants allP values allV inactive x
        ((mem_inactive participants allP table learners x.learner).mpr ⟨member,self⟩) cap two
      exact ⟨d,mem_unionHist.mpr (Or.inr present),witness⟩

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
/-- Full seed provenance rules out a foreign proper slow payload in a
target cone having exactly one proper proposal tuple. -/
theorem slow_payload_of_unique {F : Hist P V} (input : SeedReady.SeedInput F)
    {d : World P (signature V).EventType} (member : d ∈ F.val) {v : V}
    (unique : ∃ s ∈ d.time, s.event = .some ⟨.propose,[v]⟩ ∧
      ∀ w ∈ cone d, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → w = s)
    {t : World P (signature V).EventType} (before : t ∈ cone d) {a u : V}
    (label : t.event = .some ⟨.deliverSlow,[a,u]⟩) : u = v := by
  have tF : t ∈ F.val := (mem_cone.mp before).elim (fun equal => equal ▸ member) (F.time_subset member t)
  obtain ⟨p,prior,proposal⟩ := input t tF a u label
  have formed : isHereditarilyTransitive d.time := F.time_hered member
  have pCone : p ∈ cone d := by
    rcases mem_cone.mp before with rfl | priorT
    · exact mem_cone.mpr (Or.inr prior)
    · exact mem_cone.mpr (Or.inr (formed.trans t.time (History.happensBefore_of_mem priorT) p prior))
  obtain ⟨s,_,source,one⟩ := unique
  have equal := one p pCone u proposal
  subst p
  have hs := congrArg Signature.Event.args (MaybeEvent.some.inj (proposal.symm.trans source))
  simp at hs
  exact hs

/-- info: 'ModalDistribution.LowerBound.UnarySeedSanitization.full_seed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms full_seed

end ModalDistribution.LowerBound.UnarySeedSanitization
