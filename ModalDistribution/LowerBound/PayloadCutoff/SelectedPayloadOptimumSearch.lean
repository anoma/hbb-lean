import ModalDistribution.LowerBound.PayloadCutoff.SelectedPayloadSeeds
import ModalDistribution.LowerBound.ExposureOptimum.ChangingExposureOptimumComplete
import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerFastCompiler

/-! # Executable finite search for selected payload depth witnesses

Only the target enumeration and its number of root assignments use the
selected payload list. The syntax alphabet, provenance test, agreement test,
continuation kernel and compiled protocol use every ambient value.
-/

namespace ModalDistribution.LowerBound.SelectedPayloadOptimumSearch

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable table_exposure)
open ChangingExposureParameters (Parameters parametersCheck parametersCheck_spec)
open SeedHistoryFinite
open SeedTargetEnumeration (enumerate target)
open TopologyDepth.Synthesis (Target Within)
open InitialContinuationAnchors (anchors)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (W P V) := ExposureSeedFiniteTest.Executable.worldDecidableEq

def targetsCheck (participants : List P) (values learners payloads : List V)
    (bases : V → List (List P)) (F : H P V) (cap : Nat) : Bool :=
  (enumerate participants payloads learners bases).all
    (SeedTargetEnumeration.seedTargetCheck participants values F cap)

theorem targetsCheck_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners payloads : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases) (F : H P V) (cap : Nat) :
    targetsCheck participants values learners payloads bases F cap = true ↔
      ∀ x : Target T, x.learner ∈ learners → x.value ∈ payloads → SeedReady.SeedTarget F cap x := by
  rw [targetsCheck,List.all_eq_true]
  constructor
  · intro check x learner value
    obtain ⟨k,listed,matching⟩ := UnarySeedFamilies.complete_at T bases basis participants allP
      payloads learners x learner value
    have eligible := SeedTargetEnumeration.enumerate_eligible T bases basis participants payloads learners listed
    have found := (SeedTargetEnumeration.seedTargetCheck_spec participants allP values allV F T
      cap k eligible).mp (check k listed)
    rwa [SeedTargetEnumeration.target_eq matching eligible] at found
  · intro all k listed
    have eligible := SeedTargetEnumeration.enumerate_eligible T bases basis participants payloads learners listed
    apply (SeedTargetEnumeration.seedTargetCheck_spec participants allP values allV F T cap k eligible).mpr
    exact all (target T k eligible)
      (SeedTargetEnumeration.enumerate_learner participants payloads learners bases listed)
      (SelectedPayloadSeeds.enumerate_payload participants payloads learners bases listed)

def assignments (participants : List P) (values learners payloads : List V)
    (bases : V → List (List P)) (cap : Nat) : List (List (W P V)) :=
  boundedAssignments participants values (enumerate participants payloads learners bases).length cap

def accept (participants : List P) (values learners payloads : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (cap : Nat) (seeds : List (W P V)) : Bool :=
  match build seeds with
  | none => false
  | some F => parametersCheck F participants values learners bases table B &&
      targetsCheck participants values learners payloads bases F cap

def Accepted (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (values learners payloads : List V) (bases : V → List (List P))
    (cap : Nat) (seeds : List (W P V)) : Prop :=
  ∃ F, build seeds = some F ∧ Parameters T table B participants values learners bases F ∧
    ∀ x : Target T, x.learner ∈ learners → x.value ∈ payloads → SeedReady.SeedTarget F cap x

theorem accept_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners payloads : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (cap : Nat) (seeds : List (W P V)) :
    accept participants values learners payloads bases table B cap seeds = true ↔
      Accepted T table B participants values learners payloads bases cap seeds := by
  cases built : build seeds with
  | none =>
    constructor
    · intro passed
      simp only [accept,built,Bool.false_eq_true] at passed
    · rintro ⟨F,hF,_⟩
      rw [built] at hF
      cases hF
  | some F =>
    simp only [accept,built,Bool.and_eq_true,
      parametersCheck_spec T participants allP values allV learners bases basis table B stable,
      targetsCheck_spec T participants allP values allV learners payloads bases basis F cap]
    constructor
    · rintro ⟨parameters,targets⟩
      exact ⟨F,built,parameters,targets⟩
    · rintro ⟨G,eq,parameters,targets⟩
      have same : F = G := Option.some.inj (built.symm.trans eq)
      subst G
      exact ⟨parameters,targets⟩

def select (participants : List P) (values learners payloads : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (cap : Nat) :
    Option (List (W P V)) :=
  (assignments participants values learners payloads bases cap).find?
    (accept participants values learners payloads bases table B cap)

theorem select_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners payloads : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B) (cap : Nat) :
    (select participants values learners payloads bases table B cap).isSome = true ↔
      ∃ seeds ∈ assignments participants values learners payloads bases cap,
        Accepted T table B participants values learners payloads bases cap seeds := by
  simp only [select,List.find?_isSome,
    accept_spec T participants allP values allV learners payloads bases basis table B stable]

theorem select_sound (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners payloads : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    {cap : Nat} {seeds : List (W P V)}
    (selected : select participants values learners payloads bases table B cap = some seeds) :
    seeds ∈ assignments participants values learners payloads bases cap ∧
      Accepted T table B participants values learners payloads bases cap seeds :=
  ⟨List.mem_of_find?_eq_some selected,
    (accept_spec T participants allP values allV learners payloads bases basis table B stable cap seeds).mp
      (List.find?_some selected)⟩

theorem complete_two_values
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners payloads : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B) (v u : V) (different : v ≠ u) {cap : Nat}
    (realized : SelectedPayloadDepth.RealizableOn T (Environment B T (fromTable table) 0)
      learners payloads cap) :
    ∃ seeds ∈ assignments participants values learners payloads bases cap,
      Accepted T table B participants values learners payloads bases cap seeds := by
  obtain ⟨Proto,correct,hidden,environment,_,targets⟩ := realized
  obtain ⟨seeds,count,formed,honest,depth,F,built,permissions,input,serves⟩ :=
    SelectedPayloadSeeds.select_targets Proto T table B participants allP payloads learners bases basis
      correct stable environment v u different cap targets
  obtain ⟨f,labels,fixed,candidates⟩ :=
    SeedHistoryFinite.normalized_assignments participants allP values allV seeds cap formed honest depth
  let e : EventLabelAutomorphism.Iso V := ⟨labels,fixed⟩
  let normalized := seeds.map (SeedNormalizationTransport.world f e)
  have normalizedFormed : ∀ d ∈ normalized, isHereditarilyTransitive d.time := by
    intro d member
    obtain ⟨s,old,rfl⟩ := List.mem_map.mp member
    exact SeedNormalizationTransport.hereditary f e s (formed s old)
  obtain ⟨G,builtG⟩ := SeedHistoryFinite.build_complete normalized normalizedFormed
  have image : SeedNormalizationTransport.MemberImage f e F G :=
    SeedNormalizationTransport.image_of_covers f e
      (SeedHistoryFinite.build_sound built).1 (SeedHistoryFinite.build_sound builtG).1
  let Next := SeedNormalizationTransport.protocol f e Proto
  have nextCorrect : HBB4.Local.CorrectOn Next (fun a => a ∈ learners) :=
    SeedNormalizationTransport.correctOn f e Proto _ correct
  have nextHidden : Next.HidingCompletion := SeedNormalizationTransport.hiding_completion f e Proto hidden
  have nextEnvironment : Next.env = Environment B T (fromTable table) 0 :=
    SeedNormalizationTransport.environment_eq f e Proto T (fromTable table) B (table_exposure table) stable environment
  have nextSeed : ExposureSeedProjection.SeedPermissions Next T (fromTable table) G :=
    SeedNormalizationTransport.seedPermissions f e Proto T (fromTable table) (table_exposure table) image permissions
  refine ⟨normalized,?_,G,builtG,?_,?_⟩
  · change normalized ∈ boundedAssignments participants values
      (enumerate participants payloads learners bases).length cap
    change normalized ∈ boundedAssignments participants values seeds.length cap at candidates
    rwa [count] at candidates
  · exact ⟨ChangingExposureParameters.seedInput_of_image f e image input,
      SeedClass.originalSeedAgreement_of_extension Next T (fromTable table) B
        nextCorrect.1 nextEnvironment G nextSeed,
      FiniteContinuationChecks.checks_of_protocol Next T participants allP values allV learners bases basis
        table B stable (anchors participants values G) G
        (InitialContinuationAnchors.seed_subset participants values G)
        (InitialContinuationAnchors.permissions Next T (fromTable table) participants values G nextSeed)
        nextEnvironment nextCorrect nextHidden⟩
  · intro x learner value
    exact SeedNormalizationTransport.seedTarget f e image (serves x learner value)

theorem accepted_compiled (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners payloads : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    {cap : Nat} {seeds : List (W P V)}
    (listed : seeds ∈ assignments participants values learners payloads bases cap)
    (accepted : Accepted T table B participants values learners payloads bases cap seeds) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧ Proto.HidingCompletion ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees Proto (fun a => a ∈ learners) ∧
      Proto.env = Environment B T (fromTable table) 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ x : Target T, x.learner ∈ learners → x.value ∈ payloads →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within cap x M := by
  obtain ⟨F,built,parameters,targets⟩ := accepted
  have normal := GuardedLearnerFast.Compiler.normalized_of_assignment listed built
  let h := GuardedLearnerFast.Compiler.assumptions F T participants allP values allV learners bases basis
    table B stable normal parameters
  exact ⟨GuardedLearnerFast.protocol h,GuardedLearnerFast.protocol_correct h parameters.2.1,
    GuardedLearnerFast.protocol_hiding h,GuardedLearnerFast.protocol_fastGuarantees h,rfl,
    fun _ fair => fair.1,fun x learner value =>
      GuardedLearnerFast.seed_target_attained h nonempty (targets x learner value)⟩

theorem accepted_realizable (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners payloads : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    {cap : Nat} {seeds : List (W P V)}
    (listed : seeds ∈ assignments participants values learners payloads bases cap)
    (accepted : Accepted T table B participants values learners payloads bases cap seeds) :
    SelectedPayloadDepth.RealizableOn T (Environment B T (fromTable table) 0) learners payloads cap := by
  obtain ⟨Proto,correct,hidden,_,environment,network,targets⟩ :=
    accepted_compiled T participants allP values allV learners payloads bases basis table B stable nonempty
      listed accepted
  exact ⟨Proto,correct,hidden,environment,network,targets⟩

theorem select_iff_realizable (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners payloads : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (v u : V) (different : v ≠ u) (cap : Nat) :
    (select participants values learners payloads bases table B cap).isSome = true ↔
      SelectedPayloadDepth.RealizableOn T (Environment B T (fromTable table) 0) learners payloads cap := by
  rw [select_spec T participants allP values allV learners payloads bases basis table B stable cap]
  exact ⟨fun ⟨_,listed,accepted⟩ => accepted_realizable T participants allP values allV learners payloads
      bases basis table B stable nonempty listed accepted,
    complete_two_values T table B participants allP values allV learners payloads bases basis stable v u different⟩

/-- info: 'ModalDistribution.LowerBound.SelectedPayloadOptimumSearch.select_iff_realizable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms select_iff_realizable

end ModalDistribution.LowerBound.SelectedPayloadOptimumSearch
