import ModalDistribution.LowerBound.ExposureOptimum.HonestExposureProvenance
import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationChecksExecutable
import ModalDistribution.LowerBound.ContinuationKernel.InitialContinuationAnchors
import ModalDistribution.LowerBound.SeedCompiler.SeedClassScopedParameters

/-! # Finite seed parameters for changing exposure rows

Proposal provenance is required only for seed learners related at the empty
history to a protected learner. Early agreement uses the original correlation
on the exact pair of seed cones. Continuation obligations use the finite
greatest-fixed-point guard and anchors consisting of the seed plus every
initial free null or proper proposal.
-/

namespace ModalDistribution.LowerBound.ChangingExposureParameters

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable rowCheck)
open HonestExposureProvenance (EmptyRelated SeedInput)
open SeedReady.Executable (labelCheck labelCheck_spec proposedCheck proposedCheck_spec)
open SeedClass.Executable (originalAgreementCheck originalAgreementCheck_spec)
open InitialContinuationAnchors (anchors)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

abbrev Hist (P V : Type) := History P (signature V).EventType

def emptyRelatedCheck (participants : List P) (table : Table P V) (a b : V) : Bool :=
  participants.all fun p => rowCheck table p emptyHist.val a b

omit [Nonempty P] in
theorem emptyRelatedCheck_spec (participants : List P) (allP : ∀ p, p ∈ participants)
    (table : Table P V) (a b : V) :
    emptyRelatedCheck participants table a b = true ↔ EmptyRelated (fromTable table) a b := by
  simp only [emptyRelatedCheck,List.all_eq_true,EmptyRelated]
  exact ⟨fun checked p => checked p (allP p),fun related p _ => related p⟩

def seedInputCheck (F : Hist P V) (participants : List P) (values learners : List V)
    (table : Table P V) : Bool :=
  decide (∀ d ∈ F.val.toList, ∀ a ∈ values, ∀ v ∈ values,
    labelCheck d ⟨.deliverSlow,[a,v]⟩ = true →
    (∃ b ∈ learners, emptyRelatedCheck participants table a b = true) →
    proposedCheck d.time v = true)

omit [Nonempty P] in
theorem seedInputCheck_spec (F : Hist P V)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (table : Table P V) :
    seedInputCheck F participants values learners table = true ↔
      SeedInput (fromTable table) F (fun b => b ∈ learners) := by
  simp only [seedInputCheck,decide_eq_true_eq,mem_toList,labelCheck_spec,
    emptyRelatedCheck_spec participants allP,proposedCheck_spec,SeedInput]
  exact ⟨fun test d hd a v => test d hd a (allV a) v (allV v),
    fun input d hd a _ v _ => input d hd a v⟩

def Parameters (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (values learners : List V) (bases : V → List (List P))
    (F : Hist P V) : Prop :=
  SeedInput (fromTable table) F (fun b => b ∈ learners) ∧
    SeedClass.OriginalSeedAgreement F T (fromTable table) B ∧
    FiniteContinuationChecks.Checks T table B participants values learners bases
      (anchors participants values F) F

def parametersCheck (F : Hist P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) : Bool :=
  seedInputCheck F participants values learners table &&
    (originalAgreementCheck F participants values bases table B &&
      FiniteContinuationChecks.Executable.checksCheck participants values learners bases table B
        (anchors participants values F) F)

theorem parametersCheck_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (F : Hist P V) :
    parametersCheck F participants values learners bases table B = true ↔
      Parameters T table B participants values learners bases F := by
  simp only [parametersCheck,Bool.and_eq_true,
    seedInputCheck_spec F participants allP values allV learners table,
    originalAgreementCheck_spec T participants allP values allV bases basis table B stable,
    FiniteContinuationChecks.Executable.checksCheck_spec T participants allP values allV learners
      bases basis table B stable,Parameters]

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
/-- The global syntax bijections fix both proper proposal and proper slow
labels; empty-history relevance refers to the unchanged learner relation. -/
theorem seedInput_of_image
    (f : HistoryListAutomorphism.ListIso (World P (signature V).EventType))
    (e : EventLabelAutomorphism.Iso V) {F G : Hist P V}
    (image : SeedNormalizationTransport.MemberImage f e F G)
    {κ : Correlation (signature V) P} {learners : Set V}
    (input : SeedInput κ F learners) : SeedInput κ G learners := by
  intro d hd a v label relevant
  obtain ⟨u,hu,rfl⟩ := (image d).mp hd
  obtain ⟨s,sd,sl⟩ := input u hu a v
    ((SeedNormalizationTransport.critical_label f e u ⟨.deliverSlow,[a,v]⟩ trivial).mp label) relevant
  exact ⟨SeedNormalizationTransport.world f e s,
    (SeedNormalizationTransport.past_member f e u _).mpr ⟨s,sd,rfl⟩,
    (SeedNormalizationTransport.critical_label f e s ⟨.propose,[v]⟩ trivial).mpr sl⟩

/-- info: 'ModalDistribution.LowerBound.ChangingExposureParameters.parametersCheck_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parametersCheck_spec

end ModalDistribution.LowerBound.ChangingExposureParameters
