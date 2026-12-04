import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerFastCompiler
import ModalDistribution.LowerBound.PayloadCutoff.PayloadSeedTransport

/-! # Transporting accepted finite seeds through factored syntax bijections

Compile the original normalized accepted seed once. Then conjugate that
protocol by a list permutation, a critical-label-fixing event permutation,
and a payload-slot permutation. The final seed obtains its finite continuation
parameters on its own initial anchors. No equality of transition graphs is
assumed, and learner identifiers are never permuted.
-/

namespace ModalDistribution.LowerBound.FiniteSeedAcceptanceTransport

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable table_exposure)
open ChangingExposureParameters (Parameters)
open ExposureSeedProjection (SeedPermissions)
open scoped PreHistory

variable {P V : Type}

abbrev Hist (P V : Type) := History P (signature V).EventType
abbrev W (P V : Type) := World P (signature V).EventType

def world (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V) (w : W P V) : W P V :=
  SelectiveEventAutomorphism.world (PayloadEventAutomorphism.iso payload)
    (SeedNormalizationTransport.world f e w)

def MemberImage (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V) (F G : Hist P V) : Prop :=
  ∀ w, w ∈ G.val ↔ ∃ u ∈ F.val, w = world f e payload u

def intermediate (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (F : Hist P V) : Hist P V :=
  EventLabelAutomorphism.map e (HistoryListAutomorphism.map f F)

theorem intermediate_image (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (F : Hist P V) :
    SeedNormalizationTransport.MemberImage f e F (intermediate f e F) := by
  intro w
  constructor
  · intro member
    obtain ⟨t,old,rfl⟩ := (EventLabelAutomorphism.mem_iff e
      (HistoryListAutomorphism.forward f F.val) w).mp member
    obtain ⟨u,prior,rfl⟩ := (HistoryListAutomorphism.mem_iff f F.val t).mp old
    exact ⟨u,prior,rfl⟩
  · rintro ⟨u,member,rfl⟩
    exact EventLabelAutomorphism.mem_map e (HistoryListAutomorphism.mem_map f member)

theorem payload_image (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V)
    {F G : Hist P V} (image : MemberImage f e payload F G) :
    PayloadSeedTransport.MemberImage payload (intermediate f e F) G := by
  intro w
  constructor
  · intro member
    obtain ⟨u,old,equal⟩ := (image w).mp member
    exact ⟨SeedNormalizationTransport.world f e u,(intermediate_image f e F _).mpr ⟨u,old,rfl⟩,equal⟩
  · rintro ⟨t,member,equal⟩
    obtain ⟨u,old,rfl⟩ := (intermediate_image f e F t).mp member
    exact (image w).mpr ⟨u,old,equal⟩

theorem seed_target (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V)
    {F G : Hist P V} (image : MemberImage f e payload F G)
    {T : Topology (signature V) P} {cap : Nat} {target : TopologyDepth.Synthesis.Target T}
    (witness : SeedReady.SeedTarget F cap target) :
    SeedReady.SeedTarget G cap (PayloadSeedTransport.target payload target) :=
  PayloadSeedTransport.seed_target payload (payload_image f e payload image)
    (SeedNormalizationTransport.seedTarget f e (intermediate_image f e F) witness)

theorem full_input (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V)
    {F G : Hist P V} (image : MemberImage f e payload F G)
    (input : SeedReady.SeedInput F) : SeedReady.SeedInput G := by
  have middle := SeedNormalizationTransport.seedInput f e (intermediate_image f e F) input
  let κ : Correlation (signature V) P := fun _ _ _ _ => True
  have after := PayloadSeedTransport.seed_input payload (payload_image f e payload image) κ Set.univ
    (fun d member a v label _ => middle d member a v label)
  intro d member a v label
  exact after d member a v label ⟨a,trivial,fun _ => trivial⟩

variable [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (W P V) := ExposureSeedFiniteTest.Executable.worldDecidableEq

/-- Exact parameter transport from any normalized accepted finite seed.
The continuation compiler supplies the source protocol needed by the
payload covariance theorem; the target keeps the original environment. -/
theorem parameters (f : HistoryListAutomorphism.ListIso (W P V))
    (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V)
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (F G : Hist P V) (image : MemberImage f e payload F G)
    (normal : GuardedLearnerFast.Compiler.NormalizedSeed F)
    (accepted : Parameters T table B participants values learners bases F) :
    Parameters T table B participants values learners bases G := by
  let h := GuardedLearnerFast.Compiler.assumptions F T participants allP values allV learners bases basis
    table B stable normal accepted
  let Proto := GuardedLearnerFast.protocol h
  let Next := SeedNormalizationTransport.protocol f e Proto
  let H := intermediate f e F
  have source : SeedPermissions Proto T (fromTable table) F :=
    GuardedLearnerFast.protocol_preserves_seed h
  have transformed : SeedPermissions Next T (fromTable table) H :=
    SeedNormalizationTransport.seedPermissions f e Proto T (fromTable table)
      (table_exposure table) (intermediate_image f e F) source
  have environment : Next.env = Environment B T (fromTable table) 0 :=
    SeedNormalizationTransport.environment_eq f e Proto T (fromTable table) B (table_exposure table) stable rfl
  have correct : HBB4.Local.CorrectOn Next (fun a => a ∈ learners) :=
    SeedNormalizationTransport.correctOn f e Proto _ (GuardedLearnerFast.protocol_correct h accepted.2.1)
  have hidden : Next.HidingCompletion :=
    SeedNormalizationTransport.hiding_completion f e Proto (GuardedLearnerFast.protocol_hiding h)
  have input : HonestExposureProvenance.SeedInput (fromTable table) H (fun a => a ∈ learners) :=
    ChangingExposureParameters.seedInput_of_image f e (intermediate_image f e F) accepted.1
  exact PayloadSeedTransport.parameters_of_protocol payload Next T participants allP values allV learners
    bases basis table B stable environment correct hidden H G (payload_image f e payload image) transformed input

/-- info: 'ModalDistribution.LowerBound.FiniteSeedAcceptanceTransport.parameters' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parameters

end ModalDistribution.LowerBound.FiniteSeedAcceptanceTransport
