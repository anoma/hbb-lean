import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationChecks
import ModalDistribution.LowerBound.SeedCompiler.SeedReadyExecutable

/-! # Executable initial tests for the continuation kernel

The evaluator ranges over the finite representative table, live-participant
lists, exact seed tuples, protected learners, and the supplied value list.
Every antecedent is checked by the original finite exposure environment,
literal tuple equality, or finite list membership. The consequent is the
computed greatest-fixed-point guard. No protocol or semantic-support oracle
is an input to this computation.
-/

namespace ModalDistribution.LowerBound.FiniteContinuationChecks.Executable

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable rowCheck environmentCheck environmentCheck_spec)
open ExposureSeedFiniteTest (liveLists)
open ExposureSeedFiniteTest.Executable (worldDecidableEq quorumCheck quorumCheck_spec)
open SeedReady.Executable (labelCheck labelCheck_spec)
open FiniteFrontierExtension FiniteContinuationGuard FiniteContinuationKernel
open FiniteContinuationRepresentatives
open scoped Formula PreHistory

variable {P V : Type} [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) := worldDecidableEq

def nonemptyCheck (H : Hist P V) : Bool := decide (H.val.toList ≠ [])

omit [DecidableEq P] [DecidableEq V] in
theorem nonemptyCheck_spec (H : Hist P V) :
    nonemptyCheck H = true ↔ ∃ w, w ∈ H.val := by
  rw [nonemptyCheck,decide_eq_true_eq]
  constructor
  · intro nonempty
    obtain ⟨w,member⟩ := List.exists_mem_of_ne_nil H.val.toList nonempty
    exact ⟨w,mem_toList.mp member⟩
  · rintro ⟨w,member⟩ empty
    have listed := mem_toList.mpr member
    rw [empty] at listed
    cases listed

def cascadeCheck (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (A F : Hist P V) : Bool :=
  (reps participants A).all fun H => (liveLists participants).all fun live =>
    F.val.toList.attach.all fun entry =>
      let C := coneHist F entry.val (mem_toList.mp entry.property)
      let G := unionHist H C
      decide (nonemptyCheck H = true → ∀ a ∈ values, ∀ v ∈ values, ∀ b ∈ learners,
        labelCheck entry.val ⟨.deliverSlow,[a,v]⟩ = true →
        environmentCheck participants values bases table B G = true →
        (∀ p ∈ live, HubFast.Executable.sequentialCheck p G.val = true) →
        (∀ w ∈ C.val.toList, w.place ∈ live → w ∈ H.val.toList) →
        (∀ p ∈ participants, rowCheck table p G.val a b = true) →
        quorumCheck bases live b = true →
        kernelCheck participants values learners bases table B A F
          (atHistory participants A (normalized A H live) b v) = true)

def happyCheck (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (A F : Hist P V) : Bool :=
  (reps participants A).all fun H => (liveLists participants).all fun live =>
    decide (nonemptyCheck H = true → ∀ b ∈ learners, ∀ v ∈ values,
      environmentCheck participants values bases table B H = true →
      (∀ p ∈ live, HubFast.Executable.sequentialCheck p H.val = true) →
      quorumCheck bases live b = true →
      (∀ w ∈ H.val.toList, ∀ u ∈ values, labelCheck w ⟨.propose,[u]⟩ = true → u = v) →
      kernelCheck participants values learners bases table B A F
        (atHistory participants A (normalized A H live) b v) = true)

def checksCheck (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (A F : Hist P V) : Bool :=
  cascadeCheck participants values learners bases table B A F &&
    happyCheck participants values learners bases table B A F

variable [Nonempty P]

/-- The executable tests are exactly the finite semantic obligations, with
the full original budgets and protected learner list unchanged. -/
theorem checksCheck_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (A F : Hist P V) :
    checksCheck participants values learners bases table B A F = true ↔
      Checks T table B participants values learners bases A F := by
  simp only [checksCheck,Bool.and_eq_true,cascadeCheck,happyCheck,
    List.all_eq_true,decide_eq_true_eq,nonemptyCheck_spec,labelCheck_spec]
  constructor
  · rintro ⟨cascade,happy⟩
    constructor
    · intro H member live listed nonempty d hd a v label b learner C valid sequential visible edge quorum
      have item := cascade H member live listed ⟨d,mem_toList.mpr hd⟩ (List.mem_attach _ _)
        nonempty a (allV a) v (allV v) b learner label
      apply item
      · exact (environmentCheck_spec T participants allP values allV bases basis table B stable
          (PaddedEcho.run T (fromTable table) ∅ (unionHist H C)) rfl (PaddedEcho.run_corr ..)).mpr valid
      · exact fun p hp => (HubFast.Executable.sequentialCheck_spec p _).mpr (sequential p hp)
      · exact fun w hw hp => mem_toList.mpr (visible w (mem_toList.mp hw) hp)
      · exact fun p _ => edge p
      · exact (quorumCheck_spec T bases basis live b).mpr quorum
    · intro H member live listed nonempty b learner v valid sequential quorum unique
      have item := happy H member live listed nonempty b learner v (allV v)
      apply item
      · exact (environmentCheck_spec T participants allP values allV bases basis table B stable
          (PaddedEcho.run T (fromTable table) ∅ H) rfl (PaddedEcho.run_corr ..)).mpr valid
      · exact fun p hp => (HubFast.Executable.sequentialCheck_spec p _).mpr (sequential p hp)
      · exact (quorumCheck_spec T bases basis live b).mpr quorum
      · exact fun w hw u _ label => unique w (mem_toList.mp hw) u label
  · intro checks
    constructor
    · intro H member live listed entry _ nonempty a _ v _ b learner label valid sequential visible edge quorum
      have admitted := (environmentCheck_spec T participants allP values allV bases basis table B stable
        (PaddedEcho.run T (fromTable table) ∅ _) rfl (PaddedEcho.run_corr ..)).mp valid
      apply checks.cascade H member live listed nonempty entry.val (mem_toList.mp entry.property)
        a v label b learner admitted
      · exact fun p hp => (HubFast.Executable.sequentialCheck_spec p _).mp (sequential p hp)
      · exact fun w hw hp => mem_toList.mp (visible w (mem_toList.mpr hw) hp)
      · exact fun p => edge p (allP p)
      · exact (quorumCheck_spec T bases basis live b).mp quorum
    · intro H member live listed nonempty b learner v _ valid sequential quorum unique
      have admitted := (environmentCheck_spec T participants allP values allV bases basis table B stable
        (PaddedEcho.run T (fromTable table) ∅ H) rfl (PaddedEcho.run_corr ..)).mp valid
      apply checks.happy H member live listed nonempty b learner v admitted
      · exact fun p hp => (HubFast.Executable.sequentialCheck_spec p _).mp (sequential p hp)
      · exact (quorumCheck_spec T bases basis live b).mp quorum
      · exact fun w hw u label => unique w (mem_toList.mpr hw) u (allV u) label

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationChecks.Executable.checksCheck_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checksCheck_spec

end ModalDistribution.LowerBound.FiniteContinuationChecks.Executable
