import ModalDistribution.LowerBound.ExposureCorrelation.FiniteEnvironmentCertificate
import ModalDistribution.LowerBound.ConstantTotal.DepthThreeClassification

/-! An executable complete environment table for one shared quorum system. -/

namespace ModalDistribution.LowerBound.ConstantTotalEnvironmentCertificate

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open DepthTwoClassification (T)
open DepthTwoClassification.Executable (Basis)
open HBB4.HeterogeneousRecovery.Concrete (Environment)
open ExposureProfileEnvironment
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P]

def profileCheck (bases : List (List P)) (profile : P → Bool) : Bool :=
  bases.all fun Q => bases.all fun R => Q.any fun p => decide (p ∈ R) && profile p

omit [Nonempty P] in
theorem profileCheck_spec (bases : List (List P)) (profile : P → Bool) :
    profileCheck bases profile = true ↔
      ∀ Q ∈ bases, ∀ R ∈ bases, ∃ p ∈ Q, p ∈ R ∧ profile p = true := by
  simp only [profileCheck,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,
    decide_eq_true_eq]

/-- The table depends only on participant and quorum lists. No enumeration
of payloads or unprotected learner identifiers is used. -/
def data (participants : List P) (bases : List (List P)) : FiniteEnvironmentCertificate.Data P :=
  ⟨(profiles participants).filter (profileCheck bases)⟩

theorem canonical_spec (L : Semifilter P) (participants : List P)
    (allP : ∀ p, p ∈ participants) (bases : List (List P)) (basis : Basis L bases)
    (B : V → Nat) (anchor : V) (profile : P → Bool) :
    profileCheck bases profile = true ↔
      Environment B (T L) κTop 0
        (PaddedEcho.run (T L) κTop ∅ (canonical participants profile)) := by
  rw [profileCheck_spec]
  constructor
  · intro hits
    rw [ConstantTotalOptimum.environment_eq_zero (T L) κTop B (fun _ _ _ _ => trivial)]
    apply DepthTwoClassification.standard_of_hits (S := fun p => profile p = true)
    · intro U hu W hw
      obtain ⟨Q,hq,subQ⟩ := basis.covers U hu
      obtain ⟨R,hr,subR⟩ := basis.covers W hw
      obtain ⟨p,pq,pr,good⟩ := hits Q hq R hr
      exact ⟨p,good,subQ p pq,subR p pr⟩
    · rfl
    · exact PaddedEcho.run_corr ..
    · intro p hp
      exact (canonical_sequential participants allP profile p).mpr hp
  · intro valid Q hq R hr
    have uniform : QuorumBasis (T (V := V) L) (fun _ => bases) :=
      ⟨fun _ Q hQ => basis.sound Q hQ,fun _ Q hQ => basis.covers Q hQ⟩
    have clauses := (initial_environment_iff (T L) (fun _ => bases) uniform κTop B
      (canonical participants profile) (canonical_initial participants profile)).mp valid
    obtain ⟨p,pq,pr,seq⟩ := clauses.2.1.2.2 (Classical.ofNonempty : P)
      anchor anchor trivial Q hq R hr
    exact ⟨p,pq,pr,(canonical_sequential participants allP profile p).mp seq⟩

theorem data_spec (L : Semifilter P) (participants : List P)
    (allP : ∀ p, p ∈ participants) (bases : List (List P)) (basis : Basis L bases)
    (B : V → Nat) (anchor : V) :
    (data participants bases).Spec participants (T L) κTop B := by
  intro profile
  rw [← canonical_spec L participants allP bases basis B anchor profile]
  constructor
  · rintro ⟨listed,member,equal⟩
    have same : listed = profile := funext equal
    subst listed
    exact (List.mem_filter.mp member).2
  · intro valid
    exact ⟨profile,List.mem_filter.mpr ⟨profiles_complete participants allP profile,valid⟩,
      fun _ => rfl⟩

omit [Nonempty P] in
theorem data_length (participants : List P) (bases : List (List P)) :
    (data participants bases).admitted.length ≤ 2 ^ participants.length := by
  calc
    (data participants bases).admitted.length ≤ (profiles participants).length := List.length_filter_le ..
    _ = 2 ^ participants.length := profiles_length participants

/-- info: 'ModalDistribution.LowerBound.ConstantTotalEnvironmentCertificate.data_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms data_spec

end ModalDistribution.LowerBound.ConstantTotalEnvironmentCertificate
