import ModalDistribution.LowerBound.ExposureCorrelation.ExposureProfileEnvironment

/-! # Finite environment data without a finite payload type

An accepted-profile list is an executable description of the exact original
environment. Its specification quantifies over every learner and its budget;
it does not discard constraints imposed by unprotected learner identifiers.
Constructing the list from arbitrary semantic input is not claimed computable.
-/

namespace ModalDistribution.LowerBound.FiniteEnvironmentCertificate

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureProfileEnvironment

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]

abbrev Hist (P V : Type) := History P (signature V).EventType

/-- Each listed Boolean function is a finite participant bit vector. -/
structure Data (P : Type) where
  admitted : List (P → Bool)

def Data.Spec (data : Data P) (participants : List P)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat) : Prop :=
  ∀ profile : P → Bool,
    (∃ listed ∈ data.admitted, ∀ p, listed p = profile p) ↔
      Environment B T κ 0 (PaddedEcho.run T κ ∅ (canonical participants profile))

def Data.check (data : Data P) (participants : List P) (H : Hist P V) : Bool :=
  data.admitted.any fun profile =>
    participants.all fun p => profile p == HubFast.Executable.sequentialCheck p H.val

theorem check_spec (data : Data P) (participants : List P) (allP : ∀ p, p ∈ participants)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (specified : data.Spec participants T κ B)
    (M : Model (signature V) P) (topology : M.learner = T)
    (correlation : corrOf (symbols 0).toBase M = κ) :
    data.check participants M.history = true ↔ Environment B T κ 0 M := by
  let profile : P → Bool := fun p => HubFast.Executable.sequentialCheck p M.history.val
  have same : ∀ p, isSequential p M.history.val ↔ profile p = true :=
    fun p => (HubFast.Executable.sequentialCheck_spec p M.history.val).symm
  have canonicalSpec := canonical_environment_iff exposure stable participants allP profile
    topology correlation same
  rw [canonicalSpec, ← specified profile]
  simp only [Data.check, List.any_eq_true, List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨listed, member, equal⟩
    exact ⟨listed, member, fun p => equal p (allP p)⟩
  · rintro ⟨listed, member, equal⟩
    exact ⟨listed, member, fun p _ => equal p⟩

/-- The exact finite table exists for every stable exposure instance, even
when the joint learner/payload type is infinite. Its computation requires
effective input determining the full original environment. -/
noncomputable def ofInstance (participants : List P)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat) : Data P := by
  classical
  exact ⟨(profiles participants).filter fun profile =>
    decide (Environment B T κ 0 (PaddedEcho.run T κ ∅ (canonical participants profile)))⟩

omit [DecidableEq V] in
theorem ofInstance_spec (participants : List P) (allP : ∀ p, p ∈ participants)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat) :
    (ofInstance participants T κ B).Spec participants T κ B := by
  classical
  intro profile
  constructor
  · rintro ⟨listed, member, equal⟩
    have same : listed = profile := funext equal
    subst listed
    exact of_decide_eq_true (List.mem_filter.mp member).2
  · intro valid
    refine ⟨profile, ?_, fun _ => rfl⟩
    exact List.mem_filter.mpr ⟨profiles_complete participants allP profile, decide_eq_true valid⟩

omit [DecidableEq V] in
theorem ofInstance_length (participants : List P)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat) :
    (ofInstance participants T κ B).admitted.length ≤ 2 ^ participants.length := by
  classical
  calc
    (ofInstance participants T κ B).admitted.length ≤ (profiles participants).length :=
      List.length_filter_le ..
    _ = 2 ^ participants.length := profiles_length participants

/-- info: 'ModalDistribution.LowerBound.FiniteEnvironmentCertificate.check_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_spec

end ModalDistribution.LowerBound.FiniteEnvironmentCertificate
