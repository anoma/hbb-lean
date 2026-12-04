import ModalDistribution.LowerBound.ContinuationKernel.SeedCausalExtension

/-! # Original exposure semantics under causal seed projections

Only sequentiality increases. Original environment validity and admitted
correlation edges therefore persist, including for any fixed retained seed
cone. The projection introduces no proper tuple outside the retained seed.
-/

namespace ModalDistribution.LowerBound.SeedCausalProjection

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open FiniteFrontierExtension (normalized rebase rebase_members)
open ExposureSeedProjection (SeedPermissions Generated)
open scoped PreHistory

variable {P V : Type}

theorem normalized_sequential {E : Type} (A H : History P E) (live : List P) (p : P) :
    isSequential p (normalized A H live).val ↔ isSequential p H.val := by
  rw [normalized,ObservationClosure.sequential_twice_iff]
  constructor
  · exact fun seq => isSequential_of_events_in
      (fun w hw _ => (rebase_members A H w).mpr hw) seq
  · exact fun seq => isSequential_of_events_in
      (fun w hw _ => (rebase_members A H w).mp hw) seq

theorem Projection.generated {F H J : History P (signature V).EventType} (proj : Projection F H J) :
    Generated F J :=
  fun _ member _ label => Or.inl (proj.proper_fixed member label).1

theorem Projection.proposal_values {F H J : History P (signature V).EventType}
    (proj : Projection F H J) (values : Set V)
    (allowed : ∀ w ∈ H.val, ∀ v, w.event = .some ⟨.propose,[v]⟩ → v ∈ values) :
    ∀ w ∈ J.val, ∀ v, w.event = .some ⟨.propose,[v]⟩ → v ∈ values :=
  fun w member v label => allowed w (proj.proper_fixed member label).2 v label

theorem Projection.retained_visible {F H J : History P (signature V).EventType}
    (proj : Projection F H J) {w : World P (signature V).EventType}
    (retained : w ∈ F.val) (visible : w ∈ H.val) : w ∈ J.val :=
  (proj.members w).mpr ⟨w,visible,(proj.fixed w retained).symm⟩

variable [Nonempty P]

theorem Projection.execution {F H J : History P (signature V).EventType} (proj : Projection F H J)
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (permissions : SeedPermissions Proto T κ F) (Live : Set P) :
    PaddedEcho.run T κ Live J ∈ Proto.executions :=
  ExposureSeedProjection.generated_execution Proto T κ F permissions J proj.generated Live

theorem Projection.environment {F H J : History P (signature V).EventType} (proj : Projection F H J)
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (valid : Environment B T κ 0 (PaddedEcho.run T κ ∅ H)) :
    Environment B T κ 0 (PaddedEcho.run T κ ∅ J) :=
  ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid rfl
    (PaddedEcho.run_corr ..) (fun _ => proj.sequential)

theorem Projection.correlation {F H J : History P (signature V).EventType} (proj : Projection F H J)
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (valid : Environment B T κ 0 (PaddedEcho.run T κ ∅ H))
    (p q : P) {a b : V} (edge : κ p H.val a b) : κ q J.val a b :=
  ExposureProfileOrder.correlation_of_sequential_mono exposure stable participants allP
    valid (fun _ => proj.sequential) p q edge

theorem Projection.graft_environment {F H J : History P (signature V).EventType}
    (proj : Projection F H J)
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (D : History P (signature V).EventType) (within : D.val ⊆ F.val)
    (valid : Environment B T κ 0 (PaddedEcho.run T κ ∅ (unionHist H D))) :
    Environment B T κ 0 (PaddedEcho.run T κ ∅ (unionHist J D)) :=
  ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid rfl
    (PaddedEcho.run_corr ..) (fun _ => proj.graft_sequential D within)

theorem Projection.graft_correlation {F H J : History P (signature V).EventType}
    (proj : Projection F H J)
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (D : History P (signature V).EventType) (within : D.val ⊆ F.val)
    (valid : Environment B T κ 0 (PaddedEcho.run T κ ∅ (unionHist H D)))
    (p q : P) {a b : V} (edge : κ p (unionHist H D).val a b) : κ q (unionHist J D).val a b :=
  ExposureProfileOrder.correlation_of_sequential_mono exposure stable participants allP
    valid (fun _ => proj.graft_sequential D within) p q edge

/-- info: 'ModalDistribution.LowerBound.SeedCausalProjection.Projection.graft_correlation' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Projection.graft_correlation

end ModalDistribution.LowerBound.SeedCausalProjection
