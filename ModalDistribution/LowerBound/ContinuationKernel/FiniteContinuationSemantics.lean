import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationState
import ModalDistribution.LowerBound.ContinuationKernel.ExposureSeedSafety

/-! # Original exposure semantics depend only on the finite continuation state

The environment, correlation and every fixed-seed graft test are unchanged
between histories with equal summaries. The reference anchor history may be
larger than the original delivery seed history. This permits initial free
proposals and nulls to be added as anchors without changing the safety test.
-/

namespace ModalDistribution.LowerBound.FiniteContinuationSemantics

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open FiniteSeedSummary ExposureSeedSafety
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

abbrev H (P V : Type) := History P (signature V).EventType

theorem environment_iff {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    {A J K : H P V} (same : SameSummary A J K) :
    Environment B T κ 0 (PaddedEcho.run T κ ∅ J) ↔
      Environment B T κ 0 (PaddedEcho.run T κ ∅ K) :=
  ExposureProfileEnvironment.environment_iff_same_sequential exposure stable rfl
    (PaddedEcho.run_corr ..) rfl (PaddedEcho.run_corr ..) same.sequential

omit [Nonempty P] in
theorem correlation_eq {κ : Correlation (signature V) P} (exposure : ExposureBased κ)
    {A J K : H P V} (same : SameSummary A J K) (p : P) : κ p J.val = κ p K.val :=
  exposure p J.val K.val same.sequential

theorem graft_environment_iff {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    {A J K C : H P V} (same : SameSummary A J K) (within : C.val ⊆ A.val) :
    Environment B T κ 0 (PaddedEcho.run T κ ∅ (unionHist J C)) ↔
      Environment B T κ 0 (PaddedEcho.run T κ ∅ (unionHist K C)) :=
  ExposureProfileEnvironment.environment_iff_same_sequential exposure stable rfl
    (PaddedEcho.run_corr ..) rfl (PaddedEcho.run_corr ..)
    (sequential_union_iff same within)

omit [Nonempty P] in
theorem graft_correlation_eq {κ : Correlation (signature V) P} (exposure : ExposureBased κ)
    {A J K C : H P V} (same : SameSummary A J K) (within : C.val ⊆ A.val) (p : P) :
    κ p (unionHist J C).val = κ p (unionHist K C).val :=
  exposure p _ _ (sequential_union_iff same within)

theorem graft_edge_iff {T : Topology (signature V) P} {κ : Correlation (signature V) P}
    (exposure : ExposureBased κ) {A J K C : H P V}
    (same : SameSummary A J K) (within : C.val ⊆ A.val) (a b : V) :
    (∀ p, Correlated (PaddedEcho.run T κ ∅ (unionHist J C)) (symbols 0).correlationSymb
      (finalWorld (PaddedEcho.run T κ ∅ (unionHist J C)) p) a b) ↔
    (∀ p, Correlated (PaddedEcho.run T κ ∅ (unionHist K C)) (symbols 0).correlationSymb
      (finalWorld (PaddedEcho.run T κ ∅ (unionHist K C)) p) a b) := by
  apply forall_congr'
  intro p
  change corrOf (symbols 0).toBase (PaddedEcho.run T κ ∅ (unionHist J C)) p
    (unionHist J C).val a b ↔
    corrOf (symbols 0).toBase (PaddedEcho.run T κ ∅ (unionHist K C)) p
      (unionHist K C).val a b
  rw [PaddedEcho.run_corr,PaddedEcho.run_corr,graft_correlation_eq exposure same within p]

/-- The original seed safety test is invariant even when the finite-state
anchors also name additional non-delivery worlds. -/
theorem safe_iff {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    {A F J K : H P V} (same : SameSummary A J K) (within : F.val ⊆ A.val) (a v : V) :
    Safe F J T κ B a v ↔ Safe F K T κ B a v := by
  have coneWithin (d) (hd : d ∈ F.val) : (coneHist F d hd).val ⊆ A.val := by
    intro w hw
    rcases mem_coneHist.mp hw with rfl | before
    · exact within _ hd
    · exact within w (F.time_subset hd w before)
  constructor
  · intro safe d hd b u label
    dsimp only
    intro valid edge
    exact safe d hd b u label
      ((graft_environment_iff exposure stable same (coneWithin d hd)).mpr valid)
      ((graft_edge_iff exposure same (coneWithin d hd) a b).mpr edge)
  · intro safe d hd b u label
    dsimp only
    intro valid edge
    exact safe d hd b u label
      ((graft_environment_iff exposure stable same (coneWithin d hd)).mp valid)
      ((graft_edge_iff exposure same (coneWithin d hd) a b).mp edge)

variable [DecidableEq P] [DecidableEq (World P (signature V).EventType)]

theorem safe_of_summary_eq {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    {A F J K : H P V}
    (same : FiniteContinuationState.summary participants A J =
      FiniteContinuationState.summary participants A K)
    (within : F.val ⊆ A.val) (a v : V) :
    Safe F J T κ B a v ↔ Safe F K T κ B a v :=
  safe_iff exposure stable
    ((FiniteContinuationState.summary_eq_iff participants allP A J K).mp same).summary within a v

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationSemantics.safe_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms safe_iff

end ModalDistribution.LowerBound.FiniteContinuationSemantics
