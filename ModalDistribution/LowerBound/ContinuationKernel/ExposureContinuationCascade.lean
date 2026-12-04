import ModalDistribution.LowerBound.ContinuationKernel.ExposureContinuationSupport

/-! # Normalized Cascade closure of original-protocol support

This theorem uses the original ordinary completion contract. The final
parallel null layer has the canonical two-layer state proved in
`FiniteFrontierNormalization`, so its already-performed delivery witnesses
the required successor support without an unbounded-state choice.
-/

namespace ModalDistribution.LowerBound.ExposureContinuationSupport

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open FiniteFrontierExtension ExposureSeedProjection
open ObservationClosure (tick layer twice)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

theorem Supported.cascade
    {Proto : Protocol (signature V) P (symbols 0).toBase}
    {A H : Hist P V} {T : Topology (signature V) P} {κ : Correlation (signature V) P}
    {B : V → Nat} {learners : Set V} {a b v : V}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (permissions : SeedPermissions Proto T κ A)
    (environment : Proto.env = Environment B T κ 0)
    (correct : HBB4.Local.CorrectOn Proto learners)
    (supported : Supported Proto A T κ B H a v) (nonempty : ∃ w, w ∈ H.val)
    (ps : List P) (sequential : ∀ p ∈ ps, isSequential p H.val)
    (member : b ∈ learners) (correlated : ∀ p, κ p H.val a b)
    (quorum : ∃ Q ∈ (T b).quorums, ∀ p ∈ Q, p ∈ ps) :
    Supported Proto A T κ B (normalized A H ps) b v := by
  obtain ⟨J,same,execution,valid,delivery⟩ := supported
  have nonemptyJ : ∃ w, w ∈ J.val := by
    obtain ⟨w,hw⟩ := nonempty
    obtain ⟨z,hz,_⟩ := same.types.forward w hw
    exact ⟨z,hz⟩
  let G := rebase A J
  let S := layer G ps
  have rebaseState : SameState A J G := SameState.of_members A J G
    (fun w => (rebase_members A J w).symm)
  have seqJS (p : P) : isSequential p J.val ↔ isSequential p S.val :=
    (rebaseState.summary.sequential p).trans ObservationClosure.sequential_layer_iff.symm
  have first : NullExtension A J S := rebase_null_extension A J ps
  have executionS : PaddedEcho.run T κ ∅ S ∈ Proto.executions :=
    null_extension_execution Proto T κ A permissions execution first
  have validS : Environment B T κ 0 (PaddedEcho.run T κ ∅ S) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid rfl
      (PaddedEcho.run_corr ..) (fun p => (seqJS p).mp)
  have seqS : ∀ p ∈ ps, isSequential p S.val :=
    fun p live => (seqJS p).mp ((same.summary.sequential p).mp (sequential p live))
  obtain ⟨N,runN,fairN,envN,_,_,marks,subN,newOnly,sameSeq⟩ :=
    OrdinaryCompletionProfiles.fair_completion Proto executionS (environment.symm ▸ validS)
      (fun p => p ∈ ps) seqS
  have validN : Environment B T κ 0 N := environment ▸ envN
  have corrN : ∀ p, Correlated N (symbols 0).correlationSymb (finalWorld N p) a b := by
    intro p
    change corrOf (symbols 0).toBase N p N.history.val a b
    rw [validN.2.2]
    have profiles (q : P) : isSequential q H.val ↔ isSequential q N.history.val :=
      (same.summary.sequential q).trans ((seqJS q).trans (sameSeq q))
    rw [← exposure p H.val N.history.val profiles]
    exact correlated p
  have quorumN : ∃ Q ∈ (N.learner b).quorums,
      ∀ p ∈ Q, IsLive (symbols 0).toBase N p N.history.val := by
    obtain ⟨Q,hQ,live⟩ := quorum
    refine ⟨Q,validN.2.1.symm ▸ hQ,?_⟩
    exact fun p hp => (marks p N.history.val).mpr (live p hp)
  have sourceN : Occurs N ((symbols 0).toBase.deliver a v) :=
    delivery_mono (fun w hw => subN w (first.1 w hw)) delivery
  have delivers := correct.2.2 N runN envN fairN a b v member corrN quorumN sourceN
  have deliveryB : Occurs N ((symbols 0).toBase.deliver b v) := by
    obtain ⟨Q,hQ,live⟩ := quorum
    obtain ⟨p,hp,_⟩ := (T b).pairwiseInter hQ hQ
    obtain ⟨d,hd,_,label⟩ := delivers p ((marks p N.history.val).mpr (live p hp))
    exact ⟨d,hd,label⟩
  let L := layer N.history ps
  have finalExtension : NullExtension A N.history L := layer_null_extension A N.history ps
  have runNcanonical : PaddedEcho.run T κ ∅ N.history ∈ Proto.executions :=
    canonical_execution Proto T κ runN validN.2.1 validN.2.2
  have validL : Environment B T κ 0 (PaddedEcho.run T κ ∅ L) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable validN rfl
      (PaddedEcho.run_corr ..) (fun _ => ObservationClosure.sequential_layer)
  have fresh : ∀ p ∈ ps, tick G p ∉ A.val := fun p _ => rebase_fresh A J nonemptyJ p
  have normalizedN : SameState A (normalized A J ps) L :=
    normalize_continuation fresh subN (fun w hw absent => (newOnly w hw absent).1)
      (fun p live => Proto.fair_sequential N fairN p ((marks p N.history.val).mpr live))
  refine ⟨L,(same.normalized nonempty).trans normalizedN,
    null_extension_execution Proto T κ A permissions runNcanonical finalExtension,validL,?_⟩
  exact delivery_mono finalExtension.1 deliveryB

/-- info: 'ModalDistribution.LowerBound.ExposureContinuationSupport.Supported.cascade' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Supported.cascade

end ModalDistribution.LowerBound.ExposureContinuationSupport
