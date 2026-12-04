import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationChecks
import ModalDistribution.LowerBound.ContinuationKernel.ExposureContinuationHappy
import ModalDistribution.LowerBound.ContinuationKernel.ExposureContinuationHidden

/-! # Every original correct hiding protocol passes the finite guard tests

Representatives use only permitted anchors and free nulls. Original Happy and
hiding Cascade completion produce supported canonical states; the greatest
finite safety kernel retains every supported state. Thus the finite acceptance
conditions are necessary without assuming any particular continuation rules.
-/

namespace ModalDistribution.LowerBound.FiniteContinuationChecks

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable table_exposure)
open ExposureSeedProjection ExposureContinuationSupport
open FiniteContinuationRepresentatives FiniteContinuationKernel
open ExposureSeedFiniteTest.Executable (worldDecidableEq)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) := worldDecidableEq

theorem checks_of_protocol
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (A F : History P (signature V).EventType) (within : F.val ⊆ A.val)
    (permissions : SeedPermissions Proto T (fromTable table) A)
    (environment : Proto.env = Environment B T (fromTable table) 0)
    (correct : HBB4.Local.CorrectOn Proto (fun b => b ∈ learners))
    (hide : Proto.HidingCompletion) : Checks T table B participants values learners bases A F := by
  have source (H : History P (signature V).EventType) (member : H ∈ reps participants A) :
      PaddedEcho.run T (fromTable table) ∅ H ∈ Proto.executions :=
    generated_execution Proto T (fromTable table) A permissions H
      (fun w hw label proper => Or.inl (representative_nonnull_anchor member hw proper)) ∅
  constructor
  · intro H represented live _ nonempty d hd a v label b member
    dsimp only
    intro valid sequential visible edge quorum
    have coneWithin : (coneHist F d hd).val ⊆ A.val := by
      intro w hw
      rcases mem_coneHist.mp hw with rfl | before
      · exact within _ hd
      · exact within w (F.time_subset hd w before)
    have supported := hidden_supported Proto T (fromTable table) B (fun b => b ∈ learners)
      correct hide environment (table_exposure table) stable A H (coneHist F d hd) live
      permissions (source H represented) nonempty coneWithin valid sequential visible member edge quorum
      ⟨d,mem_coneHist.mpr (Or.inl rfl),label⟩
    exact supported_check Proto T participants allP values allV learners bases basis table B stable
      A F within permissions environment correct
      (normalized_initial (reps_initial participants A represented) nonempty live) supported
  · intro H represented live _ nonempty b member v valid sequential quorum unique
    have supported := happy_supported_optional (table_exposure table) stable permissions environment
      correct (source H represented) valid nonempty live sequential member quorum unique
    exact supported_check Proto T participants allP values allV learners bases basis table B stable
      A F within permissions environment correct
      (normalized_initial (reps_initial participants A represented) nonempty live) supported

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationChecks.checks_of_protocol' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checks_of_protocol

end ModalDistribution.LowerBound.FiniteContinuationChecks
