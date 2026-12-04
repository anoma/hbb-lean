import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationGuard

/-! # Finite initial obligations for the continuation guard

Every representative history is built from exact anchors and null tuples.
The tests require the normalized guard whenever a hidden early decision or
an available single-valued proposal can force a protected learner to deliver.
Matching finite states transfer the tests to arbitrary protocol histories.
-/

namespace ModalDistribution.LowerBound.FiniteContinuationChecks

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable table_exposure)
open ExposureSeedFiniteTest (liveLists)
open ExposureSeedFiniteTest.Executable (worldDecidableEq)
open FiniteFrontierExtension FiniteContinuationGuard FiniteContinuationRepresentatives
open FiniteContinuationReachability
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) := worldDecidableEq

abbrev Hist (P V : Type) := History P (signature V).EventType

structure Checks (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (values learners : List V) (bases : V → List (List P))
    (A F : Hist P V) : Prop where
  cascade : ∀ H ∈ reps participants A, ∀ live ∈ liveLists participants,
    (∃ w, w ∈ H.val) → ∀ d (hd : d ∈ F.val) a v,
    d.event = .some ⟨.deliverSlow,[a,v]⟩ → ∀ b ∈ learners,
    let C := coneHist F d hd
    Environment B T (fromTable table) 0 (PaddedEcho.run T (fromTable table) ∅ (unionHist H C)) →
    (∀ p ∈ live, isSequential p (unionHist H C).val) →
    (∀ w ∈ C.val, w.place ∈ live → w ∈ H.val) →
    (∀ p, fromTable table p (unionHist H C).val a b) →
    (∃ Q ∈ (T b).quorums, ∀ p ∈ Q, p ∈ live) →
    Guard participants values learners bases table B A F (normalized A H live) b v
  happy : ∀ H ∈ reps participants A, ∀ live ∈ liveLists participants,
    (∃ w, w ∈ H.val) → ∀ b ∈ learners, ∀ v,
    Environment B T (fromTable table) 0 (PaddedEcho.run T (fromTable table) ∅ H) →
    (∀ p ∈ live, isSequential p H.val) →
    (∃ Q ∈ (T b).quorums, ∀ p ∈ Q, p ∈ live) →
    (∀ w ∈ H.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → u = v) →
    Guard participants values learners bases table B A F (normalized A H live) b v

variable {T : Topology (signature V) P} {table : Table P V} {B : V → Nat}
variable {participants : List P} {values learners : List V} {bases : V → List (List P)}
variable {A F H : Hist P V}

omit [Nonempty P] in
theorem representative_nonnull_anchor {R : Hist P V} (member : R ∈ reps participants A)
    {w : World P (signature V).EventType} (inside : w ∈ R.val)
    {label : (signature V).EventType} (proper : w.event = .some label) : w ∈ A.val := by
  have generated := FiniteContinuationReachability.representatives_null participants A emptyHist member
  rcases generated.2 w inside (fun impossible => mem_emptyHist w impossible) with anchor | null
  · exact anchor
  · cases null.symm.trans proper

/-- The finite cascade tests retain the exact hypothetical seed cone and its
visibility condition; no correlation edge is inferred across a changed row. -/
theorem Checks.cascade_of_history
    (allP : ∀ p, p ∈ participants) (stable : LocalEnvStable T (fromTable table) B)
    (within : F.val ⊆ A.val) (checks : Checks T table B participants values learners bases A F)
    (initial : InitialAnchors A emptyHist H) (nonempty : ∃ w, w ∈ H.val)
    (live : List P) (listed : live ∈ liveLists participants)
    {d : World P (signature V).EventType} (hd : d ∈ F.val) {a b v : V}
    (label : d.event = .some ⟨.deliverSlow,[a,v]⟩) (member : b ∈ learners)
    (valid : Environment B T (fromTable table) 0
      (PaddedEcho.run T (fromTable table) ∅ (unionHist H (coneHist F d hd))))
    (sequential : ∀ p ∈ live, isSequential p (unionHist H (coneHist F d hd)).val)
    (visible : ∀ w ∈ (coneHist F d hd).val, w.place ∈ live → w ∈ H.val)
    (edge : ∀ p, fromTable table p (unionHist H (coneHist F d hd)).val a b)
    (quorum : ∃ Q ∈ (T b).quorums, ∀ p ∈ Q, p ∈ live) :
    Guard participants values learners bases table B A F (normalized A H live) b v := by
  obtain ⟨R,found⟩ := lookup_complete participants allP A H initial
  have represented := (lookup_sound participants A found).1
  have same := lookup_same_state participants allP A H found
  have nonemptyR : ∃ w, w ∈ R.val := by
    obtain ⟨w,hw⟩ := nonempty
    obtain ⟨z,hz,_⟩ := same.types.forward w hw
    exact ⟨z,hz⟩
  have coneWithin : (coneHist F d hd).val ⊆ A.val := by
    intro w hw
    rcases mem_coneHist.mp hw with rfl | before
    · exact within _ hd
    · exact within w (F.time_subset hd w before)
  have validR := (FiniteContinuationSemantics.graft_environment_iff (table_exposure table)
    stable same.summary coneWithin).mp valid
  have seqR : ∀ p ∈ live, isSequential p (unionHist R (coneHist F d hd)).val :=
    fun p hp => (FiniteSeedSummary.sequential_union_iff same.summary coneWithin p).mp (sequential p hp)
  have visibleR : ∀ w ∈ (coneHist F d hd).val, w.place ∈ live → w ∈ R.val :=
    fun w hw hp => (same.summary.member w (coneWithin w hw)).mp (visible w hw hp)
  have edgeR : ∀ p, fromTable table p (unionHist R (coneHist F d hd)).val a b := by
    intro p
    rw [← FiniteContinuationSemantics.graft_correlation_eq (table_exposure table) same.summary coneWithin p]
    exact edge p
  have guarded := checks.cascade R represented live listed nonemptyR d hd a v label b member
    validR seqR visibleR edgeR quorum
  exact guarded.congr allP (same.normalized nonempty).symm

/-- Null/anchor representatives retain every anchor proposal of an arbitrary
history. Erasing all other labels cannot introduce a second proposal value. -/
theorem Checks.happy_of_history
    (allP : ∀ p, p ∈ participants) (stable : LocalEnvStable T (fromTable table) B)
    (checks : Checks T table B participants values learners bases A F)
    (initial : InitialAnchors A emptyHist H) (nonempty : ∃ w, w ∈ H.val)
    (live : List P) (listed : live ∈ liveLists participants) {b v : V}
    (member : b ∈ learners)
    (valid : Environment B T (fromTable table) 0 (PaddedEcho.run T (fromTable table) ∅ H))
    (sequential : ∀ p ∈ live, isSequential p H.val)
    (quorum : ∃ Q ∈ (T b).quorums, ∀ p ∈ Q, p ∈ live)
    (unique : ∀ w ∈ H.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → u = v) :
    Guard participants values learners bases table B A F (normalized A H live) b v := by
  obtain ⟨R,found⟩ := lookup_complete participants allP A H initial
  have represented := (lookup_sound participants A found).1
  have same := lookup_same_state participants allP A H found
  have nonemptyR : ∃ w, w ∈ R.val := by
    obtain ⟨w,hw⟩ := nonempty
    obtain ⟨z,hz,_⟩ := same.types.forward w hw
    exact ⟨z,hz⟩
  have validR := (FiniteContinuationSemantics.environment_iff (table_exposure table) stable same.summary).mp valid
  have seqR : ∀ p ∈ live, isSequential p R.val :=
    fun p hp => (same.summary.sequential p).mp (sequential p hp)
  have uniqueR : ∀ w ∈ R.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → u = v := by
    intro w hw u label
    have anchor := representative_nonnull_anchor represented hw label
    exact unique w ((same.summary.member w anchor).mpr hw) u label
  have guarded := checks.happy R represented live listed nonemptyR b member v validR seqR quorum uniqueR
  exact guarded.congr allP (same.normalized nonempty).symm

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationChecks.Checks.cascade_of_history' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Checks.cascade_of_history

end ModalDistribution.LowerBound.FiniteContinuationChecks
