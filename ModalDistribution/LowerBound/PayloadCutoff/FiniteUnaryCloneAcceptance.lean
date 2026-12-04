import ModalDistribution.LowerBound.PayloadCutoff.FiniteUnaryCopies
import ModalDistribution.LowerBound.PayloadCutoff.FiniteUnaryPairLabels
import ModalDistribution.LowerBound.PayloadCutoff.FiniteUnaryPairAlignment
import ModalDistribution.LowerBound.SyntaxTransport.FiniteSeedPairDiagram

/-! # Acceptance of pairs of finite unary copies

The auxiliary and predecessor-list equality pattern of two copies realizes
the accepted prototype pair by one global syntax bijection. The payload
permutation changes payload positions only; all learner identifiers and the
original exposure environment are retained.
-/

namespace ModalDistribution.LowerBound.FiniteUnaryCloneAcceptance

open BudgetDepth.Rounds (signature)
open FiniteUnaryDiagram FiniteUnaryDiagramIso FiniteUnarySharedCore
open FiniteUnaryCopies FiniteUnaryPairLabels
open FiniteUnaryPairAlignment
open UnarySeedCommonCore (intersection sharedLists)
open FiniteUnaryFreshCopy (commonLabels)
open scoped PreHistory

variable {P V : Type} [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (W P V) := ExposureSeedFiniteTest.Executable.worldDecidableEq
local instance : DecidableEq (Label V) := labelDecidableEq
local instance : DecidableEq (PreHistory P (signature V).EventType) := predecessorDecidableEq

variable {source target : H P V} {sourceValue : V}

theorem clone_null (copy : Clone source target sourceValue) (w : W P V)
    (label : w.event = .none) : (copy.world w).event = .none := by
  rw [FactoredSeedGeometry.world_label,label,FactoredSeedGeometry.labels_null]

theorem clone_proposal (copy : Clone source target sourceValue) (w : W P V)
    (label : w.event = .some ⟨.propose,[sourceValue]⟩) :
    (copy.world w).event = .some ⟨.propose,[copy.value]⟩ := by
  have mapped := (FactoredSeedGeometry.proposal_iff copy.lists copy.events copy.payload
    w sourceValue).mpr label
  simpa only [copy.payload_value] using mapped

theorem clone_slow (copy : Clone source target sourceValue) (w : W P V) (a : V)
    (label : w.event = .some ⟨.deliverSlow,[a,sourceValue]⟩) :
    (copy.world w).event = .some ⟨.deliverSlow,[a,copy.value]⟩ := by
  have mapped := (FactoredSeedGeometry.slow_iff copy.lists copy.events copy.payload
    w a sourceValue).mpr label
  simpa only [copy.payload_value] using mapped

theorem clone_diagram (copy : Clone source target sourceValue) :
    FiniteSeedPairDiagram.Diagram source copy.world := by
  constructor
  · intro w _ t _ equal
    exact copy.injective equal
  · intro w _
    exact FactoredSeedGeometry.world_author copy.lists copy.events copy.payload w
  · intro w _ u
    exact FactoredSeedGeometry.pasts copy.lists copy.events copy.payload w u
  · intro w _ t _
    exact (FactoredSeedGeometry.predecessorIdentity copy.lists copy.events copy.payload w t).symm

variable {participants : List P} {learners : List V}
variable {sourceRoots targetRoots : List (W P V)}

/-- The auxiliary equality test is separated from the geometric alignment
lemma so this construction records precisely what the global label
permutation must preserve. -/
theorem pair_labels
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    (targetValue : V) (sourceUnary : Unary source sourceValue) (targetUnary : Unary target targetValue)
    (sourceSlow : OnlyProtectedSlow source learners) (targetSlow : OnlyProtectedSlow target learners)
    (different : sourceValue ≠ targetValue)
    (left right : Clone source target sourceValue) (differentCopies : left.value ≠ right.value)
    (pattern : PairPattern left right)
    (auxCross : ∀ a ∈ auxiliary source, ∀ b ∈ auxiliary target,
      (a = auxiliaryMap target source b ∧ a ∈ commonLabels source target) ↔ a = b) :
    ∃ e : EventLabelAutomorphism.Iso V, ∃ payload : V ≃ V,
      payload.toFun sourceValue = left.value ∧ payload.toFun targetValue = right.value ∧
      (∀ w ∈ source.val, (left.world w).event = (FactoredSeedGeometry.labels e payload).toFun w.event) ∧
      (∀ w ∈ target.val, (right.world (mapWorld target source w)).event =
        (FactoredSeedGeometry.labels e payload).toFun w.event) := by
  let rightAux : Label V → Label V := fun a => right.events.equiv.toFun (auxiliaryMap target source a)
  have rightReserved : ∀ a ∈ auxiliary target, ∃ n, rightAux a = FiniteSeedLabels.reserved n := by
    intro a member
    exact right.reservedLabels _ (auxiliary_map_mem same.symm member)
  obtain ⟨e,leftAgrees,rightAgrees⟩ := pair_iso source target left.events.equiv.toFun rightAux
    (fun a _ b _ equal => EventLabelAutomorphism.label_injective left.events equal)
    (by
      intro a ha b hb equal
      exact auxiliary_map_injective same.symm ha hb
        (EventLabelAutomorphism.label_injective right.events equal))
    (by
      intro a ha b hb
      exact (pattern.labels a ha (auxiliaryMap target source b)
        (auxiliary_map_mem same.symm hb)).trans (auxCross a ha b hb))
    (by
      intro a member
      obtain ⟨n,label⟩ := left.reservedLabels a member
      rw [label]
      exact (auxiliary_noncritical _).mp rfl)
    (by
      intro a member
      obtain ⟨n,label⟩ := rightReserved a member
      rw [label]
      exact (auxiliary_noncritical _).mp rfl)
  let payload := PayloadPairPermutation.permutation sourceValue targetValue left.value right.value
  have first : payload.toFun sourceValue = left.value :=
    PayloadPairPermutation.first _ _ _ _ different differentCopies
  have second : payload.toFun targetValue = right.value :=
    PayloadPairPermutation.second _ _ _ _
  refine ⟨e,payload,first,second,?_,?_⟩
  · exact world_labels_reserved source sourceValue left.value sourceUnary left.world e payload first
      left.events.equiv.toFun leftAgrees left.reservedLabels
      (fun w _ label => clone_null left w label)
      (fun w _ label => clone_proposal left w label)
      (fun w _ a label => clone_slow left w a label)
      (fun w member aux => left.auxiliary_label member aux)
  · apply world_labels_reserved target targetValue right.value targetUnary
      (fun w => right.world (mapWorld target source w)) e payload second
      rightAux rightAgrees rightReserved
    · intro w member label
      exact clone_null right _ ((null_label_fixed same.symm member label).trans label)
    · intro w member label
      exact clone_proposal right _ (world_proposal same.symm sourceUnary sourceSlow member label)
    · intro w member a label
      exact clone_slow right _ a
        (world_slow same.symm sourceUnary targetSlow sourceSlow member label)
    · intro w member aux
      have mapped := world_auxiliary same.symm member aux
      have newAux : isAuxiliary (mapWorld target source w).event = true := by
        rw [mapped]
        exact (auxiliary_member source
          (auxiliary_map_mem same.symm (auxiliary_mem target member aux))).2
      exact (right.auxiliary_label (mapWorld_mem (same_count same.symm) member) newAux).trans
        (congrArg right.events.equiv.toFun mapped)

theorem reverse_clone_diagram (allP : ∀ p, p ∈ participants)
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    (copy : Clone source target sourceValue) :
    FiniteSeedPairDiagram.Diagram target (fun w => copy.world (mapWorld target source w)) := by
  constructor
  · intro w hw t ht equal
    exact mapWorld_injective (same_count same.symm) hw ht (copy.injective equal)
  · intro w member
    exact (FactoredSeedGeometry.world_author copy.lists copy.events copy.payload _).trans
      (authors allP same.symm member)
  · intro w member u
    rw [FactoredSeedGeometry.pasts]
    constructor
    · rintro ⟨t,before,equal⟩
      obtain ⟨z,prior,rfl⟩ := (pasts same.symm member t).mp before
      exact ⟨z,prior,equal⟩
    · rintro ⟨z,prior,equal⟩
      exact ⟨mapWorld target source z,(pasts same.symm member _).mpr ⟨z,prior,rfl⟩,equal⟩
  · intro w hw t ht
    exact (predecessor_identity same.symm hw ht).trans
      (FactoredSeedGeometry.predecessorIdentity copy.lists copy.events copy.payload _ _).symm

theorem reverse_clone_image
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    (copy : Clone source target sourceValue) :
    FiniteSeedPairDiagram.MemberImage (fun w => copy.world (mapWorld target source w)) target copy.history := by
  intro w
  rw [copy.members]
  constructor
  · rintro ⟨z,member,equal⟩
    obtain ⟨t,prior,rfl⟩ := mapWorld_surjective (same_count same.symm) member
    exact ⟨t,prior,equal⟩
  · rintro ⟨t,member,equal⟩
    exact ⟨mapWorld target source t,mapWorld_mem (same_count same.symm) member,equal⟩

/-- A pair satisfying the exact cross-equality pattern is an image of the
prototype pair under one list automorphism, one critical-fixing auxiliary
permutation, and one payload-slot permutation. -/
theorem realized (allP : ∀ p, p ∈ participants)
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    {bound : Nat} (aligned : AlignedSlots bound source target)
    (sourceBound : (nodes source).length ≤ bound)
    (targetValue : V) (sourceUnary : Unary source sourceValue) (targetUnary : Unary target targetValue)
    (sourceSlow : OnlyProtectedSlow source learners) (targetSlow : OnlyProtectedSlow target learners)
    (different : sourceValue ≠ targetValue)
    (left right : Clone source target sourceValue) (differentCopies : left.value ≠ right.value)
    (pattern : PairPattern left right) :
    ∃ f : HistoryListAutomorphism.ListIso (W P V),
      ∃ e : EventLabelAutomorphism.Iso V, ∃ payload : V ≃ V,
        payload.toFun sourceValue = left.value ∧ payload.toFun targetValue = right.value ∧
        FiniteSeedAcceptanceTransport.MemberImage f e payload (unionHist source target)
          (unionHist left.history right.history) := by
  obtain ⟨e,payload,first,second,leftLabels,rightLabels⟩ := pair_labels same targetValue
    sourceUnary targetUnary sourceSlow targetSlow different left right differentCopies pattern
    (fun _ ha _ hb => reverse_auxiliary_common_iff same aligned sourceBound ha hb)
  have cross : ∀ w ∈ source.val, ∀ t ∈ target.val,
      left.world w = right.world (mapWorld target source t) ↔ w = t := by
    intro w hw t ht
    exact (pattern.worlds w hw _ (mapWorld_mem (same_count same.symm) ht)).trans
      (reverse_world_iff allP same aligned sourceBound sourceUnary targetUnary different hw ht)
  have crossPasts : ∀ w ∈ source.val, ∀ t ∈ target.val,
      w.time = t.time ↔ (left.world w).time = (right.world (mapWorld target source t)).time := by
    intro w hw t ht
    exact ((pattern.pasts w hw _ (mapWorld_mem (same_count same.symm) ht)).trans
      (reverse_past_iff same aligned sourceBound hw ht)).symm
  obtain ⟨f,_,_,image⟩ := FiniteSeedPairDiagram.realized_image source target left.history right.history
    left.world (fun w => right.world (mapWorld target source w))
    (clone_diagram left) (reverse_clone_diagram allP same right)
    cross crossPasts (FactoredSeedGeometry.labels e payload) leftLabels rightLabels
    left.members (reverse_clone_image same right)
  refine ⟨f,e,payload,first,second,?_⟩
  intro w
  change w ∈ (unionHist left.history right.history).val ↔
    ∃ t ∈ (unionHist source target).val, w = FiniteSeedAcceptanceTransport.world f e payload t
  simp only [FactoredSeedGeometry.world_eq]
  exact image w

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open HBB4.HeterogeneousRecovery.Concrete (LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open ChangingExposureParameters (Parameters)

variable [Nonempty P]

/-- Each copy pair inherits the complete finite acceptance conditions at
its own initial anchors from the accepted prototype pair. -/
theorem parameters
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (allP : ∀ p, p ∈ participants) (values : List V) (allV : ∀ v, v ∈ values)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    {bound : Nat} (aligned : AlignedSlots bound source target)
    (sourceBound : (nodes source).length ≤ bound)
    (targetValue : V) (sourceUnary : Unary source sourceValue) (targetUnary : Unary target targetValue)
    (sourceSlow : OnlyProtectedSlow source learners) (targetSlow : OnlyProtectedSlow target learners)
    (different : sourceValue ≠ targetValue)
    (left right : Clone source target sourceValue) (differentCopies : left.value ≠ right.value)
    (pattern : PairPattern left right)
    (normal : GuardedLearnerFast.Compiler.NormalizedSeed (unionHist source target))
    (accepted : Parameters T table B participants values learners bases (unionHist source target)) :
    Parameters T table B participants values learners bases (unionHist left.history right.history) := by
  obtain ⟨f,e,payload,_,_,image⟩ := realized allP same aligned sourceBound targetValue
    sourceUnary targetUnary sourceSlow targetSlow different left right differentCopies pattern
  exact FiniteSeedAcceptanceTransport.parameters f e payload T table B participants allP values allV
    learners bases basis stable _ _ image normal accepted

/-- info: 'ModalDistribution.LowerBound.FiniteUnaryCloneAcceptance.realized' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realized

/-- info: 'ModalDistribution.LowerBound.FiniteUnaryCloneAcceptance.parameters' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parameters

end ModalDistribution.LowerBound.FiniteUnaryCloneAcceptance
