import ModalDistribution.LowerBound.PayloadCutoff.FiniteUnaryFreshLabels
import ModalDistribution.LowerBound.PayloadCutoff.FiniteUnarySharedCore
import ModalDistribution.LowerBound.SyntaxTransport.FiniteSeedFreshCopy
import ModalDistribution.LowerBound.PayloadCutoff.FactoredSeedGeometry

/-! # Fresh unary copies with a fixed literal common history

A coherent unary pair supplies the exact distinction needed by the finite
fresh-copy construction. Private tuples with common predecessor lists have
proper payload labels or private auxiliary labels. Renaming the payload and
freshening the latter therefore separates every private tuple from a finite
family that does not use the new proper payload.
-/

namespace ModalDistribution.LowerBound.FiniteUnaryFreshCopy

open BudgetDepth.Rounds (signature)
open FiniteUnaryDiagram
open FiniteUnarySharedCore
open UnarySeedCommonCore (intersection sharedLists)
open scoped PreHistory

variable {P V : Type} [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (W P V) := ExposureSeedFiniteTest.Executable.worldDecidableEq
local instance : DecidableEq (Label V) := labelDecidableEq
local instance : DecidableEq (PreHistory P (signature V).EventType) := predecessorDecidableEq

def commonLabels (source target : H P V) : List (Label V) :=
  (auxiliary source).filter (fun label => decide (label ∈ auxiliary target))

theorem commonLabels_mem (source target : H P V) (label : Label V) :
    label ∈ commonLabels source target ↔ label ∈ auxiliary source ∧ label ∈ auxiliary target := by
  simp only [commonLabels,List.mem_filter,decide_eq_true_eq]

theorem auxiliary_isAuxiliary (source : H P V) {label : Label V}
    (member : label ∈ auxiliary source) : isAuxiliary label = true := by
  exact (List.mem_filter.mp ((mem_distinct _ _).mp member)).2

theorem fresh (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (source target : H P V) (sourceRoots targetRoots : List (W P V))
    (bound : Nat)
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    (aligned : AlignedSlots bound source target) (sourceBound : (nodes source).length ≤ bound)
    (sourceValue targetValue : V) (sourceUnary : Unary source sourceValue)
    (targetUnary : Unary target targetValue) (different : sourceValue ≠ targetValue)
    (sourceSlow : OnlyProtectedSlow source learners)
    (normal : GuardedLearnerFast.Compiler.NormalizedSeed source)
    (payload : V ≃ V) (avoided : List (W P V))
    (noProposal : ∀ z ∈ avoided, z.event ≠ .some ⟨.propose,[payload.toFun sourceValue]⟩)
    (noSlow : ∀ z ∈ avoided, ∀ a : V,
      z.event ≠ .some ⟨.deliverSlow,[a,payload.toFun sourceValue]⟩) :
    ∃ e : EventLabelAutomorphism.Iso V, ∃ f : HistoryListAutomorphism.ListIso (W P V),
      (∀ label ∈ commonLabels source target, e.equiv.toFun label = label) ∧
      (∀ label ∈ auxiliary source, label ∉ commonLabels source target →
        ∃ n, e.equiv.toFun label = FiniteSeedLabels.reserved n ∧
          FiniteSeedLabels.reserved n ∉ commonLabels source target ++ avoided.map World.event) ∧
      (∀ w ∈ (intersection source target).val,
        FiniteSeedAcceptanceTransport.world f e payload w = w) ∧
      (∀ xs ∈ sharedLists source target,
        HistoryRelabel.history (FactoredSeedGeometry.labels e payload).toFun
          (HistoryListAutomorphism.forward f (.mk xs)) = .mk xs) ∧
      (∀ w ∈ source.val, w ∉ (intersection source target).val →
        FiniteSeedAcceptanceTransport.world f e payload w ∉ avoided) ∧
      ∀ w ∈ source.val, w.time.toList ∉ sharedLists source target → ∀ z ∈ avoided,
        z.time.toList.length < (FiniteSeedAcceptanceTransport.world f e payload w).time.toList.length := by
  classical
  obtain ⟨e,common,freshLabels,avoidsLabels⟩ := FiniteUnaryFreshLabels.fresh
    (auxiliary source) (commonLabels source target) (avoided.map World.event)
    (fun _ member => auxiliary_isAuxiliary source member)
  have fixedCore : ∀ w ∈ (intersection source target).val,
      (FactoredSeedGeometry.labels e payload).toFun w.event = w.event := by
    intro w member
    rcases UnarySeedCommonCore.normalized_label normal sourceUnary targetUnary different member with
      null | ⟨n,reserved⟩
    · change PayloadEventAutomorphism.relabel payload.toFun (e.equiv.toFun w.event) = w.event
      rw [null,e.critical .none trivial]
      rfl
    · have both := (UnarySeedCommonCore.mem_intersection source target w).mp member
      have aux : isAuxiliary w.event = true := by rw [reserved]; rfl
      have shared := (commonLabels_mem source target w.event).mpr
        ⟨auxiliary_mem source both.1 aux,auxiliary_mem target both.2 aux⟩
      change PayloadEventAutomorphism.relabel payload.toFun (e.equiv.toFun w.event) = w.event
      rw [common w.event shared,reserved]
      rfl
  have privateTuple : ∀ w ∈ nodes source, w ∉ (intersection source target).val →
      w.time.toList ∉ sharedLists source target ∨
        ∀ z ∈ avoided, (FactoredSeedGeometry.labels e payload).toFun w.event ≠ z.event := by
    intro w listed privateWorld
    have member := (nodes_mem source w).mp listed
    by_cases past : w.time.toList ∈ sharedLists source target
    · apply Or.inr
      have absent : w ∉ target.val := fun present =>
        privateWorld ((UnarySeedCommonCore.mem_intersection source target w).mpr ⟨member,present⟩)
      rcases private_shared_list allP same aligned sourceBound sourceUnary sourceSlow member absent past with
        proposal | ⟨a,_,slow⟩ | ⟨aux,privateLabel⟩
      · intro z old equal
        apply noProposal z old
        change PayloadEventAutomorphism.relabel payload.toFun (e.equiv.toFun w.event) = z.event at equal
        rw [proposal,e.critical (.some ⟨.propose,[sourceValue]⟩) trivial] at equal
        exact equal.symm
      · intro z old equal
        apply noSlow z old a
        change PayloadEventAutomorphism.relabel payload.toFun (e.equiv.toFun w.event) = z.event at equal
        rw [slow,e.critical (.some ⟨.deliverSlow,[a,sourceValue]⟩) trivial] at equal
        exact equal.symm
      · have own := auxiliary_mem source member aux
        have privateCommon : w.event ∉ commonLabels source target := fun shared =>
          privateLabel ((commonLabels_mem source target w.event).mp shared).2
        obtain ⟨n,mapped,_⟩ := freshLabels w.event own privateCommon
        intro z old equal
        apply avoidsLabels w.event own privateCommon z.event (List.mem_map.mpr ⟨z,old,rfl⟩)
        change PayloadEventAutomorphism.relabel payload.toFun (e.equiv.toFun w.event) = z.event at equal
        rw [mapped] at equal ⊢
        exact equal
    · exact Or.inl past
  obtain ⟨f,coreFixed,sharedFixed,worldsFresh,pastsFresh⟩ := FiniteSeedFreshCopy.fresh_copy
    (nodes source) avoided
    (fun w member t before => (nodes_mem source t).mpr
      (source.time_subset ((nodes_mem source w).mp member) t before))
    (intersection source target) (sharedLists source target)
    (UnarySeedCommonCore.empty_shared source target)
    (fun _ member => UnarySeedCommonCore.core_pasts source target member)
    (fun _ member _ listed => UnarySeedCommonCore.shared_members source target member listed)
    (FactoredSeedGeometry.labels e payload) fixedCore privateTuple
  refine ⟨e,f,common,freshLabels,?_,sharedFixed,?_,?_⟩
  · intro w member
    rw [FactoredSeedGeometry.world_eq]
    exact coreFixed w member
  · intro w member privateWorld
    rw [FactoredSeedGeometry.world_eq]
    exact worldsFresh w ((nodes_mem source w).mpr member) privateWorld
  · intro w member privatePast z old
    rw [FactoredSeedGeometry.world_eq]
    exact pastsFresh w ((nodes_mem source w).mpr member) privatePast z old

/-- info: 'ModalDistribution.LowerBound.FiniteUnaryFreshCopy.fresh' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fresh

end ModalDistribution.LowerBound.FiniteUnaryFreshCopy
