import ModalDistribution.LowerBound.PayloadCutoff.FiniteUnaryPairLabels
import ModalDistribution.LowerBound.SyntaxTransport.FiniteSeedPairDiagram
import ModalDistribution.LowerBound.PayloadCutoff.FiniteUnaryFreshCopy

/-! # Aligning a prototype pair with two copies of its first diagram

The reverse node correspondence converts the second prototype to the first.
Literal cross tuple, predecessor-list and auxiliary-label equalities are
exactly the common-slot equalities used by the finite copy construction.
-/

namespace ModalDistribution.LowerBound.FiniteUnaryPairAlignment

open BudgetDepth.Rounds (signature)
open FiniteUnaryDiagram FiniteUnaryDiagramIso FiniteUnarySharedCore FiniteUnaryPairLabels
open UnarySeedCommonCore (intersection sharedLists)
open scoped PreHistory

variable {P V : Type} [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (W P V) := ExposureSeedFiniteTest.Executable.worldDecidableEq
local instance : DecidableEq (Label V) := labelDecidableEq
local instance : DecidableEq (PreHistory P (signature V).EventType) := predecessorDecidableEq

theorem aligned_symm {bound : Nat} {source target : H P V}
    (aligned : AlignedSlots bound source target) : AlignedSlots bound target source :=
  fun i hi j hj equal => (aligned j hj i hi equal.symm).symm

theorem mapWorld_inverse {source target : H P V}
    (count : (nodes source).length = (nodes target).length)
    {w : W P V} (member : w ∈ source.val) :
    mapWorld target source (mapWorld source target w) = w := by
  change ((nodes source)[position (nodes target) (mapWorld source target w)]?).getD
    (mapWorld source target w) = w
  rw [mapWorld_position count member,position_get (nodes source) ((nodes_mem source w).mpr member)]
  rfl

theorem mapWorld_image {source target : H P V}
    (count : (nodes source).length = (nodes target).length) :
    FiniteSeedPairDiagram.MemberImage (mapWorld source target) source target := by
  intro w
  constructor
  · intro member
    exact mapWorld_surjective count member
  · rintro ⟨t,member,rfl⟩
    exact mapWorld_mem count member

variable {participants : List P} {learners : List V} {bound : Nat}
variable {source target : H P V} {sourceRoots targetRoots : List (W P V)}

theorem mapWorld_diagram (allP : ∀ p, p ∈ participants)
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots) :
    FiniteSeedPairDiagram.Diagram source (mapWorld source target) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro w hw t ht
    exact mapWorld_injective (same_count same) hw ht
  · intro w member
    exact authors allP same member
  · intro w member
    exact pasts same member
  · intro w hw t ht
    exact predecessor_identity same hw ht

theorem reverse_world_iff (allP : ∀ p, p ∈ participants)
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    (aligned : AlignedSlots bound source target) (sourceBound : (nodes source).length ≤ bound)
    {sourceValue targetValue : V} (sourceUnary : Unary source sourceValue)
    (targetUnary : Unary target targetValue) (different : sourceValue ≠ targetValue)
    {w t : W P V} (left : w ∈ source.val) (right : t ∈ target.val) :
    (w = mapWorld target source t ∧ w ∈ (intersection source target).val) ↔ w = t := by
  have targetBound : (nodes target).length ≤ bound := by rw [← same_count same]; exact sourceBound
  have fixed {z : W P V} (hz : z ∈ (intersection source target).val) : mapWorld target source z = z := by
    obtain ⟨hs,ht⟩ := (UnarySeedCommonCore.mem_intersection source target z).mp hz
    exact mapWorld_fixed allP same.symm (aligned_symm aligned) targetBound
      targetUnary sourceUnary (Ne.symm different) ht hs
  constructor
  · rintro ⟨equal,core⟩
    have old := ((UnarySeedCommonCore.mem_intersection source target w).mp core).2
    exact (mapWorld_injective (same_count same).symm right old
      (equal.symm.trans (fixed core).symm)).symm
  · intro equal
    subst t
    have core := (UnarySeedCommonCore.mem_intersection source target w).mpr ⟨left,right⟩
    exact ⟨(fixed core).symm,core⟩

theorem shared_of_predecessors {past : PreHistory P (signature V).EventType}
    (left : past ∈ predecessorLists source) (right : past ∈ predecessorLists target) :
    past.toList ∈ sharedLists source target :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨past,List.mem_filter.mpr ⟨left,decide_eq_true right⟩,rfl⟩)

theorem reverse_past_iff
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    (aligned : AlignedSlots bound source target) (sourceBound : (nodes source).length ≤ bound)
    {w t : W P V} (left : w ∈ source.val) (right : t ∈ target.val) :
    (w.time = (mapWorld target source t).time ∧ w.time.toList ∈ sharedLists source target) ↔
      w.time = t.time := by
  have targetBound : (nodes target).length ≤ bound := by rw [← same_count same]; exact sourceBound
  constructor
  · rintro ⟨equal,shared⟩
    have leftTarget := shared_list_predecessor same left shared
    have oldIndex := predecessor_position_eq aligned sourceBound targetBound
      (predecessorLists_mem source left) leftTarget
    have newIndex := predecessor_indices same.symm right
    apply position_injective (predecessorLists target) leftTarget (predecessorLists_mem target right)
    calc
      _ = position (predecessorLists source) w.time := oldIndex.symm
      _ = position (predecessorLists source) (mapWorld target source t).time := congrArg _ equal
      _ = _ := newIndex.symm
  · intro equal
    have targetPast : w.time ∈ predecessorLists target := equal.symm ▸ predecessorLists_mem target right
    have sourcePast : t.time ∈ predecessorLists source := equal ▸ predecessorLists_mem source left
    have fixed := shared_time_fixed same.symm (aligned_symm aligned) targetBound right sourcePast
    exact ⟨equal.trans fixed.symm,shared_of_predecessors (predecessorLists_mem source left) targetPast⟩

theorem auxiliaryMap_fixed (aligned : AlignedSlots bound source target)
    (sourceBound : (nodes source).length ≤ bound) (targetBound : (nodes target).length ≤ bound)
    {a : Label V} (left : a ∈ auxiliary source) (right : a ∈ auxiliary target) :
    auxiliaryMap source target a = a := by
  change ((auxiliary target)[position (auxiliary source) a]?).getD a = a
  rw [auxiliary_position_eq aligned sourceBound targetBound left right,position_get (auxiliary target) right]
  rfl

theorem reverse_auxiliary_iff
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    (aligned : AlignedSlots bound source target) (sourceBound : (nodes source).length ≤ bound)
    {a b : Label V} (left : a ∈ auxiliary source) (right : b ∈ auxiliary target) :
    (a = auxiliaryMap target source b ∧ a ∈ auxiliary source ∧ a ∈ auxiliary target) ↔ a = b := by
  have targetBound : (nodes target).length ≤ bound := by rw [← same_count same]; exact sourceBound
  constructor
  · rintro ⟨equal,_,common⟩
    have fixed := auxiliaryMap_fixed (aligned_symm aligned) targetBound sourceBound common left
    exact (auxiliary_map_injective same.symm right common (equal.symm.trans fixed.symm)).symm
  · intro equal
    subst b
    exact ⟨(auxiliaryMap_fixed (aligned_symm aligned) targetBound sourceBound right left).symm,left,right⟩

theorem reverse_auxiliary_common_iff
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    (aligned : AlignedSlots bound source target) (sourceBound : (nodes source).length ≤ bound)
    {a b : Label V} (left : a ∈ auxiliary source) (right : b ∈ auxiliary target) :
    (a = auxiliaryMap target source b ∧ a ∈ FiniteUnaryFreshCopy.commonLabels source target) ↔ a = b := by
  rw [FiniteUnaryFreshCopy.commonLabels_mem]
  exact reverse_auxiliary_iff same aligned sourceBound left right

/-- info: 'ModalDistribution.LowerBound.FiniteUnaryPairAlignment.reverse_world_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reverse_world_iff

/-- info: 'ModalDistribution.LowerBound.FiniteUnaryPairAlignment.reverse_past_iff' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reverse_past_iff

end ModalDistribution.LowerBound.FiniteUnaryPairAlignment
