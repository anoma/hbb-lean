import ModalDistribution.LowerBound.PayloadCutoff.FiniteUnaryDiagram
import ModalDistribution.LowerBound.SyntaxTransport.EventLabelAutomorphism

/-! # Fresh auxiliary labels fixing the common labels

For a normalized unary family, private auxiliary labels can be assigned
distinct reserved vote ranks above every rank in a finite avoided family.
The global permutation fixes all proper proposals, all proper slow labels,
the null label, and every prescribed common auxiliary label.
-/

namespace ModalDistribution.LowerBound.FiniteUnaryFreshLabels

open BudgetDepth.Rounds (signature)
open FiniteUnaryDiagram
open FiniteSeedLabels (Critical reserved)

variable {P V : Type} [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (W P V) := ExposureSeedFiniteTest.Executable.worldDecidableEq
local instance : DecidableEq (Label V) := labelDecidableEq

def rankWeight : Label V → Nat
  | .some ⟨.vote n,_⟩ => n + 1
  | _ => 0

def rankBound : List (Label V) → Nat
  | [] => 0
  | x :: xs => rankWeight x + rankBound xs

omit [DecidableEq P] [DecidableEq V] in
theorem weight_le_bound {label : Label V} {labels : List (Label V)}
    (member : label ∈ labels) : rankWeight label ≤ rankBound labels := by
  induction labels with
  | nil => cases member
  | cons x xs ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih member) (Nat.le_add_left _ _)

omit [DecidableEq P] [DecidableEq V] in
theorem reserved_outside (labels : List (Label V)) (index : Nat) :
    reserved (rankBound labels + index) ∉ labels := by
  intro member
  have bound := weight_le_bound member
  change rankBound labels + index + 1 ≤ rankBound labels at bound
  omega

omit [DecidableEq P] [DecidableEq V] in
theorem auxiliary_not_critical {label : Label V} (aux : isAuxiliary label = true) :
    ¬ Critical label := by
  cases label with
  | none => cases aux
  | some event =>
    rcases event with ⟨symbol,args⟩
    cases symbol <;> cases args with
    | nil => exact id
    | cons a rest =>
      cases rest with
      | nil => simp_all only [isAuxiliary,Critical,Bool.false_eq_true,not_false_eq_true]
      | cons b tail =>
        cases tail with
        | nil => simp_all only [isAuxiliary,Critical,Bool.false_eq_true,not_false_eq_true]
        | cons c tail => exact id

omit [DecidableEq P] in
/-- The prescribed fixed auxiliary labels may be any finite list. Only
membership in that list matters, and every avoided label remains different
from every freshly assigned private auxiliary label. -/
theorem fresh (labels common avoided : List (Label V))
    (auxiliary : ∀ label ∈ labels, isAuxiliary label = true) :
    ∃ e : EventLabelAutomorphism.Iso V,
      (∀ label ∈ common, e.equiv.toFun label = label) ∧
      (∀ label ∈ labels, label ∉ common →
        ∃ n, e.equiv.toFun label = reserved n ∧ reserved n ∉ common ++ avoided) ∧
      ∀ label ∈ labels, label ∉ common → ∀ z ∈ avoided, e.equiv.toFun label ≠ z := by
  classical
  let inputs := labels.filter (fun label => decide (label ∉ common))
  let target : Label V → Label V := fun label =>
    reserved (rankBound (common ++ avoided) + position inputs label)
  have inputs_mem (label : Label V) : label ∈ inputs ↔ label ∈ labels ∧ label ∉ common := by
    simp only [inputs,List.mem_filter,decide_eq_true_eq]
  have outside (label : Label V) : target label ∉ common ++ avoided :=
    reserved_outside (common ++ avoided) (position inputs label)
  obtain ⟨permutation,agrees,fixes⟩ := FiniteSeedLabels.extend_fixed inputs target
    (fun label => Critical label ∨ label ∈ common)
    (by
      intro a ha b hb equal
      apply position_injective inputs ha hb
      have ranks := FiniteSeedLabels.reserved_injective equal
      change rankBound (common ++ avoided) + position inputs a =
        rankBound (common ++ avoided) + position inputs b at ranks
      omega)
    (by
      intro label member
      have present := (inputs_mem label).mp member
      constructor
      · rintro (critical | shared)
        · exact auxiliary_not_critical (auxiliary label present.1) critical
        · exact present.2 shared
      · rintro (critical | shared)
        · exact FiniteSeedLabels.reserved_fresh _ critical
        · exact outside label (List.mem_append_left _ shared))
  let e : EventLabelAutomorphism.Iso V := ⟨permutation,fun label critical => fixes label (Or.inl critical)⟩
  refine ⟨e,fun label member => fixes label (Or.inr member),?_,?_⟩
  · intro label member privateLabel
    refine ⟨rankBound (common ++ avoided) + position inputs label,?_,outside label⟩
    exact agrees label ((inputs_mem label).mpr ⟨member,privateLabel⟩)
  · intro label member privateLabel z old equal
    have mapped := agrees label ((inputs_mem label).mpr ⟨member,privateLabel⟩)
    have targetEqual : target label = z := mapped.symm.trans equal
    exact outside label (targetEqual.symm ▸ List.mem_append_right common old)

/-- info: 'ModalDistribution.LowerBound.FiniteUnaryFreshLabels.fresh' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fresh

end ModalDistribution.LowerBound.FiniteUnaryFreshLabels
