import ModalDistribution.LowerBound.ExposureProfileEnvironment
import ModalDistribution.LowerBound.FrozenRecoveryProtocol

/-! # Codes for the finite range of protected exposure rows

The learner universe is unchanged. A code numbers a finite list of full row
sets, including rows with infinitely many learner members. Its separation
law has an explicit supported-row premise. No injection from every subset of
the learner universe to `Nat` is assumed.

`Code.ofList` is a logical construction using equality of row sets. An
executable instantiation must supply decidable row identifiers or an explicit
code with the stated separation proof.
-/

namespace ModalDistribution.LowerBound.FiniteExposureRows

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureProfileEnvironment
open scoped PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P]

def rows (κ : Correlation (signature V) P) (participants : List P)
    (learners : List V) : List (Set V) :=
  participants.flatMap fun p => (profiles participants).flatMap fun profile =>
    learners.map fun a => κ p (canonical participants profile).val a

omit [Nonempty P] in
theorem rows_complete (κ : Correlation (signature V) P) (exposure : ExposureBased κ)
    (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V)
    (H : History P (signature V).EventType) (p : P) {a : V} (member : a ∈ learners) :
    κ p H.val a ∈ rows κ participants learners := by
  classical
  let profile : P → Bool := fun q => decide (isSequential q H.val)
  have same : ∀ q, isSequential q H.val ↔
      isSequential q (canonical (V := V) participants profile).val := by
    intro q
    rw [canonical_sequential participants allP profile q]
    change isSequential q H.val ↔ decide (isSequential q H.val) = true
    simp only [decide_eq_true_eq]
  have equal := congrFun (exposure p H.val (canonical participants profile).val same) a
  rw [equal]
  exact List.mem_flatMap.mpr ⟨p,allP p,List.mem_flatMap.mpr
    ⟨profile,profiles_complete participants allP profile,List.mem_map.mpr ⟨a,member,rfl⟩⟩⟩

/-- A listed row is distinguished from every row with the same code,
including unlisted rows. No separation is required between two unlisted rows. -/
structure Code (V : Type) where
  rows : List (Set V)
  index : Set V → Nat
  injective : ∀ {C D}, C ∈ rows → index C = index D → C = D

namespace Code

abbrev Row (code : Code V) := {C : Set V // C ∈ code.rows}

theorem row_index_injective (code : Code V) {C D : code.Row}
    (same : code.index C.val = code.index D.val) : C = D :=
  Subtype.ext (code.injective C.property same)

private theorem idxOf_injective_mem {α : Type} [DecidableEq α]
    (items : List α) {a b : α} (member : a ∈ items)
    (same : items.idxOf a = items.idxOf b) : a = b := by
  induction items with
  | nil => simp at member
  | cons x xs ih =>
    by_cases left : a = x
    · subst a
      by_cases right : b = x
      · exact right.symm
      · simp [List.idxOf_cons,cond_eq_ite,beq_iff_eq,Ne.symm right] at same
    · have tail : a ∈ xs := (List.mem_cons.mp member).resolve_left left
      by_cases right : b = x
      · subst b
        simp [List.idxOf_cons,cond_eq_ite,beq_iff_eq,Ne.symm left] at same
      · apply ih tail
        simpa [List.idxOf_cons,cond_eq_ite,beq_iff_eq,Ne.symm left,Ne.symm right] using same

/-- Supported rows receive positive codes; every unsupported row receives zero. -/
noncomputable def ofList (items : List (Set V)) : Code V := by
  classical
  let index (C : Set V) := if C ∈ items then items.idxOf C + 1 else 0
  refine ⟨items,index,?_⟩
  intro C D member same
  by_cases other : D ∈ items
  · simp only [index,if_pos member,if_pos other,Nat.add_right_cancel_iff] at same
    exact idxOf_injective_mem items member same
  · simp [index,member,other] at same

@[simp] theorem ofList_rows (items : List (Set V)) : (ofList items).rows = items := rfl

theorem ofList_positive (items : List (Set V)) {C : Set V} (member : C ∈ items) :
    0 < (ofList items).index C := by
  classical
  simp [ofList,member]

theorem ofList_unsupported (items : List (Set V)) {C : Set V} (outside : C ∉ items) :
    (ofList items).index C = 0 := by
  classical
  simp [ofList,outside]

/-- Existing finite-value codes embed without changing a single event label. -/
def ofConcrete (items : List (Set V))
    (code : HBB4.FrozenRecovery.Concrete.Code V) : Code V :=
  ⟨items,code.index,fun _ same => code.injective same⟩

end Code

/-- The finite range uses the original correlation rows, not their
intersection with a finite learner list. -/
noncomputable def exposureCode (κ : Correlation (signature V) P)
    (participants : List P) (learners : List V) : Code V :=
  Code.ofList (rows κ participants learners)

omit [Nonempty P] in
theorem exposureCode_supported (κ : Correlation (signature V) P) (exposure : ExposureBased κ)
    (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V)
    (H : History P (signature V).EventType) (p : P) {a : V} (member : a ∈ learners) :
    κ p H.val a ∈ (exposureCode κ participants learners).rows :=
  rows_complete κ exposure participants allP learners H p member

/-- info: 'ModalDistribution.LowerBound.FiniteExposureRows.exposureCode_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exposureCode_supported

/-- info: 'ModalDistribution.LowerBound.FiniteExposureRows.Code.ofList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Code.ofList

end ModalDistribution.LowerBound.FiniteExposureRows
