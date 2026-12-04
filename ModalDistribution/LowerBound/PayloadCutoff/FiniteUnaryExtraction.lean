import ModalDistribution.LowerBound.PayloadCutoff.FiniteUnaryDiagram

/-! # A computable extraction bound for finite unary witness diagrams

The bound depends only on the participant count, protected-learner count,
number of targets for one payload, and delivery-depth cap. It is independent
of payload cardinality, literal event-label sizes, and predecessor-list
multiplicities. The conclusion is a homogeneous triple of actual encoded
histories, not yet a protocol for a larger payload set.
-/

namespace ModalDistribution.LowerBound.FiniteUnaryExtraction

open BudgetDepth.Rounds (signature)
open FiniteUnaryDiagram

variable {I P V : Type} [DecidableEq I] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (W P V) := ExposureSeedFiniteTest.Executable.worldDecidableEq
local instance : DecidableEq (Label V) := labelDecidableEq
local instance : DecidableEq (PreHistory P (signature V).EventType) := predecessorDecidableEq

def nodeBound (participantCount rootCount cap : Nat) : Nat := rootCount * (participantCount * cap)

def cutoff (participantCount learnerCount rootCount cap : Nat) : Nat :=
  let nodes := nodeBound participantCount rootCount cap
  FiniteSlotCloning.extractionBound
    (shapes participantCount learnerCount nodes rootCount).length (2*nodes)

def select (participants : List P) (learners : List V) (rootCount cap : Nat)
    (histories : I → H P V) (roots : I → List (W P V)) (families : List I) : Option (I × I × I) :=
  let bound := nodeBound participants.length rootCount cap
  FiniteSlotCloning.select (slots bound) (fun i => encode participants learners (histories i) (roots i))
    (fun i => token bound (histories i)) families

theorem select_sound (participants : List P) (learners : List V) (rootCount cap : Nat)
    (histories : I → H P V) (roots : I → List (W P V)) (families : List I)
    {a b c : I} (found : select participants learners rootCount cap histories roots families = some (a,b,c)) :
    let bound := nodeBound participants.length rootCount cap
    a ∈ families ∧ b ∈ families ∧ c ∈ families ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      encode participants learners (histories a) (roots a) = encode participants learners (histories b) (roots b) ∧
      encode participants learners (histories a) (roots a) = encode participants learners (histories c) (roots c) ∧
      FiniteSlotCloning.Coherent (slots bound) (token bound (histories a))
        (token bound (histories b)) (token bound (histories c)) :=
  FiniteSlotCloning.select_sound _ _ _ _
    (fun i _ _ _ _ _ equal => token_injective _ (histories i) equal) found

/-- The original honest-cone depth bound supplies the finite diagram size;
no bound on stored predecessor-list lengths is assumed. -/
theorem select_complete (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (rootCount cap : Nat)
    (histories : I → H P V) (roots : I → List (W P V)) (families : List I)
    (distinct : families.Nodup)
    (covered : ∀ i ∈ families, SeedHistoryFinite.Covers (roots i) (histories i))
    (count : ∀ i ∈ families, (roots i).length ≤ rootCount)
    (honest : ∀ i ∈ families, ∀ d ∈ roots i, HonestCone d)
    (depth : ∀ i ∈ families, ∀ d ∈ roots i, worldDepth d ≤ cap)
    (slow : ∀ i ∈ families, OnlyProtectedSlow (histories i) learners)
    (large : cutoff participants.length learners.length rootCount cap ≤ families.length) :
    ∃ triple, select participants learners rootCount cap histories roots families = some triple := by
  let bound := nodeBound participants.length rootCount cap
  apply FiniteSlotCloning.select_complete (slots bound)
    (shapes participants.length learners.length bound rootCount)
    (shapes_positive ..) _ _ families distinct
  · intro i member
    have bounded : (nodes (histories i)).length ≤ bound :=
      Nat.le_trans (nodes_bound_of_roots participants allP (histories i) (roots i) cap
        (covered i member) (honest i member) (depth i member))
        (Nat.mul_le_mul_right _ (count i member))
    exact encode_mem participants allP learners (histories i) (roots i) bound rootCount bounded
      (count i member) (fun d hd => SeedHistoryFinite.seed_mem (covered i member) hd) (slow i member)
  · intro i _ x _ y _ equal
    exact token_injective bound (histories i) equal
  · simp only [slots_length] at large ⊢; exact large

/-- info: 'ModalDistribution.LowerBound.FiniteUnaryExtraction.select_complete' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms select_complete

end ModalDistribution.LowerBound.FiniteUnaryExtraction
