import ModalDistribution.LowerBound.ConstantTotal.TripleQuorumLower

/-! # Finite quorum tests for the constant-total depth boundary

The input is a finite basis for one shared quorum system. Testing its triples
suffices: passing to quorum supersets preserves two distinct common authors.
This module proves the exact specification of the Boolean test. The protocol
construction establishing sufficiency is a separate theorem.
-/

namespace ModalDistribution.LowerBound.DepthThreeQuorumCheck

open DepthTwoClassification
open DepthTwoClassification.Executable
open TripleQuorumLower

variable {P : Type} [DecidableEq P]

def doubleTripleCheck (bases : List (List P)) : Bool :=
  decide (∀ U ∈ bases, ∀ W ∈ bases, ∀ R ∈ bases,
    ∃ p ∈ U, ∃ q ∈ U, p ≠ q ∧ p ∈ W ∧ p ∈ R ∧ q ∈ W ∧ q ∈ R)

theorem doubleTripleCheck_spec (L : Semifilter P)
    (bases : List (List P)) (basis : Basis L bases) :
    doubleTripleCheck bases = true ↔ DoubleTripleIntersection L := by
  rw [doubleTripleCheck, decide_eq_true_eq]
  constructor
  · intro checked U hu W hw R hr
    obtain ⟨U₀, hu₀, subU⟩ := basis.covers U hu
    obtain ⟨W₀, hw₀, subW⟩ := basis.covers W hw
    obtain ⟨R₀, hr₀, subR⟩ := basis.covers R hr
    obtain ⟨p, pu, q, qu, different, pw, pr, qw, qr⟩ := checked U₀ hu₀ W₀ hw₀ R₀ hr₀
    exact ⟨p, q, different, ⟨subU p pu, subW p pw, subR p pr⟩,
      ⟨subU q qu, subW q qw, subR q qr⟩⟩
  · intro property U hu W hw R hr
    obtain ⟨p, q, different, hp, hq⟩ :=
      property _ (basis.sound U hu) _ (basis.sound W hw) _ (basis.sound R hr)
    exact ⟨p, hp.1, q, hq.1, different, hp.2.1, hp.2.2, hq.2.1, hq.2.2⟩

def depthCheck (participants : List P) (bases : List (List P)) : Nat :=
  if boundaryCheck participants bases then 2
  else if doubleTripleCheck bases then 3 else 4

theorem depthCheck_eq_two (participants : List P) (bases : List (List P)) :
    depthCheck participants bases = 2 ↔ boundaryCheck participants bases = true := by
  cases hb : boundaryCheck participants bases <;> cases ht : doubleTripleCheck bases
    <;> simp [depthCheck, hb, ht]

theorem depthCheck_eq_three (participants : List P) (bases : List (List P)) :
    depthCheck participants bases = 3 ↔
      boundaryCheck participants bases = false ∧ doubleTripleCheck bases = true := by
  cases hb : boundaryCheck participants bases <;> cases ht : doubleTripleCheck bases
    <;> simp [depthCheck, hb, ht]

theorem depthCheck_eq_four (participants : List P) (bases : List (List P)) :
    depthCheck participants bases = 4 ↔
      boundaryCheck participants bases = false ∧ doubleTripleCheck bases = false := by
  cases hb : boundaryCheck participants bases <;> cases ht : doubleTripleCheck bases
    <;> simp [depthCheck, hb, ht]

theorem depthCheck_spec (L : Semifilter P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (bases : List (List P)) (basis : Basis L bases) :
    (depthCheck participants bases = 2 ↔ Hub L ∨ Pair L) ∧
    (depthCheck participants bases = 3 ↔ ¬ (Hub L ∨ Pair L) ∧ DoubleTripleIntersection L) ∧
    (depthCheck participants bases = 4 ↔ ¬ (Hub L ∨ Pair L) ∧ ¬ DoubleTripleIntersection L) := by
  have two := boundaryCheck_spec L participants allP bases basis
  have three := doubleTripleCheck_spec L bases basis
  have notTwo : boundaryCheck participants bases = false ↔ ¬ (Hub L ∨ Pair L) := by
    rw [Bool.eq_false_iff]
    exact not_congr two
  have notThree : doubleTripleCheck bases = false ↔ ¬ DoubleTripleIntersection L := by
    rw [Bool.eq_false_iff]
    exact not_congr three
  constructor
  · exact (depthCheck_eq_two participants bases).trans two
  constructor
  · rw [depthCheck_eq_three, notTwo, three]
  · rw [depthCheck_eq_four, notTwo, notThree]

/-- info: [2, 3, 4] -/
#guard_msgs in
#eval ([[[0, 1], [0, 2]], [[0, 1]], [[0, 1], [0, 2], [1, 2]]] :
    List (List (List (Fin 3)))).map (depthCheck [0, 1, 2])

/-- info: 4 -/
#guard_msgs in
#eval depthCheck ([0, 1, 2, 3] : List (Fin 4))
  [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]]

/-- info: 3 -/
#guard_msgs in
#eval depthCheck ([0, 1, 2, 3, 4] : List (Fin 5))
  [[0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 3, 4], [0, 2, 3, 4], [1, 2, 3, 4]]

/-- info: 'ModalDistribution.LowerBound.DepthThreeQuorumCheck.depthCheck_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms depthCheck_spec

end ModalDistribution.LowerBound.DepthThreeQuorumCheck
