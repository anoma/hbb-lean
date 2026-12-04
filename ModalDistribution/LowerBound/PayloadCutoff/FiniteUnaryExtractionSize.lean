import ModalDistribution.LowerBound.PayloadCutoff.FiniteUnaryExtraction

/-! # Arithmetic size of the unary-diagram extraction bound

These formulas count the actual finite lists used by the extractor, including
unrealized diagrams. They are upper bounds for the number of relevant
diagrams and are not claims that the resulting exhaustive computation is
practical.
-/

namespace ModalDistribution.LowerBound.FiniteUnaryExtractionSize

open FiniteUnaryDiagram

variable {A : Type}

def listCount (alphabet : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => 1 + alphabet * listCount alphabet k

theorem listsUpTo_length (alphabet : List A) (bound : Nat) :
    (FiniteSeedSyntax.listsUpTo alphabet bound).length = listCount alphabet.length bound := by
  induction bound with
  | zero => rfl
  | succ k ih =>
    simp only [FiniteSeedSyntax.listsUpTo,List.length_cons,List.length_flatMap,
      List.length_map,ih,List.map_const',List.sum_replicate_nat,listCount]
    omega

theorem labelCodes_length (learners nodes : Nat) : (labelCodes learners nodes).length = 2+learners+nodes := by
  simp only [labelCodes,List.length_append,List.length_map,List.length_range,List.length_cons,List.length_nil]

def shapeCount (participants learners nodes roots : Nat) : Nat :=
  (nodes+1) * ((nodes+1) *
    (listCount participants nodes *
      (listCount (2+learners+nodes) nodes *
        (listCount (listCount 2 nodes) nodes *
          (listCount nodes nodes * listCount nodes roots)))))

theorem shapes_length (participants learners nodes roots : Nat) :
    (shapes participants learners nodes roots).length = shapeCount participants learners nodes roots := by
  simp only [shapes,List.length_flatMap,List.length_map,listsUpTo_length,labelCodes_length,
    List.length_range,List.length_cons,List.length_nil,List.map_const',List.sum_replicate_nat,shapeCount]

theorem fanBound_le_power (colors count : Nat) :
    FiniteHomogeneousTriple.fanBound colors count ≤ (colors+1)^count := by
  induction count with
  | zero => exact Nat.le_refl _
  | succ count ih =>
    have positive := FiniteHomogeneousTriple.fanBound_positive colors count
    calc
      FiniteHomogeneousTriple.fanBound colors (count+1)
          = 1 + colors * FiniteHomogeneousTriple.fanBound colors count := rfl
      _ ≤ (colors+1) * FiniteHomogeneousTriple.fanBound colors count := by
        rw [Nat.add_mul,Nat.one_mul]
        omega
      _ ≤ (colors+1) * (colors+1)^count := Nat.mul_le_mul_left _ ih
      _ = (colors+1)^(count+1) := by rw [Nat.pow_succ,Nat.mul_comm]

def exactBound (participants learners roots cap : Nat) : Nat :=
  let nodes := FiniteUnaryExtraction.nodeBound participants roots cap
  let colors := 2^((2*nodes)*(2*nodes))
  shapeCount participants learners nodes roots * FiniteHomogeneousTriple.fanBound colors (colors+1)

def powerBound (participants learners roots cap : Nat) : Nat :=
  let nodes := FiniteUnaryExtraction.nodeBound participants roots cap
  let colors := 2^((2*nodes)*(2*nodes))
  shapeCount participants learners nodes roots * (colors+1)^(colors+1)

theorem cutoff_eq_exactBound (participants learners roots cap : Nat) :
    FiniteUnaryExtraction.cutoff participants learners roots cap = exactBound participants learners roots cap := by
  simp only [FiniteUnaryExtraction.cutoff,FiniteSlotCloning.extractionBound,
    shapes_length,FiniteHomogeneousTriple.bound,exactBound]

theorem cutoff_le_powerBound (participants learners roots cap : Nat) :
    FiniteUnaryExtraction.cutoff participants learners roots cap ≤ powerBound participants learners roots cap := by
  rw [cutoff_eq_exactBound]
  exact Nat.mul_le_mul_left _ (fanBound_le_power _ _)

/-- info: 'ModalDistribution.LowerBound.FiniteUnaryExtractionSize.cutoff_eq_exactBound' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cutoff_eq_exactBound

end ModalDistribution.LowerBound.FiniteUnaryExtractionSize
