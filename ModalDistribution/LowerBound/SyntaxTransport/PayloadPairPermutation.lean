import ModalDistribution.LowerBound.SyntaxTransport.PayloadEventAutomorphism

/-! # Runnable permutations sending one distinct payload pair to another

Two explicit swaps suffice. The result acts only on payload positions when
used through PayloadEventAutomorphism.iso; no learner identifier is renamed.
-/

namespace ModalDistribution.LowerBound.PayloadPairPermutation

variable {V : Type} [DecidableEq V]

def swap (a b x : V) : V := if x = a then b else if x = b then a else x

theorem swap_left (a b : V) : swap a b a = b := by simp [swap]

theorem swap_right (a b : V) : swap a b b = a := by
  by_cases equal : a = b
  · subst b
    exact swap_left a a
  · simp [swap,Ne.symm equal]

theorem swap_fixed (a b x : V) (left : x ≠ a) (right : x ≠ b) : swap a b x = x := by
  simp [swap,left,right]

theorem swap_twice (a b x : V) : swap a b (swap a b x) = x := by
  by_cases left : x = a
  · subst x
    rw [swap_left,swap_right]
  by_cases right : x = b
  · subst x
    rw [swap_right,swap_left]
  · rw [swap_fixed a b x left right,swap_fixed a b x left right]

theorem swap_injective (a b : V) : Function.Injective (swap a b) := by
  intro x y equal
  have twice := congrArg (swap a b) equal
  simpa only [swap_twice] using twice

def permutation (a b left right : V) : V ≃ V where
  toFun := fun x => swap (swap a left b) right (swap a left x)
  invFun := fun x => swap a left (swap (swap a left b) right x)
  left_inv := fun x => by simp only [swap_twice]
  right_inv := fun x => by simp only [swap_twice]

theorem first (a b left right : V) (source : a ≠ b) (destination : left ≠ right) :
    (permutation a b left right).toFun a = left := by
  change swap (swap a left b) right (swap a left a) = left
  rw [swap_left]
  apply swap_fixed
  · intro equal
    apply source
    exact swap_injective a left ((swap_left a left).trans equal)
  · exact destination

theorem second (a b left right : V) :
    (permutation a b left right).toFun b = right := swap_left _ _

/-- info: 'ModalDistribution.LowerBound.PayloadPairPermutation.first' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms first

end ModalDistribution.LowerBound.PayloadPairPermutation
