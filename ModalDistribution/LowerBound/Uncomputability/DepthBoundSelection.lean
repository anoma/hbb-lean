import ModalDistribution.Core.Set

/-! # No pointwise best effective bound for a noneffective optimum

Any class of numerical functions closed under finite constant patches has a
pointwise least upper bound, or greatest lower bound, only when that bound is
the target function itself. Total computable functions have this patch closure
on finite program codes. Thus an undecidable depth function cannot have a
pointwise best total computable bound in either direction.
-/

namespace ModalDistribution.LowerBound.DepthBoundSelection

variable {I : Type} [DecidableEq I]

def patch (f : I → Nat) (i : I) (value : Nat) : I → Nat :=
  fun j => if j = i then value else f j

def PatchClosed (C : Set (I → Nat)) : Prop :=
  ∀ f ∈ C, ∀ i value, patch f i value ∈ C

theorem least_upper_exact {C : Set (I → Nat)} (closed : PatchClosed C)
    (D U : I → Nat) (member : U ∈ C) (upper : ∀ i, D i ≤ U i)
    (least : ∀ F ∈ C, (∀ i, D i ≤ F i) → ∀ i, U i ≤ F i) : U = D := by
  funext i
  apply Nat.le_antisymm _ (upper i)
  have hF : ∀ j, D j ≤ patch U i (D i) j := by
    intro j
    by_cases same : j = i
    · subst j; simp [patch]
    · simpa [patch,same] using upper j
  have h := least (patch U i (D i)) (closed U member i (D i)) hF i
  simpa [patch] using h

theorem greatest_lower_exact {C : Set (I → Nat)} (closed : PatchClosed C)
    (D L : I → Nat) (member : L ∈ C) (lower : ∀ i, L i ≤ D i)
    (greatest : ∀ F ∈ C, (∀ i, F i ≤ D i) → ∀ i, F i ≤ L i) : L = D := by
  funext i
  apply Nat.le_antisymm (lower i)
  have hF : ∀ j, patch L i (D i) j ≤ D j := by
    intro j
    by_cases same : j = i
    · subst j; simp [patch]
    · simpa [patch,same] using lower j
  have h := greatest (patch L i (D i)) (closed L member i (D i)) hF i
  simpa [patch] using h

theorem no_least_upper {C : Set (I → Nat)} (closed : PatchClosed C)
    (D : I → Nat) (not_member : D ∉ C) :
    ¬ ∃ U ∈ C, (∀ i, D i ≤ U i) ∧
      ∀ F ∈ C, (∀ i, D i ≤ F i) → ∀ i, U i ≤ F i := by
  rintro ⟨U,member,upper,least⟩
  exact not_member (least_upper_exact closed D U member upper least ▸ member)

theorem no_greatest_lower {C : Set (I → Nat)} (closed : PatchClosed C)
    (D : I → Nat) (not_member : D ∉ C) :
    ¬ ∃ L ∈ C, (∀ i, L i ≤ D i) ∧
      ∀ F ∈ C, (∀ i, F i ≤ D i) → ∀ i, F i ≤ L i := by
  rintro ⟨L,member,lower,greatest⟩
  exact not_member (greatest_lower_exact closed D L member lower greatest ▸ member)

end ModalDistribution.LowerBound.DepthBoundSelection
