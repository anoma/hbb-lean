import ModalDistribution.LowerBound.PayloadCutoff.FiniteHomogeneousTriple

/-! # Finite extraction of a coherent equality pattern

Each family assigns distinct tokens to a finite list of slots. A pair is
colored by the equality matrix between its two slot assignments. Three
families with one forward pair color can identify tokens only at the same
slot. Their equality pattern therefore has a literal implementation with
common slots and payload-indexed private slots, for any payload type.

Slots may be tagged by several sorts, for example auxiliary labels and
predecessor-list identifiers. This module establishes equality-pattern
cloning; it does not assert that the resulting tokens are event histories.
-/

namespace ModalDistribution.LowerBound.FiniteSlotCloning

variable {F S L T I : Type}

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem words_mem (n : Nat) (bits : List Bool) : bits ∈ words n ↔ bits.length = n := by
  induction n generalizing bits with
  | zero => simp [words]
  | succ n ih =>
    cases bits with
    | nil => simp [words]
    | cons bit bits =>
      cases bit <;> simp [words,ih]

theorem words_length (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [words,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

def slotPairs (slots : List S) : List (S × S) :=
  slots.flatMap fun x => slots.map fun y => (x,y)

theorem slotPairs_mem (slots : List S) (x y : S) :
    (x,y) ∈ slotPairs slots ↔ x ∈ slots ∧ y ∈ slots := by
  constructor
  · intro member
    obtain ⟨a,ha,member⟩ := List.mem_flatMap.mp member
    obtain ⟨b,hb,equal⟩ := List.mem_map.mp member
    cases equal
    exact ⟨ha,hb⟩
  · rintro ⟨hx,hy⟩
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

private theorem pair_length (left right : List S) :
    (left.flatMap fun x => right.map fun y => (x,y)).length = left.length * right.length := by
  induction left with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,ih,
      List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem slotPairs_length (slots : List S) : (slotPairs slots).length = slots.length * slots.length :=
  pair_length slots slots

def pattern [DecidableEq L] (slots : List S) (left right : S → L) : List Bool :=
  (slotPairs slots).map fun pair => decide (left pair.1 = right pair.2)

theorem pattern_length [DecidableEq L] (slots : List S) (left right : S → L) :
    (pattern slots left right).length = slots.length * slots.length := by
  simp only [pattern,List.length_map,slotPairs_length]

theorem pattern_eq_iff [DecidableEq L] (slots : List S) (left right left' right' : S → L) :
    pattern slots left right = pattern slots left' right' ↔
      ∀ x ∈ slots, ∀ y ∈ slots, (left x = right y ↔ left' x = right' y) := by
  rw [pattern,pattern,List.map_eq_map_iff]
  constructor
  · intro same x hx y hy
    have bits := same (x,y) ((slotPairs_mem slots x y).mpr ⟨hx,hy⟩)
    exact ⟨fun equal => of_decide_eq_true (bits ▸ decide_eq_true equal),
      fun equal => of_decide_eq_true (bits.symm ▸ decide_eq_true equal)⟩
  · intro same pair member
    obtain ⟨hx,hy⟩ := (slotPairs_mem slots pair.1 pair.2).mp member
    exact decide_eq_decide.mpr (same pair.1 hx pair.2 hy)

def patternColors (slotCount : Nat) : List (List Bool) := words (slotCount * slotCount)

theorem patternColors_length (slotCount : Nat) :
    (patternColors slotCount).length = 2^(slotCount * slotCount) := words_length _

theorem pattern_mem [DecidableEq L] (slots : List S) (left right : S → L) :
    pattern slots left right ∈ patternColors slots.length :=
  (words_mem _ _).mpr (pattern_length slots left right)

/-- No cross-family identification can change the slot index in a
pair-homogeneous triple with an injective middle assignment. -/
theorem homogeneous_diagonal [DecidableEq L] (slots : List S) (first middle last : S → L)
    (injective : ∀ x ∈ slots, ∀ y ∈ slots, middle x = middle y → x = y)
    (firstLast : pattern slots first middle = pattern slots first last)
    (middleLast : pattern slots first middle = pattern slots middle last)
    {x y : S} (hx : x ∈ slots) (hy : y ∈ slots) (equal : first x = middle y) : x = y := by
  have outer := ((pattern_eq_iff slots first middle first last).mp firstLast x hx y hy).mp equal
  have inner := ((pattern_eq_iff slots first middle middle last).mp middleLast x hx y hy).mp equal
  exact injective x hx y hy (inner.trans (outer.symm.trans equal))

structure Coherent (slots : List S) (first middle last : S → L) : Prop where
  first_middle : ∀ x ∈ slots, ∀ y ∈ slots,
    first x = middle y ↔ x = y ∧ first x = middle x
  first_last : ∀ x ∈ slots, ∀ y ∈ slots,
    first x = last y ↔ x = y ∧ first x = middle x
  middle_last : ∀ x ∈ slots, ∀ y ∈ slots,
    middle x = last y ↔ x = y ∧ first x = middle x

theorem coherent_of_homogeneous [DecidableEq L] (slots : List S) (first middle last : S → L)
    (injective : ∀ x ∈ slots, ∀ y ∈ slots, middle x = middle y → x = y)
    (firstLast : pattern slots first middle = pattern slots first last)
    (middleLast : pattern slots first middle = pattern slots middle last) :
    Coherent slots first middle last := by
  have core : ∀ x ∈ slots, ∀ y ∈ slots,
      first x = middle y ↔ x = y ∧ first x = middle x := by
    intro x hx y hy
    constructor
    · intro equal
      have same := homogeneous_diagonal slots first middle last injective firstLast middleLast hx hy equal
      exact ⟨same,same.symm ▸ equal⟩
    · rintro ⟨rfl,equal⟩
      exact equal
  refine ⟨core,?_,?_⟩
  · intro x hx y hy
    exact ((pattern_eq_iff slots first middle first last).mp firstLast x hx y hy).symm.trans
      (core x hx y hy)
  · intro x hx y hy
    exact ((pattern_eq_iff slots first middle middle last).mp middleLast x hx y hy).symm.trans
      (core x hx y hy)

/-- A symbolic token universe supporting the extracted equality pattern. -/
inductive CloneToken (I S : Type) where
  | common : S → CloneToken I S
  | indexed : I → S → CloneToken I S
  deriving DecidableEq

def clone (common : S → Bool) (index : I) (slot : S) : CloneToken I S :=
  if common slot then .common slot else .indexed index slot

theorem clone_injective (common : S → Bool) (index : I) : Function.Injective (clone common index) := by
  intro x y equal
  cases hx : common x <;> cases hy : common y <;> simp [clone,hx,hy] at equal
  all_goals exact equal

theorem clone_cross (common : S → Bool) {left right : I} (different : left ≠ right) (x y : S) :
    clone common left x = clone common right y ↔ x = y ∧ common x = true := by
  cases hx : common x <;> cases hy : common y <;> simp [clone,hx,hy,different]
  all_goals
    intro equal
    subst y
    cases hx.symm.trans hy

def commonSlots [DecidableEq L] (first middle : S → L) : S → Bool :=
  fun x => decide (first x = middle x)

theorem clone_eq_iff [DecidableEq L] (slots : List S) (first middle last : S → L)
    (coherent : Coherent slots first middle last) {left right : I} (different : left ≠ right)
    {x y : S} (hx : x ∈ slots) (hy : y ∈ slots) :
    clone (commonSlots first middle) left x = clone (commonSlots first middle) right y ↔
      first x = middle y := by
  rw [clone_cross _ different]
  simp only [commonSlots,decide_eq_true_eq]
  exact (coherent.first_middle x hx y hy).symm

theorem distinguished_private [DecidableEq L] (first middle : S → L) {slot : S}
    (different : first slot ≠ middle slot) : commonSlots first middle slot = false :=
  decide_eq_false different

/-- Number of families sufficient to obtain one coherent triple when
the unary shapes range over a fixed nonempty list. -/
def extractionBound (shapeCount slotCount : Nat) : Nat :=
  shapeCount * FiniteHomogeneousTriple.bound (2^(slotCount * slotCount))

theorem extract [DecidableEq L] (slots : List S) (shapes : List T)
    (shapePositive : 0 < shapes.length) (shape : F → T) (family : F → S → L)
    (families : List F) (distinct : families.Nodup)
    (shapeCovered : ∀ i ∈ families, shape i ∈ shapes)
    (injective : ∀ i ∈ families, ∀ x ∈ slots, ∀ y ∈ slots,
      family i x = family i y → x = y)
    (large : extractionBound shapes.length slots.length ≤ families.length) :
    ∃ a ∈ families, ∃ b ∈ families, ∃ c ∈ families,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ shape a = shape b ∧ shape a = shape c ∧
      Coherent slots (family a) (family b) (family c) := by
  classical
  let colors := patternColors slots.length
  have count : colors.length = 2^(slots.length * slots.length) := patternColors_length _
  have large' : shapes.length * FiniteHomogeneousTriple.bound colors.length ≤ families.length := by
    simpa only [extractionBound,← count] using large
  obtain ⟨chosen,_,enough⟩ := FiniteHomogeneousTriple.large_fiber shapes families shape
    (FiniteHomogeneousTriple.bound colors.length)
    (FiniteHomogeneousTriple.fanBound_positive _ _) shapePositive shapeCovered large'
  let pool := families.filter fun i => decide (shape i = chosen)
  have pool_mem {i : F} (member : i ∈ pool) : i ∈ families ∧ shape i = chosen := by
    obtain ⟨member,equal⟩ := List.mem_filter.mp member
    exact ⟨member,of_decide_eq_true equal⟩
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc,left,right⟩ := FiniteHomogeneousTriple.exists_triple
    (fun i j => pattern slots (family i) (family j)) colors pool (distinct.filter _)
    (fun i _ j _ => pattern_mem slots (family i) (family j)) enough
  exact ⟨a,(pool_mem ha).1,b,(pool_mem hb).1,c,(pool_mem hc).1,
    ab,ac,bc,(pool_mem ha).2.trans (pool_mem hb).2.symm,
    (pool_mem ha).2.trans (pool_mem hc).2.symm,
    coherent_of_homogeneous slots (family a) (family b) (family c)
      (injective b (pool_mem hb).1) left right⟩

theorem Coherent.first_last_pattern [DecidableEq L]
    {slots : List S} {first middle last : S → L} (coherent : Coherent slots first middle last) :
    pattern slots first middle = pattern slots first last := by
  apply (pattern_eq_iff slots first middle first last).mpr
  intro x hx y hy
  exact (coherent.first_middle x hx y hy).trans (coherent.first_last x hx y hy).symm

theorem Coherent.middle_last_pattern [DecidableEq L]
    {slots : List S} {first middle last : S → L} (coherent : Coherent slots first middle last) :
    pattern slots first middle = pattern slots middle last := by
  apply (pattern_eq_iff slots first middle middle last).mpr
  intro x hx y hy
  exact (coherent.first_middle x hx y hy).trans (coherent.middle_last x hx y hy).symm

def selectionCheck [DecidableEq F] [DecidableEq T] [DecidableEq L]
    (slots : List S) (shape : F → T) (family : F → S → L) (triple : F × F × F) : Bool :=
  FiniteHomogeneousTriple.triangleCheck (fun i j => pattern slots (family i) (family j)) triple &&
    decide (shape triple.1 = shape triple.2.1 ∧ shape triple.1 = shape triple.2.2)

/-- Search the finite input family for a same-shape pair-homogeneous triple.
This is the executable extraction used by a subsequent history compiler. -/
def select [DecidableEq F] [DecidableEq T] [DecidableEq L]
    (slots : List S) (shape : F → T) (family : F → S → L) (families : List F) : Option (F × F × F) :=
  (FiniteHomogeneousTriple.triples families).find? (selectionCheck slots shape family)

theorem select_sound [DecidableEq F] [DecidableEq T] [DecidableEq L]
    (slots : List S) (shape : F → T) (family : F → S → L) (families : List F)
    (injective : ∀ i ∈ families, ∀ x ∈ slots, ∀ y ∈ slots,
      family i x = family i y → x = y)
    {a b c : F} (found : select slots shape family families = some (a,b,c)) :
    a ∈ families ∧ b ∈ families ∧ c ∈ families ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      shape a = shape b ∧ shape a = shape c ∧ Coherent slots (family a) (family b) (family c) := by
  have member := (FiniteHomogeneousTriple.mem_triples families a b c).mp
    (List.mem_of_find?_eq_some found)
  have checked := List.find?_some found
  obtain ⟨triangle,shapes⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨ab,ac,bc,left,right⟩ := of_decide_eq_true triangle
  obtain ⟨sameAB,sameAC⟩ := of_decide_eq_true shapes
  exact ⟨member.1,member.2.1,member.2.2,ab,ac,bc,sameAB,sameAC,
    coherent_of_homogeneous slots (family a) (family b) (family c)
      (injective b member.2.1) left right⟩

theorem select_complete [DecidableEq F] [DecidableEq T] [DecidableEq L]
    (slots : List S) (shapes : List T) (shapePositive : 0 < shapes.length)
    (shape : F → T) (family : F → S → L) (families : List F) (distinct : families.Nodup)
    (shapeCovered : ∀ i ∈ families, shape i ∈ shapes)
    (injective : ∀ i ∈ families, ∀ x ∈ slots, ∀ y ∈ slots,
      family i x = family i y → x = y)
    (large : extractionBound shapes.length slots.length ≤ families.length) :
    ∃ triple, select slots shape family families = some triple := by
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc,sameAB,sameAC,coherent⟩ :=
    extract slots shapes shapePositive shape family families distinct shapeCovered injective large
  have checked : selectionCheck slots shape family (a,b,c) = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true
      ⟨ab,ac,bc,coherent.first_last_pattern,coherent.middle_last_pattern⟩,
      decide_eq_true ⟨sameAB,sameAC⟩⟩
  cases found : select slots shape family families with
  | some triple => exact ⟨triple,rfl⟩
  | none =>
    have absent := List.find?_eq_none.mp found (a,b,c)
      ((FiniteHomogeneousTriple.mem_triples families a b c).mpr ⟨ha,hb,hc⟩)
    exact (absent checked).elim

/-- info: 'ModalDistribution.LowerBound.FiniteSlotCloning.extract' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extract

/-- info: 'ModalDistribution.LowerBound.FiniteSlotCloning.select_complete' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms select_complete

end ModalDistribution.LowerBound.FiniteSlotCloning
