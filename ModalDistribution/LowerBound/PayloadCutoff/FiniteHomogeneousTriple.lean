import ModalDistribution.LowerBound.SyntaxTransport.HonestConeFinite

/-! # An explicit finite bound for a pair-homogeneous triple

The coloring may be directed. The three selected vertices are ordered, and
their three forward edges have one color. The bound follows by repeatedly
retaining a largest color class, then applying the finite pigeonhole
principle to the colors of the selected rows. All search functions are
ordinary terminating list computations.
-/

namespace ModalDistribution.LowerBound.FiniteHomogeneousTriple

variable {A C : Type}

def fanBound (colors : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => 1 + colors * fanBound colors k

def bound (colors : Nat) : Nat := fanBound colors (colors + 1)

theorem fanBound_positive (colors k : Nat) : 0 < fanBound colors k := by
  cases k <;> simp only [fanBound] <;> omega

private theorem filter_partition [DecidableEq C] (xs : List A) (f : A → C) (c : C) :
    xs.length = (xs.filter fun x => decide (f x = c)).length +
      (xs.filter fun x => decide (f x ≠ c)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases equal : f x = c
    · simpa [List.filter_cons,equal,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using congrArg Nat.succ ih
    · simpa [List.filter_cons,equal,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using congrArg Nat.succ ih

/-- A covering list of colors bounds the list length by the common bound
on all its color classes. Duplicate colors are harmless. -/
theorem length_le_fibers [DecidableEq C] (colors : List C) (xs : List A)
    (f : A → C) (k : Nat) (covered : ∀ x ∈ xs, f x ∈ colors)
    (small : ∀ c ∈ colors, (xs.filter fun x => decide (f x = c)).length ≤ k) :
    xs.length ≤ colors.length * k := by
  induction colors generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons x xs => exact (List.not_mem_nil (covered x (List.mem_cons_self ..))).elim
  | cons c colors ih =>
    let rest := xs.filter fun x => decide (f x ≠ c)
    have coveredRest : ∀ x ∈ rest, f x ∈ colors := by
      intro x member
      obtain ⟨inside,different⟩ := List.mem_filter.mp member
      rcases List.mem_cons.mp (covered x inside) with equal | member
      · exact ((of_decide_eq_true different) equal).elim
      · exact member
    have smallRest : ∀ d ∈ colors, (rest.filter fun x => decide (f x = d)).length ≤ k := by
      intro d member
      exact Nat.le_trans
        ((List.Sublist.filter (fun x => decide (f x = d))
          (List.filter_sublist (p := fun x => decide (f x ≠ c)))).length_le)
        (small d (List.mem_cons_of_mem _ member))
    have count := ih rest coveredRest smallRest
    have own := small c (List.mem_cons_self ..)
    have partition := filter_partition xs f c
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    dsimp only [rest] at count
    omega

theorem large_fiber [DecidableEq C] (colors : List C) (xs : List A)
    (f : A → C) (k : Nat) (positive : 0 < k) (colorPositive : 0 < colors.length)
    (covered : ∀ x ∈ xs, f x ∈ colors) (large : colors.length * k ≤ xs.length) :
    ∃ c ∈ colors, k ≤ (xs.filter fun x => decide (f x = c)).length := by
  classical
  apply Classical.byContradiction
  intro none
  have small : ∀ c ∈ colors, (xs.filter fun x => decide (f x = c)).length ≤ k - 1 := by
    intro c member
    have notLarge : ¬ k ≤ (xs.filter fun x => decide (f x = c)).length :=
      fun large => none ⟨c,member,large⟩
    omega
  have count := length_le_fibers colors xs f (k - 1) covered small
  have strict : colors.length * (k - 1) < colors.length * k :=
    Nat.mul_lt_mul_of_pos_left (by omega) colorPositive
  omega

structure Fan (paint : A → A → C) (rows : List (A × C)) (last : A) : Prop where
  ordered : rows.Pairwise fun x y => x.1 ≠ y.1 ∧ paint x.1 y.1 = x.2
  terminal : ∀ x ∈ rows, x.1 ≠ last ∧ paint x.1 last = x.2

/-- An explicit reservoir bound produces as many monochromatic forward
rows as requested, with a final vertex after every row. -/
theorem fan [DecidableEq C] (paint : A → A → C) (colors : List C) (k : Nat)
    (xs : List A) (distinct : xs.Nodup)
    (covered : ∀ a ∈ xs, ∀ b ∈ xs, paint a b ∈ colors)
    (large : fanBound colors.length k ≤ xs.length) :
    ∃ rows last, rows.length = k ∧ last ∈ xs ∧
      (∀ row ∈ rows, row.1 ∈ xs ∧ row.2 ∈ colors) ∧ Fan paint rows last := by
  induction k generalizing xs with
  | zero =>
    have nonempty : 0 < xs.length := Nat.lt_of_lt_of_le (fanBound_positive _ _) large
    obtain ⟨last,member⟩ := List.exists_mem_of_length_pos nonempty
    exact ⟨[],last,rfl,member,by simp,⟨List.Pairwise.nil,by simp⟩⟩
  | succ k ih =>
    cases xs with
    | nil => exact (Nat.not_le_of_lt (fanBound_positive _ _) large).elim
    | cons a xs =>
      have nd := List.nodup_cons.mp distinct
      have colorPositive : 0 < colors.length :=
        List.length_pos_of_mem (covered a (List.mem_cons_self ..) a (List.mem_cons_self ..))
      have enough : colors.length * fanBound colors.length k ≤ xs.length := by
        simp only [fanBound,List.length_cons] at large
        omega
      obtain ⟨c,hc,big⟩ := large_fiber colors xs (paint a) (fanBound colors.length k)
        (fanBound_positive _ _) colorPositive
        (fun b hb => covered a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb)) enough
      let rest := xs.filter fun b => decide (paint a b = c)
      have fromRest {b : A} (member : b ∈ rest) : b ∈ xs ∧ paint a b = c := by
        obtain ⟨hb,checked⟩ := List.mem_filter.mp member
        exact ⟨hb,of_decide_eq_true checked⟩
      obtain ⟨rows,last,length,member,inside,fan⟩ := ih rest (nd.2.filter _)
        (fun b hb d hd => covered b (List.mem_cons_of_mem _ (fromRest hb).1)
          d (List.mem_cons_of_mem _ (fromRest hd).1)) big
      refine ⟨(a,c)::rows,last,by simp only [List.length_cons,length],
        List.mem_cons_of_mem _ (fromRest member).1,?_,?_,?_⟩
      · intro row present
        rcases List.mem_cons.mp present with rfl | present
        · exact ⟨List.mem_cons_self ..,hc⟩
        · exact ⟨List.mem_cons_of_mem _ (fromRest (inside row present).1).1,(inside row present).2⟩
      · apply List.pairwise_cons.mpr
        refine ⟨?_,fan.ordered⟩
        intro row present
        have old := fromRest (inside row present).1
        refine ⟨?_,old.2⟩
        intro equal
        apply nd.1
        change a = row.1 at equal
        rw [equal]
        exact old.1
      · intro row present
        rcases List.mem_cons.mp present with rfl | present
        · refine ⟨?_,(fromRest member).2⟩
          intro equal
          apply nd.1
          change a = last at equal
          rw [equal]
          exact (fromRest member).1
        · exact fan.terminal row present

private theorem repeated_pair [DecidableEq C] {R : (A × C) → (A × C) → Prop}
    (rows : List (A × C)) (colors : List C) (ordered : rows.Pairwise R)
    (covered : ∀ row ∈ rows, row.2 ∈ colors) (long : colors.length < rows.length) :
    ∃ x ∈ rows, ∃ y ∈ rows, R x y ∧ x.2 = y.2 := by
  induction rows generalizing colors with
  | nil => simp at long
  | cons x rows ih =>
    have pw := List.pairwise_cons.mp ordered
    by_cases repeated : ∃ y ∈ rows, y.2 = x.2
    · obtain ⟨y,member,equal⟩ := repeated
      exact ⟨x,List.mem_cons_self ..,y,List.mem_cons_of_mem _ member,pw.1 y member,equal.symm⟩
    · have headColor := covered x (List.mem_cons_self ..)
      have remaining : ∀ row ∈ rows, row.2 ∈ colors.erase x.2 := by
        intro row member
        have different : row.2 ≠ x.2 := fun equal => repeated ⟨row,member,equal⟩
        exact (List.mem_erase_of_ne different).mpr (covered row (List.mem_cons_of_mem _ member))
      have shorter := List.length_erase_of_mem headColor
      have nonempty := List.length_pos_of_mem headColor
      have tailLong : (colors.erase x.2).length < rows.length := by
        simp only [List.length_cons] at long
        omega
      obtain ⟨a,ha,b,hb,related,equal⟩ := ih (colors.erase x.2) pw.2 remaining tailLong
      exact ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb,related,equal⟩

/-- Three distinct vertices with equal colors on their three forward
edges. The bound is independent of the vertex type. -/
theorem exists_triple [DecidableEq C] (paint : A → A → C)
    (colors : List C) (xs : List A) (distinct : xs.Nodup)
    (covered : ∀ a ∈ xs, ∀ b ∈ xs, paint a b ∈ colors)
    (large : bound colors.length ≤ xs.length) :
    ∃ a ∈ xs, ∃ b ∈ xs, ∃ c ∈ xs, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      paint a b = paint a c ∧ paint a b = paint b c := by
  obtain ⟨rows,last,length,lastMember,inside,fan⟩ :=
    fan paint colors (colors.length + 1) xs distinct covered large
  obtain ⟨a,ha,b,hb,related,equal⟩ := repeated_pair rows colors fan.ordered
    (fun row member => (inside row member).2) (by omega)
  exact ⟨a.1,(inside a ha).1,b.1,(inside b hb).1,last,lastMember,
    related.1,(fan.terminal a ha).1,(fan.terminal b hb).1,
    related.2.trans (fan.terminal a ha).2.symm,
    related.2.trans (equal.trans (fan.terminal b hb).2.symm)⟩

def triples (xs : List A) : List (A × A × A) :=
  xs.flatMap fun a => xs.flatMap fun b => xs.map fun c => (a,b,c)

theorem mem_triples (xs : List A) (a b c : A) :
    (a,b,c) ∈ triples xs ↔ a ∈ xs ∧ b ∈ xs ∧ c ∈ xs := by
  constructor
  · intro member
    obtain ⟨x,hx,member⟩ := List.mem_flatMap.mp member
    obtain ⟨y,hy,member⟩ := List.mem_flatMap.mp member
    obtain ⟨z,hz,equal⟩ := List.mem_map.mp member
    cases equal
    exact ⟨hx,hy,hz⟩
  · rintro ⟨ha,hb,hc⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨c,hc,rfl⟩⟩⟩

def triangleCheck [DecidableEq A] [DecidableEq C] (paint : A → A → C) (triple : A × A × A) : Bool :=
  decide (triple.1 ≠ triple.2.1 ∧ triple.1 ≠ triple.2.2 ∧ triple.2.1 ≠ triple.2.2 ∧
    paint triple.1 triple.2.1 = paint triple.1 triple.2.2 ∧
    paint triple.1 triple.2.1 = paint triple.2.1 triple.2.2)

def findTriple [DecidableEq A] [DecidableEq C] (paint : A → A → C) (xs : List A) : Option (A × A × A) :=
  (triples xs).find? (triangleCheck paint)

theorem findTriple_sound [DecidableEq A] [DecidableEq C] (paint : A → A → C) (xs : List A)
    {a b c : A} (found : findTriple paint xs = some (a,b,c)) :
    a ∈ xs ∧ b ∈ xs ∧ c ∈ xs ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      paint a b = paint a c ∧ paint a b = paint b c := by
  have members := (mem_triples xs a b c).mp (List.mem_of_find?_eq_some found)
  have checked := List.find?_some found
  exact ⟨members.1,members.2.1,members.2.2,of_decide_eq_true checked⟩

theorem findTriple_complete [DecidableEq A] [DecidableEq C] (paint : A → A → C)
    (colors : List C) (xs : List A) (distinct : xs.Nodup)
    (covered : ∀ a ∈ xs, ∀ b ∈ xs, paint a b ∈ colors)
    (large : bound colors.length ≤ xs.length) :
    ∃ triple, findTriple paint xs = some triple := by
  obtain ⟨a,ha,b,hb,c,hc,different,ac,bc,left,right⟩ :=
    exists_triple paint colors xs distinct covered large
  cases found : findTriple paint xs with
  | some triple => exact ⟨triple,rfl⟩
  | none =>
    have absent := List.find?_eq_none.mp found (a,b,c) ((mem_triples xs a b c).mpr ⟨ha,hb,hc⟩)
    exact (absent (decide_eq_true ⟨different,ac,bc,left,right⟩)).elim

/-- info: 'ModalDistribution.LowerBound.FiniteHomogeneousTriple.exists_triple' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_triple

/-- info: 'ModalDistribution.LowerBound.FiniteHomogeneousTriple.findTriple_complete' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms findTriple_complete

end ModalDistribution.LowerBound.FiniteHomogeneousTriple
