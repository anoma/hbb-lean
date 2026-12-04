import ModalDistribution.LowerBound.SyntaxTransport.HistoryListAutomorphism

/-! # Bounded list encodings for finite hereditary seeds

Every finite family of predecessor lists supported by a finite list of worlds
can be sent to lists of uniformly bounded length by one membership-preserving
permutation of all raw lists. Different raw lists remain different.
-/

namespace ModalDistribution.LowerBound.FiniteSeedEncoding

open HistoryListAutomorphism

universe u
variable {A : Type u}

noncomputable def swap (a b x : A) : A := by
  classical
  exact if x = a then b else if x = b then a else x

theorem swap_self (a b : A) : swap a b a = b := by
  classical
  simp [swap]

theorem swap_other (a b : A) : swap a b b = a := by
  classical
  by_cases eq : a = b
  · subst b; exact swap_self a a
  · simp [swap,Ne.symm eq]

theorem swap_fixed (a b x : A) (left : x ≠ a) (right : x ≠ b) : swap a b x = x := by
  classical
  simp [swap,left,right]

theorem swap_twice (a b x : A) : swap a b (swap a b x) = x := by
  classical
  by_cases left : x = a
  · subst x; rw [swap_self,swap_other]
  by_cases right : x = b
  · subst x; rw [swap_other,swap_self]
  · rw [swap_fixed a b x left right,swap_fixed a b x left right]

def refl : ListIso A := ⟨⟨id,id,fun _ => rfl,fun _ => rfl⟩,fun _ _ => Iff.rfl⟩

def compose (f g : ListIso A) : ListIso A where
  equiv := {
    toFun := fun xs => g.equiv.toFun (f.equiv.toFun xs)
    invFun := fun xs => f.equiv.invFun (g.equiv.invFun xs)
    left_inv := fun xs => by dsimp; rw [g.equiv.left_inv _,f.equiv.left_inv _]
    right_inv := fun xs => by dsimp; rw [f.equiv.right_inv _,g.equiv.right_inv _] }
  mem := fun a xs => (g.mem a _).trans (f.mem a xs)

noncomputable def swapLists (xs ys : List A) (same : ∀ a, a ∈ xs ↔ a ∈ ys) : ListIso A where
  equiv := ⟨swap xs ys,swap xs ys,swap_twice xs ys,swap_twice xs ys⟩
  mem := by
    intro a zs
    classical
    change a ∈ swap xs ys zs ↔ a ∈ zs
    by_cases left : zs = xs
    · subst zs
      rw [swap_self]
      exact (same a).symm
    by_cases right : zs = ys
    · subst zs
      rw [swap_other]
      exact same a
    · rw [swap_fixed xs ys zs left right]

/-- A finite injective membership-preserving partial map extends to a
permutation of all lists preserving membership. -/
theorem extend_partial (inputs : List (List A)) (target : List A → List A)
    (injective : ∀ xs ∈ inputs, ∀ ys ∈ inputs, target xs = target ys → xs = ys)
    (same : ∀ xs ∈ inputs, ∀ a, a ∈ target xs ↔ a ∈ xs) :
    ∃ f : ListIso A, ∀ xs ∈ inputs, f.equiv.toFun xs = target xs := by
  classical
  induction inputs with
  | nil => exact ⟨refl,by simp⟩
  | cons xs rest ih =>
    obtain ⟨f,agrees⟩ := ih
      (fun as ha bs hb => injective as (List.mem_cons_of_mem _ ha)
        bs (List.mem_cons_of_mem _ hb))
      (fun as ha => same as (List.mem_cons_of_mem _ ha))
    by_cases old : xs ∈ rest
    · exact ⟨f,fun ys hy => (List.mem_cons.mp hy).elim
        (fun eq => eq ▸ agrees xs old) (agrees ys)⟩
    · let g := swapLists (f.equiv.toFun xs) (target xs)
        (fun a => (f.mem a xs).trans (same xs (List.mem_cons_self ..) a).symm)
      refine ⟨compose f g,?_⟩
      intro ys hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact swap_self _ _
      · change swap (f.equiv.toFun xs) (target xs) (f.equiv.toFun ys) = target ys
        rw [swap_fixed,agrees ys hy]
        · intro eq
          have equal : ys = xs := (f.equiv.left_inv ys).symm.trans
            ((congrArg f.equiv.invFun eq).trans (f.equiv.left_inv xs))
          exact old (equal ▸ hy)
        · intro eq
          have equal := injective ys (List.mem_cons_of_mem _ hy) xs
            (List.mem_cons_self ..) ((agrees ys hy).symm.trans eq)
          exact old (equal ▸ hy)

noncomputable def base (nodes xs : List A) : List A := by
  classical
  exact nodes.filter (fun a => decide (a ∈ xs))

noncomputable def index (inputs : List A) (x : A) : Nat := by
  classical
  exact match inputs with
  | [] => 0
  | a :: rest => if x = a then 0 else index rest x + 1

noncomputable def encode (nodes : List A) (inputs : List (List A)) (xs : List A) : List A := by
  classical
  exact match xs with
  | [] => []
  | a :: rest => base nodes (a :: rest) ++
      List.replicate (nodes.length - (base nodes (a :: rest)).length + index inputs (a :: rest)) a

theorem base_mem (nodes xs : List A) (a : A) :
    a ∈ base nodes xs ↔ a ∈ nodes ∧ a ∈ xs := by
  classical
  simp [base]

theorem base_length (nodes xs : List A) : (base nodes xs).length ≤ nodes.length := by
  classical
  exact List.length_filter_le _ _

theorem encode_mem (nodes : List A) (inputs : List (List A)) (xs : List A)
    (covered : ∀ a ∈ xs, a ∈ nodes) (a : A) :
    a ∈ encode nodes inputs xs ↔ a ∈ xs := by
  classical
  cases xs with
  | nil => rfl
  | cons b rest =>
    simp only [encode,List.mem_append]
    constructor
    · rintro (before | repeated)
      · exact ((base_mem nodes _ a).mp before).2
      · obtain rfl := List.eq_of_mem_replicate repeated
        exact List.mem_cons_self
    · intro member
      exact Or.inl ((base_mem nodes _ a).mpr ⟨covered a member,member⟩)

theorem encode_length (nodes : List A) (inputs : List (List A)) (a : A) (rest : List A) :
    (encode nodes inputs (a :: rest)).length = nodes.length + index inputs (a :: rest) := by
  classical
  simp only [encode,List.length_append,List.length_replicate]
  have bound := base_length nodes (a :: rest)
  omega

theorem index_injective (xs : List A) {a b : A}
    (ha : a ∈ xs) (hb : b ∈ xs) (eq : index xs a = index xs b) : a = b := by
  classical
  induction xs with
  | nil => cases ha
  | cons c rest ih =>
    by_cases ac : a = c
    · subst a
      by_cases bc : b = c
      · exact bc.symm
      · simp [index,bc] at eq
    · by_cases bc : b = c
      · subst b
        simp [index,ac] at eq
      · apply ih ((List.mem_cons.mp ha).resolve_left ac)
          ((List.mem_cons.mp hb).resolve_left bc)
        simpa [index,ac,bc] using eq

theorem index_lt_length (xs : List A) {a : A} (ha : a ∈ xs) : index xs a < xs.length := by
  classical
  induction xs with
  | nil => cases ha
  | cons b rest ih =>
    by_cases eq : a = b
    · subst a; simp [index]
    · have smaller := ih ((List.mem_cons.mp ha).resolve_left eq)
      simp only [index,if_neg eq,List.length_cons]
      omega

theorem encode_injective (nodes : List A) (inputs : List (List A))
    (covered : ∀ xs ∈ inputs, ∀ a ∈ xs, a ∈ nodes)
    {xs ys : List A} (hx : xs ∈ inputs) (hy : ys ∈ inputs)
    (eq : encode nodes inputs xs = encode nodes inputs ys) : xs = ys := by
  classical
  cases xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons a rest =>
      have present := (encode_mem nodes inputs (a :: rest) (covered _ hy) a).mpr
        (List.mem_cons_self ..)
      rw [← eq] at present
      cases present
  | cons a rest =>
    cases ys with
    | nil =>
      have present := (encode_mem nodes inputs (a :: rest) (covered _ hx) a).mpr
        (List.mem_cons_self ..)
      rw [eq] at present
      cases present
    | cons b tail =>
      have length := congrArg List.length eq
      rw [encode_length,encode_length] at length
      exact index_injective inputs hx hy (by omega)

/-- An explicit bound suffices simultaneously for every selected raw list.
The construction is a bijection on all lists, including unselected lists. -/
theorem bounded_lists (nodes : List A) (inputs : List (List A))
    (covered : ∀ xs ∈ inputs, ∀ a ∈ xs, a ∈ nodes) :
    ∃ f : ListIso A, ∀ xs ∈ inputs,
      (f.equiv.toFun xs).length ≤ nodes.length + inputs.length := by
  classical
  obtain ⟨f,agrees⟩ := extend_partial inputs (encode nodes inputs)
    (fun _ hx _ hy => encode_injective nodes inputs covered hx hy)
    (fun xs hx => encode_mem nodes inputs xs (covered xs hx))
  refine ⟨f,?_⟩
  intro xs hx
  rw [agrees xs hx]
  cases xs with
  | nil => exact Nat.zero_le _
  | cons a rest =>
    rw [encode_length]
    exact Nat.add_le_add_left (Nat.le_of_lt (index_lt_length inputs hx)) _

/-- Apply the list bound to all strict pasts of a finite downward-closed
family of worlds. The bound is twice the supplied family's length. -/
theorem bounded_seed_pasts {P E : Type} (nodes : List (World P E))
    (closed : ∀ w ∈ nodes, ∀ t ∈ w.time, t ∈ nodes) :
    ∃ f : ListIso (World P E), ∀ w ∈ nodes,
      ((world f w).time.toList).length ≤ 2 * nodes.length := by
  let inputs := nodes.map (fun w => w.time.toList)
  obtain ⟨f,bounded⟩ := bounded_lists nodes inputs (by
    intro xs hx t ht
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    exact closed w hw t (mem_toList.mp ht))
  refine ⟨f,?_⟩
  intro w hw
  have bound := bounded w.time.toList (List.mem_map.mpr ⟨w,hw,rfl⟩)
  have length : ((world f w).time.toList).length = (f.equiv.toFun w.time.toList).length := by
    rcases w with ⟨p,e,h⟩
    cases h with
    | mk xs => simp [world,forward,PreHistory.toList]
  rw [length]
  have inputLength : inputs.length = nodes.length := by simp [inputs]
  omega

/-- info: 'ModalDistribution.LowerBound.FiniteSeedEncoding.bounded_seed_pasts' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bounded_seed_pasts

end ModalDistribution.LowerBound.FiniteSeedEncoding
