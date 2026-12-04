import ModalDistribution.LowerBound.ContinuationKernel.FiniteSeedSummary

/-! # Finite world types transfer seed membership and frontier coverage

A world records its author, which fixed seed worlds belong to its cone, and
which currently sequential participants have their entire authored history
in that cone. Equal sets of these types transfer hereditary cuts, preserving
seed membership and coverage of those participants' current histories.

This statement does not preserve the cuts' own sequentiality at participants
that already equivocated in the ambient history. It is a combinatorial
ingredient for continuation analysis, not a synthesis equivalence.
-/

namespace ModalDistribution.LowerBound.FiniteFrontierTypes

open scoped PreHistory

variable {P E : Type}

def Covers (H : History P E) (p : P) (h : PreHistory P E) : Prop :=
  ∀ w ∈ H.val, w.place = p → w ∈ h

private theorem maximum_rank {A : Type} (rank : A → Nat) (xs : List A)
    (nonempty : ∃ x, x ∈ xs) :
    ∃ top ∈ xs, ∀ x ∈ xs, rank x ≤ rank top := by
  induction xs with
  | nil => obtain ⟨x,impossible⟩ := nonempty; cases impossible
  | cons a xs ih =>
    by_cases more : ∃ x, x ∈ xs
    · obtain ⟨top,member,bound⟩ := ih more
      by_cases larger : rank a ≤ rank top
      · refine ⟨top,List.mem_cons_of_mem _ member,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact larger
        · exact bound x hx
      · refine ⟨a,List.mem_cons_self ..,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_refl _
        · have smaller := bound x hx
          omega
    · refine ⟨a,List.mem_cons_self ..,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_refl _
      · exact (more ⟨x,hx⟩).elim

theorem latest (H : History P E) (p : P) (sequential : isSequential p H.val)
    (present : ∃ w ∈ H.val, w.place = p) :
    ∃ top ∈ H.val, top.place = p ∧ Covers H p (cone top) := by
  classical
  let authors := H.val.toList.filter fun w => decide (w.place = p)
  have nonempty : ∃ w, w ∈ authors := by
    obtain ⟨w,hw,author⟩ := present
    exact ⟨w,List.mem_filter.mpr ⟨mem_toList.mpr hw,decide_eq_true author⟩⟩
  obtain ⟨top,member,bound⟩ := maximum_rank (fun w : World P E => PreHistory.height w.time)
    authors nonempty
  have inHistory : top ∈ H.val := mem_toList.mp (List.mem_filter.mp member).1
  have author : top.place = p := of_decide_eq_true (List.mem_filter.mp member).2
  refine ⟨top,inHistory,author,?_⟩
  intro w hw wp
  rcases sequential w top hw inHistory wp author with before | after | equal
  · exact mem_cone.mpr (Or.inr before)
  · have low := bound w (List.mem_filter.mpr ⟨mem_toList.mpr hw,decide_eq_true wp⟩)
    have high := PreHistory.height_lt_of_accessible after
    omega
  · exact mem_cone.mpr (Or.inl equal)

theorem cone_subset (H : History P E) {w : World P E} (member : w ∈ H.val) :
    cone w ⊆ H.val := by
  intro u hu
  rcases mem_cone.mp hu with rfl | before
  · exact member
  · exact H.time_subset member u before

theorem cone_trans (H : History P E) {w z : World P E}
    (member : z ∈ H.val) (before : w ∈ cone z) : cone w ⊆ cone z :=
  cone_subset (coneHist H z member) before

def Match (F H J : History P E) (w z : World P E) : Prop :=
  w.place = z.place ∧
    (∀ u ∈ F.val, u ∈ cone w ↔ u ∈ cone z) ∧
    (∀ p, isSequential p H.val → (Covers H p (cone w) ↔ Covers J p (cone z)))

structure SameTypes (F H J : History P E) : Prop where
  sequential : ∀ p, isSequential p H.val ↔ isSequential p J.val
  forward : ∀ w ∈ H.val, ∃ z ∈ J.val, Match F H J w z
  backward : ∀ z ∈ J.val, ∃ w ∈ H.val, Match F H J w z

def SameCut (F H J K L : History P E) : Prop :=
  (∀ u ∈ F.val, u ∈ K.val ↔ u ∈ L.val) ∧
    (∀ p, isSequential p H.val → (Covers H p K.val ↔ Covers J p L.val))

/-- Equality of the finite type supports transfers every hereditary cut.
Only ambient-sequential authors' complete-history coverage is preserved. -/
theorem transfer_cut_with_nonempty {F H J : History P E} (same : SameTypes F H J)
    (K : History P E) (within : K.val ⊆ H.val) :
    ∃ L : History P E, L.val ⊆ J.val ∧ SameCut F H J K L ∧
      ((∃ w, w ∈ K.val) → ∃ z, z ∈ L.val) := by
  let selected : World P E → Prop := fun u =>
    ∃ w ∈ K.val, ∃ z ∈ J.val, Match F H J w z ∧ u ∈ cone z
  have downward : ∀ u ∈ J.val, selected u → ∀ t ∈ u.time, selected t := by
    intro u _ chosen t before
    obtain ⟨w,hw,z,hz,matching,member⟩ := chosen
    exact ⟨w,hw,z,hz,matching,(coneHist J z hz).time_subset member t before⟩
  let L := filterHist J selected downward
  have memberL (u : World P E) : u ∈ L.val ↔ u ∈ J.val ∧ selected u := by
    exact mem_filterHist
  have coneL {w z : World P E} (hw : w ∈ K.val) (hz : z ∈ J.val)
      (matching : Match F H J w z) : cone z ⊆ L.val := by
    intro u hu
    exact (memberL u).mpr ⟨cone_subset J hz u hu,w,hw,z,hz,matching,hu⟩
  refine ⟨L,fun u hu => ((memberL u).mp hu).1,⟨?_,?_⟩,?_⟩
  · intro u uf
    constructor
    · intro uk
      obtain ⟨z,hz,matching⟩ := same.forward u (within u uk)
      exact coneL uk hz matching
        u ((matching.2.1 u uf).mp (mem_cone.mpr (Or.inl rfl)))
    · intro ul
      obtain ⟨_,w,hw,z,_,matching,member⟩ := (memberL u).mp ul
      exact cone_subset K hw u ((matching.2.1 u uf).mpr member)
  · intro p seqH
    constructor
    · intro covered
      by_cases present : ∃ w ∈ H.val, w.place = p
      · obtain ⟨top,ht,author,full⟩ := latest H p seqH present
        obtain ⟨z,hz,matching⟩ := same.forward top ht
        have fullJ := (matching.2.2 p seqH).mp full
        intro u hu up
        exact coneL (covered top ht author) hz matching u (fullJ u hu up)
      · intro z hz zp
        obtain ⟨w,hw,matching⟩ := same.backward z hz
        exact (present ⟨w,hw,matching.1.trans zp⟩).elim
    · intro covered
      by_cases present : ∃ z ∈ J.val, z.place = p
      · obtain ⟨top,ht,author,full⟩ := latest J p ((same.sequential p).mp seqH) present
        obtain ⟨_,w,hw,z,hz,matching,member⟩ := (memberL top).mp (covered top ht author)
        have fullZ : Covers J p (cone z) := by
          intro u hu up
          exact cone_trans J hz member u (full u hu up)
        have fullW := (matching.2.2 p seqH).mpr fullZ
        intro u hu up
        exact cone_subset K hw u (fullW u hu up)
      · intro w hw wp
        obtain ⟨z,hz,matching⟩ := same.forward w hw
        exact (present ⟨z,hz,matching.1.symm.trans wp⟩).elim
  · rintro ⟨w,hw⟩
    obtain ⟨z,hz,matching⟩ := same.forward w (within w hw)
    exact ⟨z,coneL hw hz matching z (mem_cone.mpr (Or.inl rfl))⟩

theorem transfer_cut {F H J : History P E} (same : SameTypes F H J)
    (K : History P E) (within : K.val ⊆ H.val) :
    ∃ L : History P E, L.val ⊆ J.val ∧ SameCut F H J K L := by
  obtain ⟨L,withinL,matching,_⟩ := transfer_cut_with_nonempty same K within
  exact ⟨L,withinL,matching⟩

theorem transfer_cut_nonempty {F H J : History P E} (same : SameTypes F H J)
    (K : History P E) (within : K.val ⊆ H.val) (nonempty : ∃ w, w ∈ K.val) :
    ∃ L : History P E, L.val ⊆ J.val ∧ SameCut F H J K L ∧ ∃ z, z ∈ L.val := by
  obtain ⟨L,withinL,matching,preserves⟩ := transfer_cut_with_nonempty same K within
  exact ⟨L,withinL,matching,preserves nonempty⟩

/-- info: 'ModalDistribution.LowerBound.FiniteFrontierTypes.transfer_cut' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transfer_cut

end ModalDistribution.LowerBound.FiniteFrontierTypes
