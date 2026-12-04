import ModalDistribution.LowerBound.ContinuationKernel.FiniteFrontierSimulation

/-! # Whole-continuation simulation from finite frontier states

Any finite extension whose new initial tuples are fixed anchors can be
simulated above another history with the same finite state. Anchor tuples
remain exact; every other new tuple may be replaced by a fresh null tuple.
The result preserves all fixed-anchor graft profiles and frontier types.
-/

namespace ModalDistribution.LowerBound.FiniteFrontierExtension

open FiniteFrontierTypes FiniteSeedSummary
open scoped PreHistory

variable {P E : Type}

theorem SameState.of_members (F H J : History P E)
    (members : ∀ w, w ∈ H.val ↔ w ∈ J.val) : SameState F H J := by
  have sequential (p : P) : isSequential p H.val ↔ isSequential p J.val :=
    ⟨fun seq => isSequential_of_events_in (fun w hw _ => (members w).mpr hw) seq,
      fun seq => isSequential_of_events_in (fun w hw _ => (members w).mp hw) seq⟩
  have coverage (p : P) (K : PreHistory P E) : Covers H p K ↔ Covers J p K :=
    ⟨fun covered w hw author => covered w ((members w).mpr hw) author,
      fun covered w hw author => covered w ((members w).mp hw) author⟩
  have matching (w : World P E) : Match F H J w w :=
    ⟨rfl,fun _ _ => Iff.rfl,fun p _ => coverage p (cone w)⟩
  refine ⟨⟨sequential,?_,?_⟩,⟨sequential,fun w _ => members w,?_⟩,?_⟩
  · intro w hw
    exact ⟨w,(members w).mp hw,matching w⟩
  · intro w hw
    exact ⟨w,(members w).mpr hw,matching w⟩
  · intro u _
    exact ⟨fun barrier z hz author outside => barrier z ((members z).mpr hz) author outside,
      fun barrier z hz author outside => barrier z ((members z).mp hz) author outside⟩
  · intro p
    exact ⟨fun ⟨w,hw,author,outside⟩ => ⟨w,(members w).mp hw,author,outside⟩,
      fun ⟨w,hw,author,outside⟩ => ⟨w,(members w).mpr hw,author,outside⟩⟩

theorem SameState.trans {F H J K : History P E}
    (left : SameState F H J) (right : SameState F J K) : SameState F H K := by
  have matching {w z t : World P E} (first : Match F H J w z) (second : Match F J K z t) :
      Match F H K w t :=
    ⟨first.1.trans second.1,fun u uf => (first.2.1 u uf).trans (second.2.1 u uf),
      fun p seq => (first.2.2 p seq).trans (second.2.2 p ((left.types.sequential p).mp seq))⟩
  refine ⟨⟨fun p => (left.types.sequential p).trans (right.types.sequential p),?_,?_⟩,
    ⟨fun p => (left.summary.sequential p).trans (right.summary.sequential p),
      fun w wf => (left.summary.member w wf).trans (right.summary.member w wf),
      fun w wf => (left.summary.barrier w wf).trans (right.summary.barrier w wf)⟩,
    fun p => (left.outside p).trans (right.outside p)⟩
  · intro w hw
    obtain ⟨z,hz,first⟩ := left.types.forward w hw
    obtain ⟨t,ht,second⟩ := right.types.forward z hz
    exact ⟨t,ht,matching first second⟩
  · intro t ht
    obtain ⟨z,hz,second⟩ := right.types.backward t ht
    obtain ⟨w,hw,first⟩ := left.types.backward z hz
    exact ⟨w,hw,matching first second⟩

theorem SameState.symm {F H J : History P E} (same : SameState F H J) : SameState F J H := by
  have reverse {w z : World P E} (matching : Match F H J w z) : Match F J H z w :=
    ⟨matching.1.symm,fun u uf => (matching.2.1 u uf).symm,
      fun p seq => (matching.2.2 p ((same.types.sequential p).mpr seq)).symm⟩
  refine ⟨⟨fun p => (same.types.sequential p).symm,?_,?_⟩,
    ⟨fun p => (same.summary.sequential p).symm,fun u uf => (same.summary.member u uf).symm,
      fun u uf => (same.summary.barrier u uf).symm⟩,
    fun p => (same.outside p).symm⟩
  · intro z hz
    obtain ⟨w,hw,matching⟩ := same.types.backward z hz
    exact ⟨w,hw,reverse matching⟩
  · intro w hw
    obtain ⟨z,hz,matching⟩ := same.types.forward w hw
    exact ⟨z,hz,reverse matching⟩

private theorem minimum_rank {A : Type} (rank : A → Nat) (xs : List A)
    (nonempty : ∃ x, x ∈ xs) : ∃ bottom ∈ xs, ∀ x ∈ xs, rank bottom ≤ rank x := by
  induction xs with
  | nil => obtain ⟨x,impossible⟩ := nonempty; cases impossible
  | cons a xs ih =>
    by_cases more : ∃ x, x ∈ xs
    · obtain ⟨bottom,member,bound⟩ := ih more
      by_cases lower : rank a ≤ rank bottom
      · refine ⟨a,List.mem_cons_self ..,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_refl _
        · exact Nat.le_trans lower (bound x hx)
      · refine ⟨bottom,List.mem_cons_of_mem _ member,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact bound x hx
    · refine ⟨a,List.mem_cons_self ..,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_refl _
      · exact (more ⟨x,hx⟩).elim

private theorem filter_length_mono {A : Type} (xs : List A) (small large : A → Prop)
    [DecidablePred small] [DecidablePred large] (included : ∀ x, small x → large x) :
    (xs.filter fun x => decide (small x)).length ≤ (xs.filter fun x => decide (large x)).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    by_cases hs : small x <;> by_cases hl : large x
    · simpa [hs,hl] using Nat.succ_le_succ ih
    · exact (hl (included x hs)).elim
    · simpa [hs,hl] using Nat.le_trans ih (Nat.le_succ _)
    · simpa [hs,hl] using ih

private theorem filter_length_strict {A : Type} (xs : List A) (small large : A → Prop)
    [DecidablePred small] [DecidablePred large] (included : ∀ x, small x → large x)
    (strict : ∃ x ∈ xs, large x ∧ ¬ small x) :
    (xs.filter fun x => decide (small x)).length < (xs.filter fun x => decide (large x)).length := by
  induction xs with
  | nil => obtain ⟨x,impossible,_⟩ := strict; cases impossible
  | cons x xs ih =>
    obtain ⟨y,member,largeY,smallY⟩ := strict
    rcases List.mem_cons.mp member with rfl | member
    · have bound := filter_length_mono xs small large included
      simpa [largeY,smallY] using Nat.lt_succ_of_le bound
    · have lower := ih ⟨y,member,largeY,smallY⟩
      by_cases hs : small x <;> by_cases hl : large x
      · simpa [hs,hl] using Nat.succ_lt_succ lower
      · exact (hl (included x hs)).elim
      · simpa [hs,hl] using Nat.lt_trans lower (Nat.lt_succ_self _)
      · simpa [hs,hl] using lower

variable [DecidableEq (World P E)]

def missing (K H : History P E) : List (World P E) :=
  K.val.toList.filter fun w => decide (w ∉ H.val.toList)

theorem mem_missing {K H : History P E} {w : World P E} :
    w ∈ missing K H ↔ w ∈ K.val ∧ w ∉ H.val := by
  simp only [missing,List.mem_filter,decide_eq_true_eq,mem_toList]

theorem first_missing {K H : History P E} (nonempty : ∃ w, w ∈ missing K H) :
    ∃ w ∈ K.val, w ∉ H.val ∧ w.time ⊆ H.val := by
  obtain ⟨w,hw,minimal⟩ := minimum_rank (fun w : World P E => PreHistory.height w.time)
    (missing K H) nonempty
  obtain ⟨inK,outside⟩ := mem_missing.mp hw
  refine ⟨w,inK,outside,?_⟩
  intro u before
  by_cases old : u ∈ H.val
  · exact old
  · have lower := minimal u (mem_missing.mpr ⟨K.time_subset inK u before,old⟩)
    have strict := PreHistory.height_lt_of_accessible before
    omega

theorem missing_add_lt {Target H K : History P E} {p : P} {label : MaybeEvent E}
    (_within : K.val ⊆ H.val) (fresh : (p,label,K.val) ∉ H.val)
    (member : (p,label,K.val) ∈ Target.val) :
    (missing Target (add H K p label)).length < (missing Target H).length := by
  unfold missing
  apply filter_length_strict
  · intro w absent prior
    exact absent (mem_toList.mpr (subset_add H K p label w (mem_toList.mp prior)))
  · refine ⟨(p,label,K.val),mem_toList.mpr member,?_,?_⟩
    · exact fun old => fresh (mem_toList.mp old)
    · intro absent
      exact absent (mem_toList.mpr (new_mem H K p label))

/-- All newly generated tuples are either exact anchors or nulls. -/
def NullExtension (F H K : History P E) : Prop :=
  H.val ⊆ K.val ∧ ∀ w ∈ K.val, w ∉ H.val → w ∈ F.val ∨ w.event = †

omit [DecidableEq (World P E)] in
theorem NullExtension.trans {F H J K : History P E}
    (first : NullExtension F H J) (second : NullExtension F J K) : NullExtension F H K := by
  refine ⟨fun w hw => second.1 w (first.1 w hw),?_⟩
  intro w hw fresh
  by_cases middle : w ∈ J.val
  · exact first.2 w middle fresh
  · exact second.2 w hw middle

private theorem simulate_extension_bounded (F Target : History P E) (fuel : Nat) :
    ∀ H J : History P E, SameState F H J → H.val ⊆ Target.val →
      (∀ w ∈ Target.val, w ∉ H.val → w ∈ F.val ∨ ∃ u, u ∈ w.time) →
      (missing Target H).length ≤ fuel →
      ∃ L : History P E, SameState F Target L ∧ NullExtension F J L := by
  induction fuel with
  | zero =>
    intro H J same subset initial bound
    have equal : ∀ w, w ∈ Target.val ↔ w ∈ H.val := by
      intro w
      refine ⟨?_,subset w⟩
      intro member
      by_cases old : w ∈ H.val
      · exact old
      · have inside := mem_missing.mpr ⟨member,old⟩
        have positive : 0 < (missing Target H).length := List.length_pos_of_mem inside
        omega
    exact ⟨J,(SameState.of_members F Target H equal).trans same,
      fun _ hw => hw,fun _ _ impossible => (impossible ‹_›).elim⟩
  | succ fuel ih =>
    intro H J same subset initial bound
    by_cases more : ∃ w, w ∈ missing Target H
    · obtain ⟨w,member,fresh,past⟩ := first_missing more
      let K : History P E := ⟨w.time,Target.time_hered member⟩
      have triple : (w.place,w.event,K.val) = w := rfl
      have freshTriple : (w.place,w.event,K.val) ∉ H.val := triple ▸ fresh
      let H' := add H K w.place w.event
      have subset' : H'.val ⊆ Target.val := by
        intro z hz
        rcases (mem_add past).mp hz with old | equal
        · exact subset z old
        · exact equal.symm ▸ member
      have initial' : ∀ z ∈ Target.val, z ∉ H'.val → z ∈ F.val ∨ ∃ u, u ∈ z.time := by
        intro z hz fresh'
        exact initial z hz (fun old => fresh' (subset_add H K w.place w.event z old))
      have smaller := missing_add_lt past freshTriple (triple ▸ member)
      have fuel' : (missing Target H').length ≤ fuel := by
        change (missing Target (add H K w.place w.event)).length ≤ fuel
        omega
      by_cases anchor : w ∈ F.val
      · obtain ⟨withinJ,freshJ,step⟩ := simulate_seed same past freshTriple (triple ▸ anchor)
        let J' := add J K w.place w.event
        obtain ⟨L,matching,extension⟩ := ih H' J' step subset' initial' fuel'
        refine ⟨L,matching,NullExtension.trans ?_ extension⟩
        refine ⟨subset_add J K w.place w.event,?_⟩
        intro z hz absent
        have equal := ((mem_add withinJ).mp hz).resolve_left absent
        exact Or.inl (equal.symm ▸ anchor)
      · have nonempty : ∃ u, u ∈ K.val := (initial w member fresh).resolve_left anchor
        obtain ⟨K',withinJ,_,_,step⟩ := simulate_nonseed same past nonempty freshTriple
          (triple ▸ anchor) († : MaybeEvent E)
        let J' := add J K' w.place †
        obtain ⟨L,matching,extension⟩ := ih H' J' step subset' initial' fuel'
        refine ⟨L,matching,NullExtension.trans ?_ extension⟩
        refine ⟨subset_add J K' w.place †,?_⟩
        intro z hz absent
        have equal := ((mem_add withinJ).mp hz).resolve_left absent
        exact Or.inr (by rw [equal]; rfl)
    · have equal : ∀ w, w ∈ Target.val ↔ w ∈ H.val := by
        intro w
        refine ⟨?_,subset w⟩
        intro member
        by_cases old : w ∈ H.val
        · exact old
        · exact (more ⟨w,mem_missing.mpr ⟨member,old⟩⟩).elim
      exact ⟨J,(SameState.of_members F Target H equal).trans same,
        fun _ hw => hw,fun _ _ impossible => (impossible ‹_›).elim⟩

/-- Whole-cone-preserving continuation simulation. No depth or size cutoff is
assumed for the finite source extension. -/
theorem simulate_extension {F H J Target : History P E}
    (same : SameState F H J) (subset : H.val ⊆ Target.val)
    (initial : ∀ w ∈ Target.val, w ∉ H.val → w ∈ F.val ∨ ∃ u, u ∈ w.time) :
    ∃ L : History P E, SameState F Target L ∧ NullExtension F J L :=
  simulate_extension_bounded F Target (missing Target H).length H J same subset initial
    (Nat.le_refl _)

/-- info: 'ModalDistribution.LowerBound.FiniteFrontierExtension.simulate_extension' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simulate_extension

end ModalDistribution.LowerBound.FiniteFrontierExtension
