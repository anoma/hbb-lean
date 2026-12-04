import ModalDistribution.LowerBound.ContinuationKernel.FiniteFrontierExtension

/-! # Exact updates when an existing seed world is added

One extra bit per participant records whether that participant has a tuple
outside the fixed seed history. Together with the seed membership bits,
these bits decide whether an exact seed past covers an author's old tuples.
-/

namespace ModalDistribution.LowerBound.FiniteFrontierExtension

open FiniteFrontierTypes FiniteSeedSummary
open scoped PreHistory

variable {P E : Type}

def HasOutside (F H : History P E) (p : P) : Prop :=
  ∃ w ∈ H.val, w.place = p ∧ w ∉ F.val

def SameOutside (F H J : History P E) : Prop :=
  ∀ p, HasOutside F H p ↔ HasOutside F J p

theorem covers_seed_iff (F H K : History P E) (within : K.val ⊆ F.val) (p : P) :
    Covers H p K.val ↔
      ¬ HasOutside F H p ∧ ∀ w ∈ F.val, w ∈ H.val → w.place = p → w ∈ K.val := by
  constructor
  · intro covered
    refine ⟨?_,fun w _ hw author => covered w hw author⟩
    rintro ⟨w,hw,author,outside⟩
    exact outside (within w (covered w hw author))
  · rintro ⟨none,covered⟩ w hw author
    by_cases wf : w ∈ F.val
    · exact covered w wf hw author
    · exact (none ⟨w,hw,author,wf⟩).elim

theorem same_seed_cut {F H J K : History P E}
    (same : SameSummary F H J) (outside : SameOutside F H J)
    (within : K.val ⊆ F.val) : SameCut F H J K K := by
  refine ⟨fun _ _ => Iff.rfl,?_⟩
  intro p _
  rw [covers_seed_iff F H K within p,covers_seed_iff F J K within p]
  apply and_congr (not_congr (outside p))
  constructor
  · intro covered w wf wj author
    exact covered w wf ((same.member w wf).mpr wj) author
  · intro covered w wf wh author
    exact covered w wf ((same.member w wf).mp wh) author

/-- The extra outside-author bits update by a single disjunction for a
fresh non-seed action. -/
theorem outside_add_iff {F H K : History P E} {p q : P} {label : MaybeEvent E}
    (within : K.val ⊆ H.val) (outside : (p,label,K.val) ∉ F.val) :
    HasOutside F (add H K p label) q ↔ HasOutside F H q ∨ p = q := by
  constructor
  · rintro ⟨w,hw,author,fresh⟩
    rcases (mem_add within).mp hw with old | rfl
    · exact Or.inl ⟨w,old,author,fresh⟩
    · exact Or.inr author
  · intro source
    rcases source with ⟨w,hw,author,fresh⟩ | equal
    · exact ⟨w,subset_add H K p label w hw,author,fresh⟩
    · exact ⟨(p,label,K.val),new_mem H K p label,equal,outside⟩

theorem sameOutside_add {F H J K L : History P E} {p : P} {left right : MaybeEvent E}
    (same : SameOutside F H J)
    (withinK : K.val ⊆ H.val) (withinL : L.val ⊆ J.val)
    (outsideH : (p,left,K.val) ∉ F.val) (outsideJ : (p,right,L.val) ∉ F.val) :
    SameOutside F (add H K p left) (add J L p right) := by
  intro q
  rw [outside_add_iff withinK outsideH,outside_add_iff withinL outsideJ]
  exact or_congr (same q) Iff.rfl

theorem outside_add_seed_iff {F H K : History P E} {p q : P} {label : MaybeEvent E}
    (within : K.val ⊆ H.val) (seed : (p,label,K.val) ∈ F.val) :
    HasOutside F (add H K p label) q ↔ HasOutside F H q := by
  constructor
  · rintro ⟨w,hw,author,outside⟩
    rcases (mem_add within).mp hw with old | rfl
    · exact ⟨w,old,author,outside⟩
    · exact (outside seed).elim
  · rintro ⟨w,hw,author,outside⟩
    exact ⟨w,subset_add H K p label w hw,author,outside⟩

theorem sameTypes_add_seed {F H J K : History P E} {p : P} {label : MaybeEvent E}
    (types : SameTypes F H J) (summary : SameSummary F H J)
    (outside : SameOutside F H J)
    (seed : (p,label,K.val) ∈ F.val)
    (withinH : K.val ⊆ H.val) (withinJ : K.val ⊆ J.val)
    (freshH : (p,label,K.val) ∉ H.val) (freshJ : (p,label,K.val) ∉ J.val) :
    SameTypes F (add H K p label) (add J K p label) := by
  have withinF : K.val ⊆ F.val := fun w hw => F.time_subset seed w hw
  have cut := same_seed_cut summary outside withinF
  have matchingNew : Match F (add H K p label) (add J K p label)
      (p,label,K.val) (p,label,K.val) := by
    refine ⟨rfl,fun _ _ => Iff.rfl,?_⟩
    intro q sequential
    have old := ((add_sequential_iff withinH freshH).mp sequential).1
    rw [covers_new_cone_iff withinH freshH,covers_new_cone_iff withinJ freshJ]
    exact cut.2 q old
  refine ⟨same_sequential_add types cut withinH withinJ freshH freshJ,?_,?_⟩
  · intro w hw
    rcases (mem_add withinH).mp hw with old | rfl
    · obtain ⟨z,hz,matching⟩ := types.forward w old
      exact ⟨z,subset_add J K p label z hz,
        match_old_add matching old hz withinH withinJ freshH freshJ⟩
    · exact ⟨(p,label,K.val),new_mem J K p label,matchingNew⟩
  · intro z hz
    rcases (mem_add withinJ).mp hz with old | rfl
    · obtain ⟨w,hw,matching⟩ := types.backward z old
      exact ⟨w,subset_add H K p label w hw,
        match_old_add matching hw old withinH withinJ freshH freshJ⟩
    · exact ⟨(p,label,K.val),new_mem H K p label,matchingNew⟩

theorem barrier_add_seed_iff {F H K : History P E} {p : P} {label : MaybeEvent E}
    (within : K.val ⊆ H.val) (seed : (p,label,K.val) ∈ F.val) (u : World P E) :
    Barrier F (add H K p label) u ↔ Barrier F H u := by
  constructor
  · intro barrier z hz author outside
    exact barrier z (subset_add H K p label z hz) author outside
  · intro barrier z hz author outside
    rcases (mem_add within).mp hz with old | rfl
    · exact barrier z old author outside
    · exact (outside seed).elim

/-- Seed additions preserve all three finite state relations. -/
theorem sameState_add_seed {F H J K : History P E} {p : P} {label : MaybeEvent E}
    (types : SameTypes F H J) (summary : SameSummary F H J)
    (outside : SameOutside F H J)
    (seed : (p,label,K.val) ∈ F.val)
    (withinH : K.val ⊆ H.val) (withinJ : K.val ⊆ J.val)
    (freshH : (p,label,K.val) ∉ H.val) (freshJ : (p,label,K.val) ∉ J.val) :
    SameTypes F (add H K p label) (add J K p label) ∧
    SameSummary F (add H K p label) (add J K p label) ∧
    SameOutside F (add H K p label) (add J K p label) := by
  have typesNew := sameTypes_add_seed types summary outside seed withinH withinJ freshH freshJ
  refine ⟨typesNew,⟨typesNew.sequential,?_,?_⟩,?_⟩
  · intro u uf
    rw [mem_add withinH,mem_add withinJ]
    exact or_congr (summary.member u uf) Iff.rfl
  · intro u _
    rw [barrier_add_seed_iff withinH seed,barrier_add_seed_iff withinJ seed]
    exact summary.barrier u ‹u ∈ F.val›
  · intro q
    rw [outside_add_seed_iff withinH seed,outside_add_seed_iff withinJ seed]
    exact outside q

/-- info: 'ModalDistribution.LowerBound.FiniteFrontierExtension.sameState_add_seed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sameState_add_seed

end ModalDistribution.LowerBound.FiniteFrontierExtension
