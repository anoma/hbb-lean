import ModalDistribution.LowerBound.ContinuationKernel.FiniteFrontierTypes
import ModalDistribution.LowerBound.HBB4Analysis.StableCompletion

/-! # Exact frontier-type updates for a fresh event

The past of the new event may be any hereditary cut of the current history.
Matching cuts yield matching updated type supports and seed-graft summaries.
This is a single-step simulation theorem; it does not assert that a complete
protocol can be synthesized from these finite states.
-/

namespace ModalDistribution.LowerBound.FiniteFrontierExtension

open HBB4.Stable.Construction (append mem_append)
open FiniteFrontierTypes FiniteSeedSummary
open scoped PreHistory

variable {P E : Type}

def add (H K : History P E) (p : P) (label : MaybeEvent E) : History P E :=
  unionHist H (append K p label)

theorem mem_add {H K : History P E} {p : P} {label : MaybeEvent E}
    (within : K.val ⊆ H.val) {w : World P E} :
    w ∈ (add H K p label).val ↔ w ∈ H.val ∨ w = (p,label,K.val) := by
  constructor
  · intro member
    rcases mem_unionHist.mp member with old | appended
    · exact Or.inl old
    · rcases mem_append.mp appended with equal | past
      · exact Or.inr equal
      · exact Or.inl (within w past)
  · intro member
    rcases member with old | equal
    · exact mem_unionHist.mpr (Or.inl old)
    · exact mem_unionHist.mpr (Or.inr (mem_append.mpr (Or.inl equal)))

theorem subset_add (H K : History P E) (p : P) (label : MaybeEvent E) :
    H.val ⊆ (add H K p label).val :=
  fun _ member => mem_unionHist.mpr (Or.inl member)

theorem new_mem (H K : History P E) (p : P) (label : MaybeEvent E) :
    (p,label,K.val) ∈ (add H K p label).val :=
  mem_unionHist.mpr (Or.inr (mem_append.mpr (Or.inl rfl)))

theorem add_sequential_iff {H K : History P E} {p q : P} {label : MaybeEvent E}
    (within : K.val ⊆ H.val) (fresh : (p,label,K.val) ∉ H.val) :
    isSequential q (add H K p label).val ↔
      isSequential q H.val ∧ (q = p → Covers H p K.val) := by
  constructor
  · intro sequential
    refine ⟨isSequential_of_events_in (fun w hw _ => subset_add H K p label w hw) sequential,?_⟩
    intro equal
    subst q
    intro w hw author
    rcases sequential w (p,label,K.val) (subset_add H K p label w hw)
      (new_mem H K p label) author rfl with before | after | equal
    · exact before
    · exact (fresh (H.time_subset hw _ after)).elim
    · exact (fresh (equal ▸ hw)).elim
  · rintro ⟨sequential,covered⟩ w z hw hz wp zp
    rcases (mem_add within).mp hw with oldW | rfl <;>
      rcases (mem_add within).mp hz with oldZ | rfl
    · exact sequential w z oldW oldZ wp zp
    · exact Or.inl (covered zp.symm w oldW (wp.trans zp.symm))
    · exact Or.inr (Or.inl (covered wp.symm z oldZ (zp.trans wp.symm)))
    · exact Or.inr (Or.inr rfl)

theorem covers_old_cone_iff {H K : History P E} {p q : P} {label : MaybeEvent E}
    (within : K.val ⊆ H.val) (fresh : (p,label,K.val) ∉ H.val)
    {w : World P E} (member : w ∈ H.val) :
    Covers (add H K p label) q (cone w) ↔ q ≠ p ∧ Covers H q (cone w) := by
  constructor
  · intro covered
    refine ⟨?_,fun z hz zp => covered z (subset_add H K p label z hz) zp⟩
    intro equal
    subst q
    exact fresh (cone_subset H member _ (covered _ (new_mem H K p label) rfl))
  · rintro ⟨different,covered⟩ z hz author
    rcases (mem_add within).mp hz with old | rfl
    · exact covered z old author
    · exact (different author.symm).elim

theorem covers_new_cone_iff {H K : History P E} {p q : P} {label : MaybeEvent E}
    (within : K.val ⊆ H.val) (fresh : (p,label,K.val) ∉ H.val) :
    Covers (add H K p label) q (cone (p,label,K.val)) ↔ Covers H q K.val := by
  constructor
  · intro covered z hz author
    rcases mem_cone.mp (covered z (subset_add H K p label z hz) author) with equal | before
    · exact (fresh (equal ▸ hz)).elim
    · exact before
  · intro covered z hz author
    rcases (mem_add within).mp hz with old | equal
    · exact mem_cone.mpr (Or.inr (covered z old author))
    · exact mem_cone.mpr (Or.inl equal)

theorem same_sequential_add {F H J K L : History P E} {p : P}
    {left right : MaybeEvent E}
    (same : SameTypes F H J) (cut : SameCut F H J K L)
    (withinK : K.val ⊆ H.val) (withinL : L.val ⊆ J.val)
    (freshH : (p,left,K.val) ∉ H.val) (freshJ : (p,right,L.val) ∉ J.val) (q : P) :
    isSequential q (add H K p left).val ↔ isSequential q (add J L p right).val := by
  rw [add_sequential_iff withinK freshH,add_sequential_iff withinL freshJ]
  constructor
  · rintro ⟨sequential,covered⟩
    refine ⟨(same.sequential q).mp sequential,?_⟩
    intro equal
    subst q
    exact (cut.2 p sequential).mp (covered rfl)
  · rintro ⟨sequential,covered⟩
    have old := (same.sequential q).mpr sequential
    refine ⟨old,?_⟩
    intro equal
    subst q
    exact (cut.2 p old).mpr (covered rfl)

theorem match_old_add {F H J K L : History P E} {p : P}
    {left right : MaybeEvent E} {w z : World P E}
    (matching : Match F H J w z) (memberH : w ∈ H.val) (memberJ : z ∈ J.val)
    (withinK : K.val ⊆ H.val) (withinL : L.val ⊆ J.val)
    (freshH : (p,left,K.val) ∉ H.val) (freshJ : (p,right,L.val) ∉ J.val) :
    Match F (add H K p left) (add J L p right) w z := by
  refine ⟨matching.1,matching.2.1,?_⟩
  intro q sequential
  have old := ((add_sequential_iff withinK freshH).mp sequential).1
  rw [covers_old_cone_iff withinK freshH memberH,
    covers_old_cone_iff withinL freshJ memberJ]
  exact and_congr Iff.rfl (matching.2.2 q old)

theorem match_new_add {F H J K L : History P E} {p : P}
    {left right : MaybeEvent E}
    (cut : SameCut F H J K L)
    (withinK : K.val ⊆ H.val) (withinL : L.val ⊆ J.val)
    (freshH : (p,left,K.val) ∉ H.val) (freshJ : (p,right,L.val) ∉ J.val)
    (outsideH : (p,left,K.val) ∉ F.val) (outsideJ : (p,right,L.val) ∉ F.val) :
    Match F (add H K p left) (add J L p right) (p,left,K.val) (p,right,L.val) := by
  refine ⟨rfl,?_,?_⟩
  · intro u uf
    have hleft : u ∈ cone (p,left,K.val) ↔ u ∈ K.val := by
      constructor
      · intro hu
        rcases mem_cone.mp hu with equal | before
        · exact (outsideH (equal ▸ uf)).elim
        · exact before
      · exact fun hu => mem_cone.mpr (Or.inr hu)
    have hright : u ∈ cone (p,right,L.val) ↔ u ∈ L.val := by
      constructor
      · intro hu
        rcases mem_cone.mp hu with equal | before
        · exact (outsideJ (equal ▸ uf)).elim
        · exact before
      · exact fun hu => mem_cone.mpr (Or.inr hu)
    exact hleft.trans ((cut.1 u uf).trans hright.symm)
  · intro q sequential
    have old := ((add_sequential_iff withinK freshH).mp sequential).1
    rw [covers_new_cone_iff withinK freshH,covers_new_cone_iff withinL freshJ]
    exact cut.2 q old

/-- Pairing fresh non-seed events above matching cuts preserves the complete
frontier-type support, including sequentiality after a possible new fork. -/
theorem sameTypes_add {F H J K L : History P E} {p : P}
    {left right : MaybeEvent E}
    (same : SameTypes F H J) (cut : SameCut F H J K L)
    (withinK : K.val ⊆ H.val) (withinL : L.val ⊆ J.val)
    (freshH : (p,left,K.val) ∉ H.val) (freshJ : (p,right,L.val) ∉ J.val)
    (outsideH : (p,left,K.val) ∉ F.val) (outsideJ : (p,right,L.val) ∉ F.val) :
    SameTypes F (add H K p left) (add J L p right) := by
  refine ⟨same_sequential_add same cut withinK withinL freshH freshJ,?_,?_⟩
  · intro w member
    rcases (mem_add withinK).mp member with old | rfl
    · obtain ⟨z,hz,matching⟩ := same.forward w old
      exact ⟨z,subset_add J L p right z hz,
        match_old_add matching old hz withinK withinL freshH freshJ⟩
    · exact ⟨(p,right,L.val),new_mem J L p right,
        match_new_add cut withinK withinL freshH freshJ outsideH outsideJ⟩
  · intro z member
    rcases (mem_add withinL).mp member with old | rfl
    · obtain ⟨w,hw,matching⟩ := same.backward z old
      exact ⟨w,subset_add H K p left w hw,
        match_old_add matching hw old withinK withinL freshH freshJ⟩
    · exact ⟨(p,left,K.val),new_mem H K p left,
        match_new_add cut withinK withinL freshH freshJ outsideH outsideJ⟩

theorem barrier_add_iff {F H K : History P E} {p : P} {label : MaybeEvent E}
    (within : K.val ⊆ H.val) (outside : (p,label,K.val) ∉ F.val)
    (u : World P E) :
    Barrier F (add H K p label) u ↔
      Barrier F H u ∧ (p = u.place → u ∈ K.val) := by
  constructor
  · intro barrier
    exact ⟨fun z hz author fresh => barrier z (subset_add H K p label z hz) author fresh,
      fun author => barrier (p,label,K.val) (new_mem H K p label) author outside⟩
  · rintro ⟨barrier,newer⟩ z hz author fresh
    rcases (mem_add within).mp hz with old | rfl
    · exact barrier z old author fresh
    · exact newer author

/-- The same paired step also preserves the exact profiles of every fixed
seed graft. Label changes are unrestricted for the fresh non-seed events. -/
theorem sameSummary_add {F H J K L : History P E} {p : P}
    {left right : MaybeEvent E}
    (types : SameTypes F H J) (same : SameSummary F H J) (cut : SameCut F H J K L)
    (withinK : K.val ⊆ H.val) (withinL : L.val ⊆ J.val)
    (freshH : (p,left,K.val) ∉ H.val) (freshJ : (p,right,L.val) ∉ J.val)
    (outsideH : (p,left,K.val) ∉ F.val) (outsideJ : (p,right,L.val) ∉ F.val) :
    SameSummary F (add H K p left) (add J L p right) := by
  refine ⟨same_sequential_add types cut withinK withinL freshH freshJ,?_,?_⟩
  · intro u uf
    rw [mem_add withinK,mem_add withinL]
    have leftNe : u ≠ (p,left,K.val) := fun equal => outsideH (equal ▸ uf)
    have rightNe : u ≠ (p,right,L.val) := fun equal => outsideJ (equal ▸ uf)
    simpa only [leftNe,rightNe,or_false] using same.member u uf
  · intro u uf
    rw [barrier_add_iff withinK outsideH,barrier_add_iff withinL outsideJ]
    exact and_congr (same.barrier u uf) (imp_congr_right fun _ => cut.1 u uf)

/-- info: 'ModalDistribution.LowerBound.FiniteFrontierExtension.sameTypes_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms sameTypes_add

end ModalDistribution.LowerBound.FiniteFrontierExtension
