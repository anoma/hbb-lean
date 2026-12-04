import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationSimulation
import ModalDistribution.LowerBound.ContinuationKernel.FiniteOutsideSeals

/-! # Two common-view layers normalize an arbitrary live continuation

After a fresh full-view null tuple at every live participant, every later
sequential action by that participant observes the original history. One
more parallel full-view layer therefore normalizes the finite frontier
state, regardless of the number or labels of intermediate live actions.
-/

namespace ModalDistribution.LowerBound.FiniteFrontierExtension

open FiniteFrontierTypes FiniteSeedSummary
open ObservationClosure (tick layer twice mem_layer subset_layer tick_mem)
open scoped PreHistory

variable {P E : Type}

theorem tick_not_mem (H : History P E) (p : P) : tick H p ∉ H.val := by
  intro member
  exact PreHistory.happensBefore_irrefl H.val (History.happensBefore_of_mem member)

theorem covers_layer_old {H : History P E} {ps : List P} {w : World P E}
    (member : w ∈ H.val) (q : P) :
    Covers (layer H ps) q (cone w) ↔ q ∉ ps ∧ Covers H q (cone w) := by
  constructor
  · intro covered
    refine ⟨?_,fun z hz author => covered z (subset_layer H ps z hz) author⟩
    intro live
    exact tick_not_mem H q (cone_subset H member _ (covered _ (tick_mem live) rfl))
  · rintro ⟨nonlive,covered⟩ z hz author
    rcases mem_layer.mp hz with ⟨p,live,rfl⟩ | old
    · exact (nonlive (author ▸ live)).elim
    · exact covered z old author

theorem covers_layer_tick (H : History P E) (ps : List P) (p q : P) :
    Covers (layer H ps) q (cone (tick H p)) ↔ (q ∈ ps → q = p) := by
  constructor
  · intro covered live
    rcases mem_cone.mp (covered (tick H q) (tick_mem live) rfl) with equal | before
    · exact congrArg World.place equal
    · exact (tick_not_mem H q before).elim
  · intro only z hz author
    rcases mem_layer.mp hz with ⟨r,live,rfl⟩ | old
    · have equal : r = p := author.trans (only (author ▸ live))
      exact mem_cone.mpr (Or.inl (by cases equal; rfl))
    · exact mem_cone.mpr (Or.inr old)

theorem coverage_nonlive {H N : History P E} {ps : List P}
    (sub : H.val ⊆ N.val) (newOnly : ∀ w ∈ N.val, w ∉ H.val → w.place ∈ ps)
    {q : P} (nonlive : q ∉ ps) (past : PreHistory P E) :
    Covers H q past ↔ Covers N q past := by
  constructor
  · intro covered w hw author
    by_cases old : w ∈ H.val
    · exact covered w old author
    · exact (nonlive (author ▸ newOnly w hw old)).elim
  · intro covered w hw author
    exact covered w (sub w hw) author

/-- Old tuples have matching types after the final layer; live frontiers
have moved past all of them, and nonlive authored histories are unchanged. -/
theorem match_old_after_layer {F H N : History P E} {ps : List P}
    (sub : H.val ⊆ N.val) (newOnly : ∀ w ∈ N.val, w ∉ H.val → w.place ∈ ps)
    {w : World P E} (member : w ∈ H.val) :
    Match F (layer H ps) (layer N ps) w w := by
  refine ⟨rfl,fun _ _ => Iff.rfl,?_⟩
  intro q _
  rw [covers_layer_old member,covers_layer_old (sub w member)]
  constructor
  · rintro ⟨nonlive,covered⟩
    exact ⟨nonlive,(coverage_nonlive sub newOnly nonlive _).mp covered⟩
  · rintro ⟨nonlive,covered⟩
    exact ⟨nonlive,(coverage_nonlive sub newOnly nonlive _).mpr covered⟩

theorem first_layer_seed_members {F G : History P E} {ps : List P}
    (fresh : ∀ p ∈ ps, tick G p ∉ F.val) {w : World P E} (seed : w ∈ F.val) :
    w ∈ (layer G ps).val ↔ w ∈ G.val := by
  constructor
  · intro member
    rcases mem_layer.mp member with ⟨p,live,rfl⟩ | old
    · exact (fresh p live seed).elim
    · exact old
  · exact subset_layer G ps w

theorem first_layer_seals {F G : History P E} {ps : List P}
    (fresh : ∀ p ∈ ps, tick G p ∉ F.val) :
    ∀ p ∈ ps, HasOutside F (layer G ps) p := by
  intro p live
  exact ⟨tick G p,tick_mem live,rfl,fresh p live⟩

theorem later_observes_base {G N : History P E} {ps : List P}
    (sub : (layer G ps).val ⊆ N.val)
    (newOnly : ∀ w ∈ N.val, w ∉ (layer G ps).val → w.place ∈ ps)
    (sequential : ∀ p ∈ ps, isSequential p N.val)
    {w : World P E} (member : w ∈ N.val) (fresh : w ∉ (layer G ps).val) : G.val ⊆ w.time := by
  have live := newOnly w member fresh
  have before : tick G w.place ≪ w := by
    rcases sequential w.place live (tick G w.place) w (sub _ (tick_mem live)) member rfl rfl
        with before | after | equal
    · exact before
    · exact (fresh (subset_layer G ps w after)).elim
    · exact (fresh (equal ▸ tick_mem live)).elim
  intro u hu
  exact (⟨w.time,N.time_hered member⟩ : History P E).time_subset before u hu

theorem final_tick_outside {F G N : History P E} {ps : List P}
    (fresh : ∀ p ∈ ps, tick G p ∉ F.val)
    (sub : (layer G ps).val ⊆ N.val) {p : P} (live : p ∈ ps) : tick N p ∉ F.val := by
  intro seed
  exact fresh p live (F.time_subset seed (tick G p) (sub _ (tick_mem live)))

/-- After the first fresh layer, completing with arbitrary sequential live
actions and adding the final layer has exactly the canonical two-layer state. -/
theorem normalize_continuation {F G N : History P E} {ps : List P}
    (fresh : ∀ p ∈ ps, tick G p ∉ F.val)
    (sub : (layer G ps).val ⊆ N.val)
    (newOnly : ∀ w ∈ N.val, w ∉ (layer G ps).val → w.place ∈ ps)
    (sequential : ∀ p ∈ ps, isSequential p N.val) :
    SameState F (twice G ps) (layer N ps) := by
  let S := layer G ps
  let C := twice G ps
  let D := layer N ps
  have seals : ∀ p ∈ ps, HasOutside F S p := first_layer_seals fresh
  have sameSN : SameSummary F S N := FiniteOutsideSeals.same_summary seals sub newOnly sequential
  have seqS : ∀ p ∈ ps, isSequential p S.val :=
    fun p live => (sameSN.sequential p).mpr (sequential p live)
  have seqC : ∀ p ∈ ps, isSequential p C.val :=
    fun p live => ObservationClosure.sequential_layer (seqS p live)
  have seqD : ∀ p ∈ ps, isSequential p D.val :=
    fun p live => ObservationClosure.sequential_layer (sequential p live)
  have sameSC : SameSummary F S C := FiniteOutsideSeals.same_summary seals (subset_layer S ps)
    (fun w hw absent => (ObservationClosure.layer_new hw absent).1) seqC
  have sealsN : ∀ p ∈ ps, HasOutside F N p := by
    intro p live
    obtain ⟨w,hw,author,outside⟩ := seals p live
    exact ⟨w,sub w hw,author,outside⟩
  have sameND : SameSummary F N D := FiniteOutsideSeals.same_summary sealsN (subset_layer N ps)
    (fun w hw absent => (ObservationClosure.layer_new hw absent).1) seqD
  have sameSummary : SameSummary F C D :=
    ⟨fun p => (sameSC.sequential p).symm.trans ((sameSN.sequential p).trans (sameND.sequential p)),
      fun w wf => (sameSC.member w wf).symm.trans ((sameSN.member w wf).trans (sameND.member w wf)),
      fun w wf => (sameSC.barrier w wf).symm.trans ((sameSN.barrier w wf).trans (sameND.barrier w wf))⟩
  have outsideSN := FiniteOutsideSeals.same_outside seals sub newOnly
  have outsideSC := FiniteOutsideSeals.same_outside seals (subset_layer S ps)
    (fun w hw absent => (ObservationClosure.layer_new hw absent).1)
  have outsideND := FiniteOutsideSeals.same_outside sealsN (subset_layer N ps)
    (fun w hw absent => (ObservationClosure.layer_new hw absent).1)
  have seedN {u : World P E} (uf : u ∈ F.val) : u ∈ N.val ↔ u ∈ G.val :=
    (sameSN.member u uf).symm.trans (first_layer_seed_members fresh uf)
  have nonliveN {q : P} (nonlive : q ∉ ps) {w : World P E}
      (member : w ∈ N.val) (author : w.place = q) : w ∈ G.val := by
    by_cases prior : w ∈ S.val
    · rcases mem_layer.mp prior with ⟨p,live,rfl⟩ | old
      · exact (nonlive (author ▸ live)).elim
      · exact old
    · exact (nonlive (author ▸ newOnly w member prior)).elim
  have tickMatch (p : P) (live : p ∈ ps) : Match F C D (tick S p) (tick N p) := by
    refine ⟨rfl,?_,?_⟩
    · intro u uf
      have cs : tick S p ∉ F.val := final_tick_outside fresh (fun _ h => h) live
      have dn : tick N p ∉ F.val := final_tick_outside fresh sub live
      constructor
      · intro member
        rcases mem_cone.mp member with equal | before
        · exact (cs (equal ▸ uf)).elim
        · exact mem_cone.mpr (Or.inr (sub u before))
      · intro member
        rcases mem_cone.mp member with equal | before
        · exact (dn (equal ▸ uf)).elim
        · exact mem_cone.mpr (Or.inr ((sameSN.member u uf).mpr before))
    · intro q _
      exact (covers_layer_tick S ps p q).trans (covers_layer_tick N ps p q).symm
  have extraMatch {w : World P E} (member : w ∈ N.val) (absent : w ∉ S.val) :
      Match F C D (tick G w.place) w := by
    have live := newOnly w member absent
    have notF := FiniteOutsideSeals.new_outside seals sub newOnly sequential member absent
    have observed := later_observes_base sub newOnly sequential member absent
    refine ⟨rfl,?_,?_⟩
    · intro u uf
      constructor
      · intro early
        rcases mem_cone.mp early with equal | before
        · exact (fresh w.place live (equal ▸ uf)).elim
        · exact mem_cone.mpr (Or.inr (observed u before))
      · intro later
        rcases mem_cone.mp later with equal | before
        · exact (notF (equal ▸ uf)).elim
        · exact mem_cone.mpr (Or.inr ((seedN uf).mp (N.time_subset member u before)))
    · intro q _
      change Covers (layer S ps) q (cone (tick G w.place)) ↔ Covers (layer N ps) q (cone w)
      rw [covers_layer_old (H := S) (tick_mem (H := G) live),covers_layer_old member]
      constructor
      · rintro ⟨nonlive,_⟩
        refine ⟨nonlive,?_⟩
        intro z hz author
        exact mem_cone.mpr (Or.inr (observed z (nonliveN nonlive hz author)))
      · rintro ⟨nonlive,_⟩
        refine ⟨nonlive,?_⟩
        intro z hz author
        exact mem_cone.mpr (Or.inr (nonliveN nonlive (sub z hz) author))
  refine ⟨⟨sameSummary.sequential,?_,?_⟩,sameSummary,
    fun p => (outsideSC p).symm.trans ((outsideSN p).trans (outsideND p))⟩
  · intro w hw
    rcases mem_layer.mp hw with ⟨p,live,rfl⟩ | old
    · exact ⟨tick N p,tick_mem live,tickMatch p live⟩
    · exact ⟨w,subset_layer N ps w (sub w old),match_old_after_layer sub newOnly old⟩
  · intro w hw
    rcases mem_layer.mp hw with ⟨p,live,rfl⟩ | old
    · exact ⟨tick S p,tick_mem live,tickMatch p live⟩
    · by_cases prior : w ∈ S.val
      · exact ⟨w,subset_layer S ps w prior,match_old_after_layer sub newOnly prior⟩
      · exact ⟨tick G w.place,subset_layer S ps _ (tick_mem (newOnly w old prior)),
          extraMatch old prior⟩

theorem barrier_layer_iff {F H : History P E} {ps : List P}
    (fresh : ∀ p ∈ ps, tick H p ∉ F.val) (u : World P E) :
    Barrier F (layer H ps) u ↔ Barrier F H u ∧ (u.place ∈ ps → u ∈ H.val) := by
  constructor
  · intro barrier
    refine ⟨fun w hw author outside => barrier w (subset_layer H ps w hw) author outside,?_⟩
    intro live
    exact barrier (tick H u.place) (tick_mem live) rfl (fresh u.place live)
  · rintro ⟨barrier,visible⟩ w hw author outside
    rcases mem_layer.mp hw with ⟨p,live,rfl⟩ | old
    · exact visible (author ▸ live)
    · exact barrier w old author outside

theorem outside_layer_iff {F H : History P E} {ps : List P}
    (fresh : ∀ p ∈ ps, tick H p ∉ F.val) (q : P) :
    HasOutside F (layer H ps) q ↔ HasOutside F H q ∨ q ∈ ps := by
  constructor
  · rintro ⟨w,hw,author,outside⟩
    rcases mem_layer.mp hw with ⟨p,live,rfl⟩ | old
    · exact Or.inr (author ▸ live)
    · exact Or.inl ⟨w,old,author,outside⟩
  · intro source
    rcases source with ⟨w,hw,author,outside⟩ | live
    · exact ⟨w,subset_layer H ps w hw,author,outside⟩
    · exact ⟨tick H q,tick_mem live,rfl,fresh q live⟩

theorem SameState.parallel {F H J : History P E} {ps : List P}
    (same : SameState F H J)
    (freshH : ∀ p ∈ ps, tick H p ∉ F.val)
    (freshJ : ∀ p ∈ ps, tick J p ∉ F.val) :
    SameState F (layer H ps) (layer J ps) := by
  have sequential (p : P) : isSequential p (layer H ps).val ↔ isSequential p (layer J ps).val :=
    ObservationClosure.sequential_layer_iff.trans
      ((same.types.sequential p).trans ObservationClosure.sequential_layer_iff.symm)
  have oldMatch {w z : World P E} (hw : w ∈ H.val) (hz : z ∈ J.val)
      (matching : Match F H J w z) : Match F (layer H ps) (layer J ps) w z := by
    refine ⟨matching.1,matching.2.1,?_⟩
    intro p seq
    rw [covers_layer_old hw,covers_layer_old hz]
    exact and_congr Iff.rfl (matching.2.2 p (ObservationClosure.sequential_layer_iff.mp seq))
  have newMatch (p : P) (live : p ∈ ps) :
      Match F (layer H ps) (layer J ps) (tick H p) (tick J p) := by
    refine ⟨rfl,?_,?_⟩
    · intro u uf
      constructor
      · intro member
        rcases mem_cone.mp member with equal | before
        · exact (freshH p live (equal ▸ uf)).elim
        · exact mem_cone.mpr (Or.inr ((same.summary.member u uf).mp before))
      · intro member
        rcases mem_cone.mp member with equal | before
        · exact (freshJ p live (equal ▸ uf)).elim
        · exact mem_cone.mpr (Or.inr ((same.summary.member u uf).mpr before))
    · intro q _
      exact (covers_layer_tick H ps p q).trans (covers_layer_tick J ps p q).symm
  refine ⟨⟨sequential,?_,?_⟩,⟨sequential,?_,?_⟩,?_⟩
  · intro w hw
    rcases mem_layer.mp hw with ⟨p,live,rfl⟩ | old
    · exact ⟨tick J p,tick_mem live,newMatch p live⟩
    · obtain ⟨z,hz,matching⟩ := same.types.forward w old
      exact ⟨z,subset_layer J ps z hz,oldMatch old hz matching⟩
  · intro z hz
    rcases mem_layer.mp hz with ⟨p,live,rfl⟩ | old
    · exact ⟨tick H p,tick_mem live,newMatch p live⟩
    · obtain ⟨w,hw,matching⟩ := same.types.backward z old
      exact ⟨w,subset_layer H ps w hw,oldMatch hw old matching⟩
  · intro u uf
    exact (first_layer_seed_members freshH uf).trans
      ((same.summary.member u uf).trans (first_layer_seed_members freshJ uf).symm)
  · intro u uf
    rw [barrier_layer_iff freshH,barrier_layer_iff freshJ]
    exact and_congr (same.summary.barrier u uf)
      (imp_congr_right fun _ => same.summary.member u uf)
  · intro q
    rw [outside_layer_iff freshH,outside_layer_iff freshJ]
    exact or_congr (same.outside q) Iff.rfl

def rebase (F H : History P E) : History P E := freshPast F H H

def normalized (F H : History P E) (ps : List P) : History P E := twice (rebase F H) ps

theorem rebase_members (F H : History P E) (w : World P E) :
    w ∈ (rebase F H).val ↔ w ∈ H.val := mem_padded H _ w

theorem normalized_subset (F H : History P E) (ps : List P) : H.val ⊆ (normalized F H ps).val :=
  fun w hw => ObservationClosure.subset_twice _ ps w ((rebase_members F H w).mpr hw)

theorem rebase_fresh (F H : History P E) (nonempty : ∃ w, w ∈ H.val) (p : P) :
    tick (rebase F H) p ∉ F.val := by
  intro seed
  exact (freshPast_spec F H H nonempty p †).2 (mem_unionHist.mpr (Or.inl seed))

theorem SameState.normalized {F H J : History P E} {ps : List P}
    (same : SameState F H J) (nonempty : ∃ w, w ∈ H.val) :
    SameState F (normalized F H ps) (normalized F J ps) := by
  have nonemptyJ : ∃ w, w ∈ J.val := by
    obtain ⟨w,hw⟩ := nonempty
    obtain ⟨z,hz,_⟩ := same.types.forward w hw
    exact ⟨z,hz⟩
  have bases : SameState F (rebase F H) (rebase F J) :=
    (SameState.of_members F (rebase F H) H (rebase_members F H)).trans
      (same.trans (SameState.of_members F J (rebase F J) (fun w => (rebase_members F J w).symm)))
  have first := bases.parallel (ps := ps) (fun p _ => rebase_fresh F H nonempty p)
    (fun p _ => rebase_fresh F J nonemptyJ p)
  exact first.parallel
    (fun _ live => final_tick_outside (fun p _ => rebase_fresh F H nonempty p) (fun _ h => h) live)
    (fun _ live => final_tick_outside (fun p _ => rebase_fresh F J nonemptyJ p) (fun _ h => h) live)

/-- info: 'ModalDistribution.LowerBound.FiniteFrontierExtension.normalize_continuation' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalize_continuation

end ModalDistribution.LowerBound.FiniteFrontierExtension
