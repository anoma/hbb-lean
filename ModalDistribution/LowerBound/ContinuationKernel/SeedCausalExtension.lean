import ModalDistribution.LowerBound.ContinuationKernel.SeedCausalProjection

/-! # Extending a causal seed projection through arbitrary finite histories

The old projected tuples remain literal tuples. New tuples outside the
retained seed are mapped recursively to null tuples. No assumption about
labels in the source extension is needed. The target extension has only
retained proper labels and free initial nulls, so it obeys the smaller
initial-anchor discipline.
-/

namespace ModalDistribution.LowerBound.SeedCausalProjection

open scoped PreHistory

variable {P E : Type} [DecidableEq (World P E)]

def extendWorld {F H J : History P E} (proj : Projection F H J) (w : World P E) : World P E :=
  if w ∈ H.val.toList then proj.toWorld w
  else if w ∈ F.val.toList then w
  else (w.place,†,.mk (w.time.toList.attach.map fun entry => extendWorld proj entry.val))
termination_by PreHistory.height w.time
decreasing_by
  apply PreHistory.height_lt_of_happensBefore
  exact History.happensBefore_of_mem (mem_toList.mp entry.property)

theorem extendWorld_old {F H J : History P E} (proj : Projection F H J)
    {w : World P E} (member : w ∈ H.val) : extendWorld proj w = proj.toWorld w := by
  rw [extendWorld,if_pos (mem_toList.mpr member)]

theorem extendWorld_fixed {F H J : History P E} (proj : Projection F H J)
    {w : World P E} (member : w ∈ F.val) : extendWorld proj w = w := by
  by_cases old : w ∈ H.val
  · rw [extendWorld_old proj old,proj.fixed w member]
  · rw [extendWorld,if_neg (fun prior => old (mem_toList.mp prior)),if_pos (mem_toList.mpr member)]

theorem extendWorld_new {F H J : History P E} (proj : Projection F H J)
    {w : World P E} (outside : w ∉ H.val) (foreign : w ∉ F.val) :
    extendWorld proj w = (w.place,†,.mk (w.time.toList.map (extendWorld proj))) := by
  rw [extendWorld,if_neg (fun prior => outside (mem_toList.mp prior)),
    if_neg (fun retained => foreign (mem_toList.mp retained))]
  simp

theorem extendWorld_author {F H J : History P E} (proj : Projection F H J) (w : World P E) :
    (extendWorld proj w).place = w.place := by
  by_cases old : w ∈ H.val
  · rw [extendWorld_old proj old,proj.author]
  · by_cases retained : w ∈ F.val
    · rw [extendWorld_fixed proj retained]
    · rw [extendWorld_new proj old retained]
      rfl

def extensionRaw {F H J : History P E} (proj : Projection F H J) (h : PreHistory P E) :
    PreHistory P E := .mk (h.toList.map (extendWorld proj))

theorem extensionRaw_mem {F H J : History P E} (proj : Projection F H J)
    (h : PreHistory P E) (u : World P E) :
    u ∈ extensionRaw proj h ↔ ∃ w ∈ h, u = extendWorld proj w := by
  change u ∈ h.toList.map (extendWorld proj) ↔ _
  rw [List.mem_map]
  exact ⟨fun ⟨w,member,equal⟩ => ⟨w,mem_toList.mp member,equal.symm⟩,
    fun ⟨w,member,equal⟩ => ⟨w,mem_toList.mpr member,equal.symm⟩⟩

theorem extendWorld_past {F H J : History P E} (proj : Projection F H J)
    (w u : World P E) : u ∈ (extendWorld proj w).time ↔ ∃ t ∈ w.time, u = extendWorld proj t := by
  by_cases old : w ∈ H.val
  · rw [extendWorld_old proj old,proj.past w (mem_unionHist.mpr (Or.inl old))]
    constructor
    · rintro ⟨t,before,equal⟩
      exact ⟨t,before,equal.trans (extendWorld_old proj (H.time_subset old t before)).symm⟩
    · rintro ⟨t,before,equal⟩
      exact ⟨t,before,equal.trans (extendWorld_old proj (H.time_subset old t before))⟩
  · by_cases retained : w ∈ F.val
    · rw [extendWorld_fixed proj retained]
      constructor
      · intro before
        exact ⟨u,before,(extendWorld_fixed proj (F.time_subset retained u before)).symm⟩
      · rintro ⟨t,before,equal⟩
        rw [extendWorld_fixed proj (F.time_subset retained t before)] at equal
        exact equal ▸ before
    · rw [extendWorld_new proj old retained]
      exact extensionRaw_mem proj w.time u

theorem extensionRaw_hereditary {F H J : History P E} (proj : Projection F H J)
    (h : PreHistory P E) (formed : isHereditarilyTransitive h) :
    isHereditarilyTransitive (extensionRaw proj h) := by
  have go : ∀ h : PreHistory P E, isHereditarilyTransitive h →
      isHereditarilyTransitive (extensionRaw proj h) := by
    intro h
    apply PreHistory.happensBefore_wellFounded.induction h
    intro h ih formed
    apply (isHereditarilyTransitive_unfold _).mpr
    constructor
    · rintro k ⟨p,event,member⟩ u before
      obtain ⟨w,hw,equal⟩ := (extensionRaw_mem proj h (p,event,k)).mp member
      have time : k = (extendWorld proj w).time := congrArg World.time equal
      rw [time] at before
      obtain ⟨t,tw,rfl⟩ := (extendWorld_past proj w u).mp before
      exact (extensionRaw_mem proj h _).mpr
        ⟨t,formed.trans w.time ⟨w.place,w.event,hw⟩ t tw,rfl⟩
    · rintro k ⟨p,event,member⟩
      obtain ⟨w,hw,equal⟩ := (extensionRaw_mem proj h (p,event,k)).mp member
      have time : k = (extendWorld proj w).time := congrArg World.time equal
      rw [time]
      by_cases old : w ∈ H.val
      · rw [extendWorld_old proj old]
        exact J.time_hered ((proj.members _).mpr ⟨w,old,rfl⟩)
      · by_cases retained : w ∈ F.val
        · rw [extendWorld_fixed proj retained]
          exact F.time_hered retained
        · rw [extendWorld_new proj old retained]
          exact ih w.time ⟨w.place,w.event,hw⟩ (formed.desc ⟨w.place,w.event,hw⟩)
  exact go h formed

def extensionImage {F H J : History P E} (proj : Projection F H J) (N : History P E) : History P E :=
  ⟨extensionRaw proj N.val,extensionRaw_hereditary proj N.val N.hered⟩

def Projection.extend {F H J : History P E} (proj : Projection F H J) (N : History P E) :
    Projection F N (extensionImage proj N) where
  toWorld := extendWorld proj
  author := extendWorld_author proj
  past := fun w _ => extendWorld_past proj w
  fixed := fun _ member => extendWorld_fixed proj member
  erased := by
    intro w _ foreign
    by_cases old : w ∈ H.val
    · rw [extendWorld_old proj old]
      exact proj.erased w old foreign
    · rw [extendWorld_new proj old foreign]
      rfl
  members := extensionRaw_mem proj N.val

theorem extensionImage_subset {F H J : History P E} (proj : Projection F H J)
    {N : History P E} (within : H.val ⊆ N.val) : J.val ⊆ (extensionImage proj N).val := by
  intro u member
  obtain ⟨w,old,equal⟩ := (proj.members u).mp member
  exact (extensionRaw_mem proj N.val u).mpr
    ⟨w,within w old,equal.trans (extendWorld_old proj old).symm⟩

omit [DecidableEq (World P E)] in
theorem Projection.initial_anchors {F H J : History P E} (proj : Projection F H J)
    (A : History P E) (within : F.val ⊆ A.val)
    (initialNull : ∀ p, (p,†,PreHistory.empty) ∈ A.val)
    {Start : History P E} (old : Start.val ⊆ J.val) :
    FiniteContinuationReachability.InitialAnchors A Start J := by
  classical
  refine ⟨old,?_⟩
  intro w member _
  by_cases nonempty : ∃ u, u ∈ w.time
  · exact Or.inr nonempty
  · apply Or.inl
    have empty : w.time = PreHistory.empty := by
      cases time : w.time with
      | mk xs =>
        cases xs with
        | nil => rfl
        | cons u us =>
          exact (nonempty ⟨u,by rw [time]; exact List.mem_cons_self⟩).elim
    cases label : w.event with
    | some event => exact within w (proj.proper_fixed member label).1
    | none =>
      have tuple : w = (w.place,†,PreHistory.empty) := by
        rcases w with ⟨p,event,time⟩
        change event = † at label
        change time = PreHistory.empty at empty
        subst event
        subst time
        rfl
      exact tuple ▸ initialNull w.place

theorem extension_initial_anchors {F H J : History P E} (proj : Projection F H J)
    (A : History P E) (within : F.val ⊆ A.val)
    (initialNull : ∀ p, (p,†,PreHistory.empty) ∈ A.val)
    {N : History P E} (old : H.val ⊆ N.val) :
    FiniteContinuationReachability.InitialAnchors A J (extensionImage proj N) :=
  (proj.extend N).initial_anchors A within initialNull (extensionImage_subset proj old)

/-- info: 'ModalDistribution.LowerBound.SeedCausalProjection.extension_initial_anchors' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extension_initial_anchors

end ModalDistribution.LowerBound.SeedCausalProjection
