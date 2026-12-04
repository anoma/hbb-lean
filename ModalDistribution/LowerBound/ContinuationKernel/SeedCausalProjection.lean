import ModalDistribution.LowerBound.ContinuationKernel.SeedConeProjection
import ModalDistribution.LowerBound.ContinuationKernel.FiniteFrontierNormalization

/-! # Causal projections through canonical live normalization

A projection fixes one hereditary seed history literally and erases every
other label. Its predecessor condition is equality of membership images,
not equality of stored predecessor lists. This distinction permits source
and target normalization to choose their own fresh list padding. Maps may
identify tuples; sequentiality is preserved in the forward direction.
-/

namespace ModalDistribution.LowerBound.SeedCausalProjection

open ObservationClosure (tick layer twice mem_layer subset_layer tick_mem)
open FiniteFrontierExtension (normalized rebase rebase_members rebase_fresh tick_not_mem)
open scoped PreHistory

variable {P E : Type}

structure Projection (F H J : History P E) where
  toWorld : World P E → World P E
  author : ∀ w, (toWorld w).place = w.place
  past : ∀ w ∈ (unionHist H F).val, ∀ u,
    u ∈ (toWorld w).time ↔ ∃ t ∈ w.time, u = toWorld t
  fixed : ∀ w ∈ F.val, toWorld w = w
  erased : ∀ w ∈ H.val, w ∉ F.val → (toWorld w).event = †
  members : ∀ u, u ∈ J.val ↔ ∃ w ∈ H.val, u = toWorld w

theorem Projection.accessible {F H J : History P E} (proj : Projection F H J)
    {s t : World P E} (member : t ∈ (unionHist H F).val) (before : s ≪ t) :
    proj.toWorld s ≪ proj.toWorld t :=
  (proj.past t member _).mpr ⟨s,before,rfl⟩

theorem Projection.sequential {F H J : History P E} (proj : Projection F H J)
    {p : P} (sequential : isSequential p H.val) : isSequential p J.val := by
  intro s t hs ht sp tp
  obtain ⟨s₀,hs₀,rfl⟩ := (proj.members s).mp hs
  obtain ⟨t₀,ht₀,rfl⟩ := (proj.members t).mp ht
  rw [proj.author] at sp tp
  rcases sequential s₀ t₀ hs₀ ht₀ sp tp with before | after | equal
  · exact Or.inl (proj.accessible (mem_unionHist.mpr (Or.inl ht₀)) before)
  · exact Or.inr (Or.inl (proj.accessible (mem_unionHist.mpr (Or.inl hs₀)) after))
  · exact Or.inr (Or.inr (congrArg proj.toWorld equal))

theorem Projection.nonempty {F H J : History P E} (proj : Projection F H J)
    (nonempty : ∃ w, w ∈ H.val) : ∃ w, w ∈ J.val := by
  obtain ⟨w,member⟩ := nonempty
  exact ⟨proj.toWorld w,(proj.members _).mpr ⟨w,member,rfl⟩⟩

theorem Projection.proper_fixed {F H J : History P E} (proj : Projection F H J)
    {w : World P E} (member : w ∈ J.val) {event : E} (label : w.event = .some event) :
    w ∈ F.val ∧ w ∈ H.val := by
  obtain ⟨t,ht,rfl⟩ := (proj.members w).mp member
  by_cases retained : t ∈ F.val
  · rw [proj.fixed t retained]
    exact ⟨retained,ht⟩
  · rw [proj.erased t ht retained] at label
    cases label

theorem Projection.graft_sequential {F H J : History P E} (proj : Projection F H J)
    (D : History P E) (within : D.val ⊆ F.val) {p : P}
    (sequential : isSequential p (unionHist H D).val) :
    isSequential p (unionHist J D).val := by
  have cover (u : World P E) (member : u ∈ (unionHist J D).val) :
      ∃ w ∈ (unionHist H D).val, u = proj.toWorld w := by
    rcases mem_unionHist.mp member with observed | retained
    · obtain ⟨w,hw,equal⟩ := (proj.members u).mp observed
      exact ⟨w,mem_unionHist.mpr (Or.inl hw),equal⟩
    · exact ⟨u,mem_unionHist.mpr (Or.inr retained),(proj.fixed u (within u retained)).symm⟩
  have domain (u : World P E) (member : u ∈ (unionHist H D).val) :
      u ∈ (unionHist H F).val := by
    rcases mem_unionHist.mp member with old | retained
    · exact mem_unionHist.mpr (Or.inl old)
    · exact mem_unionHist.mpr (Or.inr (within u retained))
  intro s t hs ht sp tp
  obtain ⟨s₀,hs₀,rfl⟩ := cover s hs
  obtain ⟨t₀,ht₀,rfl⟩ := cover t ht
  rw [proj.author] at sp tp
  rcases sequential s₀ t₀ hs₀ ht₀ sp tp with before | after | equal
  · exact Or.inl (proj.accessible (domain t₀ ht₀) before)
  · exact Or.inr (Or.inl (proj.accessible (domain s₀ hs₀) after))
  · exact Or.inr (Or.inr (congrArg proj.toWorld equal))

def Projection.congr {F H J : History P E} (proj : Projection F H J)
    (H' J' : History P E) (source : ∀ w, w ∈ H'.val ↔ w ∈ H.val)
    (target : ∀ w, w ∈ J'.val ↔ w ∈ J.val) : Projection F H' J' where
  toWorld := proj.toWorld
  author := proj.author
  past := by
    intro w member
    apply proj.past
    rcases mem_unionHist.mp member with old | retained
    · exact mem_unionHist.mpr (Or.inl ((source w).mp old))
    · exact mem_unionHist.mpr (Or.inr retained)
  fixed := proj.fixed
  erased := fun w member => proj.erased w ((source w).mp member)
  members := fun u => (target u).trans ((proj.members u).trans (by
    constructor
    · rintro ⟨w,member,equal⟩
      exact ⟨w,(source w).mpr member,equal⟩
    · rintro ⟨w,member,equal⟩
      exact ⟨w,(source w).mp member,equal⟩))

variable [DecidableEq (World P E)]

def nullProjection (F H : History P E) : Projection F H (SeedConeProjection.image F H) where
  toWorld := SeedConeProjection.world F
  author := SeedConeProjection.world_place F
  past := by
    intro w _ u
    rw [SeedConeProjection.world_time]
    exact SeedConeProjection.rawImage_mem F w.time u
  fixed := fun _ member => SeedConeProjection.world_fixed F member
  erased := by
    intro w _ absent
    rw [SeedConeProjection.world_outside F absent]
    rfl
  members := SeedConeProjection.image_mem F H

def layerWorld {F H J : History P E} (proj : Projection F H J) (w : World P E) : World P E :=
  if w ∈ (unionHist H F).val.toList then proj.toWorld w else tick J w.place

theorem layerWorld_old {F H J : History P E} (proj : Projection F H J)
    {w : World P E} (member : w ∈ (unionHist H F).val) : layerWorld proj w = proj.toWorld w := by
  rw [layerWorld,if_pos (mem_toList.mpr member)]

theorem layerWorld_tick {F H J : History P E} (proj : Projection F H J) {p : P}
    (fresh : tick H p ∉ F.val) : layerWorld proj (tick H p) = tick J p := by
  have outside : tick H p ∉ (unionHist H F).val := by
    intro member
    exact (mem_unionHist.mp member).elim (tick_not_mem H p) fresh
  rw [layerWorld,if_neg (fun member => outside (mem_toList.mp member))]
  rfl

def Projection.parallel {F H J : History P E} (proj : Projection F H J) (ps : List P)
    (fresh : ∀ p ∈ ps, tick H p ∉ F.val) : Projection F (layer H ps) (layer J ps) where
  toWorld := layerWorld proj
  author := by
    intro w
    by_cases old : w ∈ (unionHist H F).val
    · rw [layerWorld_old proj old,proj.author]
    · rw [layerWorld,if_neg (fun member => old (mem_toList.mp member))]
      rfl
  past := by
    intro w member u
    by_cases old : w ∈ (unionHist H F).val
    · rw [layerWorld_old proj old,proj.past w old]
      constructor
      · rintro ⟨t,before,equal⟩
        exact ⟨t,before,equal.trans (layerWorld_old proj ((unionHist H F).time_subset old t before)).symm⟩
      · rintro ⟨t,before,equal⟩
        exact ⟨t,before,equal.trans (layerWorld_old proj ((unionHist H F).time_subset old t before))⟩
    · have freshMember : w ∈ (layer H ps).val :=
        (mem_unionHist.mp member).resolve_right (fun retained => old (mem_unionHist.mpr (Or.inr retained)))
      obtain ⟨p,live,rfl⟩ := (mem_layer.mp freshMember).resolve_right
        (fun prior => old (mem_unionHist.mpr (Or.inl prior)))
      rw [layerWorld_tick proj (fresh p live)]
      change u ∈ J.val ↔ ∃ t ∈ H.val, u = layerWorld proj t
      rw [proj.members]
      constructor
      · rintro ⟨t,prior,equal⟩
        exact ⟨t,prior,equal.trans (layerWorld_old proj (mem_unionHist.mpr (Or.inl prior))).symm⟩
      · rintro ⟨t,prior,equal⟩
        exact ⟨t,prior,equal.trans (layerWorld_old proj (mem_unionHist.mpr (Or.inl prior)))⟩
  fixed := by
    intro w member
    rw [layerWorld_old proj (mem_unionHist.mpr (Or.inr member)),proj.fixed w member]
  erased := by
    intro w member absent
    rcases mem_layer.mp member with ⟨p,live,rfl⟩ | old
    · rw [layerWorld_tick proj (fresh p live)]
      rfl
    · rw [layerWorld_old proj (mem_unionHist.mpr (Or.inl old))]
      exact proj.erased w old absent
  members := by
    intro u
    constructor
    · intro member
      rcases mem_layer.mp member with ⟨p,live,rfl⟩ | old
      · exact ⟨tick H p,tick_mem live,(layerWorld_tick proj (fresh p live)).symm⟩
      · obtain ⟨w,prior,equal⟩ := (proj.members u).mp old
        exact ⟨w,subset_layer H ps w prior,
          equal.trans (layerWorld_old proj (mem_unionHist.mpr (Or.inl prior))).symm⟩
    · rintro ⟨w,member,rfl⟩
      rcases mem_layer.mp member with ⟨p,live,rfl⟩ | old
      · rw [layerWorld_tick proj (fresh p live)]
        exact tick_mem live
      · rw [layerWorld_old proj (mem_unionHist.mpr (Or.inl old))]
        exact subset_layer J ps _ ((proj.members _).mpr ⟨w,old,rfl⟩)

def Projection.normalized {F H J : History P E} (proj : Projection F H J)
    (A A' : History P E) (within : F.val ⊆ A.val)
    (nonempty : ∃ w, w ∈ H.val) (ps : List P) :
    Projection F (normalized A H ps) (normalized A' J ps) := by
  let bases := proj.congr (rebase A H) (rebase A' J) (rebase_members A H) (rebase_members A' J)
  have firstFresh : ∀ p ∈ ps, tick (rebase A H) p ∉ F.val :=
    fun p _ member => rebase_fresh A H nonempty p (within _ member)
  let first := bases.parallel ps firstFresh
  have secondFresh : ∀ p ∈ ps, tick (layer (rebase A H) ps) p ∉ F.val :=
    fun p live => FiniteFrontierExtension.final_tick_outside firstFresh (fun _ member => member) live
  exact first.parallel ps secondFresh

/-- info: 'ModalDistribution.LowerBound.SeedCausalProjection.Projection.normalized' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Projection.normalized

end ModalDistribution.LowerBound.SeedCausalProjection
