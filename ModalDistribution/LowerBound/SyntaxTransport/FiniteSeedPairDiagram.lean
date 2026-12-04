import ModalDistribution.LowerBound.SyntaxTransport.FiniteSeedDiagram

/-! # Realizing a pair of finite causal diagrams

Two tuple maps on hereditary histories define one map on their union when
their cross equalities match the original tuple equalities. Internal and
cross equality of stored predecessor lists then give one global list
automorphism realizing both maps with the same label permutation.
-/

namespace ModalDistribution.LowerBound.FiniteSeedPairDiagram

open HistoryListAutomorphism FiniteSeedSyntax
open scoped PreHistory

variable {P E : Type}

structure Diagram (H : History P E) (g : World P E → World P E) : Prop where
  injective : ∀ w ∈ H.val, ∀ t ∈ H.val, g w = g t → w = t
  authors : ∀ w ∈ H.val, (g w).place = w.place
  pasts : ∀ w ∈ H.val, ∀ u, u ∈ (g w).time ↔ ∃ t ∈ w.time, u = g t
  pastIdentity : ∀ w ∈ H.val, ∀ t ∈ H.val,
    w.time = t.time ↔ (g w).time = (g t).time

def MemberImage (g : World P E → World P E) (H J : History P E) : Prop :=
  ∀ w, w ∈ J.val ↔ ∃ t ∈ H.val, w = g t

noncomputable def glue (H : History P E) (left right : World P E → World P E)
    (w : World P E) : World P E := by
  classical
  exact if w ∈ H.val then left w else right w

theorem glue_left (H : History P E) (left right : World P E → World P E)
    {w : World P E} (member : w ∈ H.val) : glue H left right w = left w := by
  classical
  exact if_pos member

theorem glue_right (H K : History P E) (left right : World P E → World P E)
    (cross : ∀ w ∈ H.val, ∀ t ∈ K.val, left w = right t ↔ w = t)
    {w : World P E} (member : w ∈ K.val) : glue H left right w = right w := by
  classical
  by_cases old : w ∈ H.val
  · rw [glue_left H left right old]
    exact (cross w old w member).mpr rfl
  · exact if_neg old

theorem diagram_union (H K : History P E) (left right : World P E → World P E)
    (leftDiagram : Diagram H left) (rightDiagram : Diagram K right)
    (cross : ∀ w ∈ H.val, ∀ t ∈ K.val, left w = right t ↔ w = t)
    (crossPasts : ∀ w ∈ H.val, ∀ t ∈ K.val,
      w.time = t.time ↔ (left w).time = (right t).time) :
    Diagram (unionHist H K) (glue H left right) := by
  constructor
  · intro w hw t ht equal
    rcases mem_unionHist.mp hw with hw | hw <;> rcases mem_unionHist.mp ht with ht | ht
    · rw [glue_left H left right hw,glue_left H left right ht] at equal
      exact leftDiagram.injective w hw t ht equal
    · rw [glue_left H left right hw,glue_right H K left right cross ht] at equal
      exact (cross w hw t ht).mp equal
    · rw [glue_right H K left right cross hw,glue_left H left right ht] at equal
      exact ((cross t ht w hw).mp equal.symm).symm
    · rw [glue_right H K left right cross hw,glue_right H K left right cross ht] at equal
      exact rightDiagram.injective w hw t ht equal
  · intro w member
    rcases mem_unionHist.mp member with member | member
    · rw [glue_left H left right member]
      exact leftDiagram.authors w member
    · rw [glue_right H K left right cross member]
      exact rightDiagram.authors w member
  · intro w member u
    rcases mem_unionHist.mp member with member | member
    · rw [glue_left H left right member,leftDiagram.pasts w member u]
      constructor
      · rintro ⟨t,before,equal⟩
        exact ⟨t,before,equal.trans (glue_left H left right (H.time_subset member t before)).symm⟩
      · rintro ⟨t,before,equal⟩
        exact ⟨t,before,equal.trans (glue_left H left right (H.time_subset member t before))⟩
    · rw [glue_right H K left right cross member,rightDiagram.pasts w member u]
      constructor
      · rintro ⟨t,before,equal⟩
        exact ⟨t,before,equal.trans (glue_right H K left right cross (K.time_subset member t before)).symm⟩
      · rintro ⟨t,before,equal⟩
        exact ⟨t,before,equal.trans (glue_right H K left right cross (K.time_subset member t before))⟩
  · intro w hw t ht
    rcases mem_unionHist.mp hw with hw | hw <;> rcases mem_unionHist.mp ht with ht | ht
    · rw [glue_left H left right hw,glue_left H left right ht]
      exact leftDiagram.pastIdentity w hw t ht
    · rw [glue_left H left right hw,glue_right H K left right cross ht]
      exact crossPasts w hw t ht
    · rw [glue_right H K left right cross hw,glue_left H left right ht]
      exact ⟨fun equal => ((crossPasts t ht w hw).mp equal.symm).symm,
        fun equal => ((crossPasts t ht w hw).mpr equal.symm).symm⟩
    · rw [glue_right H K left right cross hw,glue_right H K left right cross ht]
      exact rightDiagram.pastIdentity w hw t ht

theorem labels_union (H K : History P E) (left right : World P E → World P E)
    (cross : ∀ w ∈ H.val, ∀ t ∈ K.val, left w = right t ↔ w = t)
    (e : MaybeEvent E ≃ MaybeEvent E)
    (leftLabels : ∀ w ∈ H.val, (left w).event = e.toFun w.event)
    (rightLabels : ∀ w ∈ K.val, (right w).event = e.toFun w.event) :
    ∀ w ∈ (unionHist H K).val, (glue H left right w).event = e.toFun w.event := by
  intro w member
  rcases mem_unionHist.mp member with member | member
  · rw [glue_left H left right member]
    exact leftLabels w member
  · rw [glue_right H K left right cross member]
    exact rightLabels w member

theorem union_image (H K H' K' : History P E) (left right : World P E → World P E)
    (cross : ∀ w ∈ H.val, ∀ t ∈ K.val, left w = right t ↔ w = t)
    (leftImage : MemberImage left H H') (rightImage : MemberImage right K K') :
    MemberImage (glue H left right) (unionHist H K) (unionHist H' K') := by
  intro w
  constructor
  · intro member
    rcases mem_unionHist.mp member with member | member
    · obtain ⟨t,old,equal⟩ := (leftImage w).mp member
      exact ⟨t,mem_unionHist.mpr (Or.inl old),equal.trans (glue_left H left right old).symm⟩
    · obtain ⟨t,old,equal⟩ := (rightImage w).mp member
      exact ⟨t,mem_unionHist.mpr (Or.inr old),equal.trans (glue_right H K left right cross old).symm⟩
  · rintro ⟨t,old,equal⟩
    rcases mem_unionHist.mp old with old | old
    · exact mem_unionHist.mpr (Or.inl ((leftImage w).mpr
        ⟨t,old,equal.trans (glue_left H left right old)⟩))
    · exact mem_unionHist.mpr (Or.inr ((rightImage w).mpr
        ⟨t,old,equal.trans (glue_right H K left right cross old)⟩))

theorem realized (H K : History P E) (left right : World P E → World P E)
    (leftDiagram : Diagram H left) (rightDiagram : Diagram K right)
    (cross : ∀ w ∈ H.val, ∀ t ∈ K.val, left w = right t ↔ w = t)
    (crossPasts : ∀ w ∈ H.val, ∀ t ∈ K.val,
      w.time = t.time ↔ (left w).time = (right t).time)
    (e : MaybeEvent E ≃ MaybeEvent E)
    (leftLabels : ∀ w ∈ H.val, (left w).event = e.toFun w.event)
    (rightLabels : ∀ w ∈ K.val, (right w).event = e.toFun w.event) :
    ∃ f : ListIso (World P E),
      (∀ w ∈ H.val, normalize f e w = left w) ∧
      (∀ w ∈ K.val, normalize f e w = right w) := by
  let U := unionHist H K
  have diagram := diagram_union H K left right leftDiagram rightDiagram cross crossPasts
  have labels := labels_union H K left right cross e leftLabels rightLabels
  obtain ⟨f,agrees⟩ := FiniteSeedDiagram.realized U.val.toList
    (fun w hw t before => mem_toList.mpr (U.time_subset (mem_toList.mp hw) t before))
    (glue H left right)
    (fun w hw t ht => diagram.injective w (mem_toList.mp hw) t (mem_toList.mp ht))
    (fun w hw => diagram.authors w (mem_toList.mp hw))
    (fun w hw => diagram.pasts w (mem_toList.mp hw))
    (fun w hw t ht => diagram.pastIdentity w (mem_toList.mp hw) t (mem_toList.mp ht))
    e (fun w hw => labels w (mem_toList.mp hw))
  exact ⟨f,
    fun w hw => (agrees w (mem_toList.mpr (mem_unionHist.mpr (Or.inl hw)))).trans
      (glue_left H left right hw),
    fun w hw => (agrees w (mem_toList.mpr (mem_unionHist.mpr (Or.inr hw)))).trans
      (glue_right H K left right cross hw)⟩

/-- The target history may choose any outer-list order or multiplicity.
Only membership must be the image of the two source histories. -/
theorem realized_image (H K H' K' : History P E) (left right : World P E → World P E)
    (leftDiagram : Diagram H left) (rightDiagram : Diagram K right)
    (cross : ∀ w ∈ H.val, ∀ t ∈ K.val, left w = right t ↔ w = t)
    (crossPasts : ∀ w ∈ H.val, ∀ t ∈ K.val,
      w.time = t.time ↔ (left w).time = (right t).time)
    (e : MaybeEvent E ≃ MaybeEvent E)
    (leftLabels : ∀ w ∈ H.val, (left w).event = e.toFun w.event)
    (rightLabels : ∀ w ∈ K.val, (right w).event = e.toFun w.event)
    (leftImage : MemberImage left H H') (rightImage : MemberImage right K K') :
    ∃ f : ListIso (World P E),
      (∀ w ∈ H.val, normalize f e w = left w) ∧
      (∀ w ∈ K.val, normalize f e w = right w) ∧
      MemberImage (normalize f e) (unionHist H K) (unionHist H' K') := by
  obtain ⟨f,leftAgrees,rightAgrees⟩ := realized H K left right leftDiagram rightDiagram
    cross crossPasts e leftLabels rightLabels
  refine ⟨f,leftAgrees,rightAgrees,?_⟩
  have image := union_image H K H' K' left right cross leftImage rightImage
  have agrees : ∀ w ∈ (unionHist H K).val, normalize f e w = glue H left right w := by
    intro w member
    rcases mem_unionHist.mp member with member | member
    · exact (leftAgrees w member).trans (glue_left H left right member).symm
    · exact (rightAgrees w member).trans (glue_right H K left right cross member).symm
  intro w
  rw [image w]
  constructor
  · rintro ⟨t,member,equal⟩
    exact ⟨t,member,equal.trans (agrees t member).symm⟩
  · rintro ⟨t,member,equal⟩
    exact ⟨t,member,equal.trans (agrees t member)⟩

/-- info: 'ModalDistribution.LowerBound.FiniteSeedPairDiagram.realized_image' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realized_image

end ModalDistribution.LowerBound.FiniteSeedPairDiagram
