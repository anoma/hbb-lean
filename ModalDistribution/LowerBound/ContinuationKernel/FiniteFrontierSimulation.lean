import ModalDistribution.LowerBound.ContinuationKernel.FiniteFrontierSeedExtension
import ModalDistribution.LowerBound.ContinuationKernel.FiniteSeedErasure

/-! # Reifying a fresh continuation above a matching finite state

A nonempty past has infinitely many list presentations with exactly the same
members. Padding one such list yields a new tuple unequal to every anchor or
old tuple. Consequently each noninitial fresh step can be transferred while
retaining its author and any chosen label, including the null label.
-/

namespace ModalDistribution.LowerBound.FiniteFrontierExtension

open FiniteFrontierTypes FiniteSeedSummary
open scoped PreHistory

variable {P E : Type}

structure SameState (F H J : History P E) : Prop where
  types : SameTypes F H J
  summary : SameSummary F H J
  outside : SameOutside F H J

def padded (H : History P E) (n : Nat) : History P E :=
  ⟨.mk (FiniteSeedErasure.pad H.val.toList n),by
    apply hered_of_closed
    · intro w hw u hu
      exact (FiniteSeedErasure.mem_pad _ _ _).mpr
        (mem_toList.mpr (H.time_subset (mem_toList.mp ((FiniteSeedErasure.mem_pad _ _ _).mp hw)) u hu))
    · intro w hw
      exact H.time_hered (mem_toList.mp ((FiniteSeedErasure.mem_pad _ _ _).mp hw))⟩

theorem mem_padded (H : History P E) (n : Nat) (w : World P E) :
    w ∈ (padded H n).val ↔ w ∈ H.val :=
  (FiniteSeedErasure.mem_pad _ _ _).trans mem_toList

def paddingLength (F J L : History P E) : Nat :=
  max (FiniteSeedErasure.maxPastLength (unionHist F J).val.toList) L.val.toList.length + 1

def freshPast (F J L : History P E) : History P E := padded L (paddingLength F J L)

theorem freshPast_spec (F J L : History P E) (nonempty : ∃ w, w ∈ L.val)
    (p : P) (label : MaybeEvent E) :
    (∀ w, w ∈ (freshPast F J L).val ↔ w ∈ L.val) ∧
    (p,label,(freshPast F J L).val) ∉ (unionHist F J).val := by
  refine ⟨mem_padded L _,?_⟩
  have notNil : L.val.toList ≠ [] := by
    obtain ⟨w,hw⟩ := nonempty
    intro nil
    have member := mem_toList.mpr hw
    rw [nil] at member
    cases member
  have length : (freshPast F J L).val.toList.length = paddingLength F J L := by
    exact FiniteSeedErasure.length_pad notNil (by unfold paddingLength; omega)
  intro old
  have bound := FiniteSeedErasure.length_le_maxPastLength (mem_toList.mpr old)
  change (freshPast F J L).val.toList.length ≤ _ at bound
  rw [length] at bound
  unfold paddingLength at bound
  omega

/-- A finite-state matching cut can always be realized with a fresh tuple of
any prescribed label. The source step may create a new equivocation. -/
theorem simulate_nonseed {F H J K : History P E} {p : P} {label : MaybeEvent E}
    (same : SameState F H J) (within : K.val ⊆ H.val)
    (nonempty : ∃ w, w ∈ K.val)
    (fresh : (p,label,K.val) ∉ H.val) (outside : (p,label,K.val) ∉ F.val)
    (targetLabel : MaybeEvent E) :
    ∃ L : History P E, L.val ⊆ J.val ∧ (∃ w, w ∈ L.val) ∧
      (p,targetLabel,L.val) ∉ (unionHist F J).val ∧
      SameState F (add H K p label) (add J L p targetLabel) := by
  obtain ⟨L,withinL,cut,nonemptyL⟩ := transfer_cut_nonempty same.types K within nonempty
  let L' := freshPast F J L
  obtain ⟨member,freshAll⟩ := freshPast_spec F J L nonemptyL p targetLabel
  have withinL' : L'.val ⊆ J.val := fun w hw => withinL w ((member w).mp hw)
  have freshJ : (p,targetLabel,L'.val) ∉ J.val :=
    fun old => freshAll (mem_unionHist.mpr (Or.inr old))
  have outsideJ : (p,targetLabel,L'.val) ∉ F.val :=
    fun old => freshAll (mem_unionHist.mpr (Or.inl old))
  have cut' : SameCut F H J K L' := by
    refine ⟨fun u uf => (cut.1 u uf).trans (member u).symm,?_⟩
    intro q sequential
    apply (cut.2 q sequential).trans
    exact ⟨fun covered w hw author => (member w).mpr (covered w hw author),
      fun covered w hw author => (member w).mp (covered w hw author)⟩
  refine ⟨L',withinL',?_,freshAll,?_,?_,?_⟩
  · obtain ⟨w,hw⟩ := nonemptyL
    exact ⟨w,(member w).mpr hw⟩
  · exact sameTypes_add same.types cut' within withinL' fresh freshJ outside outsideJ
  · exact sameSummary_add same.types same.summary cut' within withinL' fresh freshJ outside outsideJ
  · exact sameOutside_add same.outside within withinL' outside outsideJ

/-- Exact anchor additions require no relabeling or tuple renaming. -/
theorem simulate_seed {F H J K : History P E} {p : P} {label : MaybeEvent E}
    (same : SameState F H J) (within : K.val ⊆ H.val)
    (fresh : (p,label,K.val) ∉ H.val) (seed : (p,label,K.val) ∈ F.val) :
    K.val ⊆ J.val ∧ (p,label,K.val) ∉ J.val ∧
      SameState F (add H K p label) (add J K p label) := by
  have withinJ : K.val ⊆ J.val := by
    intro w hw
    exact (same.summary.member w (F.time_subset seed w hw)).mp (within w hw)
  have freshJ : (p,label,K.val) ∉ J.val :=
    fun old => fresh ((same.summary.member _ seed).mpr old)
  obtain ⟨types,summary,outside⟩ := sameState_add_seed same.types same.summary same.outside
    seed within withinJ fresh freshJ
  exact ⟨withinJ,freshJ,⟨types,summary,outside⟩⟩

/-- info: 'ModalDistribution.LowerBound.FiniteFrontierExtension.simulate_nonseed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simulate_nonseed

end ModalDistribution.LowerBound.FiniteFrontierExtension
