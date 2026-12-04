import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationState
import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationSimulation

/-! # Executable transitions from finite-state representatives

For a concrete representative history, enumerate every hereditary cut, every
enabled exact anchor, and one fresh null action per participant above each
nonempty cut. Equal continuation states have exactly the same sets of next
state keys. Fresh non-anchor actions may have arbitrary labels in the source;
the representative graph uses only null labels for them.

The transition relation requires each new initial tuple to be an exact
anchor. Applications must include every initial null and free proposal in
the anchor history and forbid other non-anchor initial permissions.
-/

namespace ModalDistribution.LowerBound.FiniteContinuationTransitions

open FiniteFrontierTypes FiniteFrontierExtension
open scoped PreHistory

variable {P E : Type} [DecidableEq (World P E)]

abbrev H (P E : Type) := History P E
abbrev W (P E : Type) := World P E

def ClosedMask (H₀ : H P E) (mask : W P E → Bool) : Prop :=
  ∀ w ∈ H₀.val.toList, mask w = true → ∀ u ∈ w.time.toList, mask u = true

instance closedMaskDecidable (H₀ : H P E) (mask : W P E → Bool) :
    Decidable (ClosedMask H₀ mask) := by unfold ClosedMask; infer_instance

def cut (H₀ : H P E) (mask : W P E → Bool) (closed : ClosedMask H₀ mask) : H P E :=
  ⟨.mk (H₀.val.toList.filter mask),hered_of_closed _
    (by
      intro w hw u hu
      obtain ⟨wh,wm⟩ := List.mem_filter.mp hw
      exact List.mem_filter.mpr
        ⟨mem_toList.mpr (H₀.time_subset (mem_toList.mp wh) u hu),
          closed w wh wm u (mem_toList.mpr hu)⟩)
    (by
      intro w hw
      exact H₀.time_hered (mem_toList.mp (List.mem_filter.mp hw).1))⟩

omit [DecidableEq (World P E)] in
theorem mem_cut (H₀ : H P E) (mask : W P E → Bool) (closed : ClosedMask H₀ mask) (w : W P E) :
    w ∈ (cut H₀ mask closed).val ↔ w ∈ H₀.val ∧ mask w = true := by
  change w ∈ H₀.val.toList.filter mask ↔ _
  simp only [List.mem_filter,mem_toList]

def cuts (H₀ : H P E) : List (H P E) :=
  (ExposureProfileEnvironment.profiles H₀.val.toList).map fun mask =>
    if closed : ClosedMask H₀ mask then cut H₀ mask closed else emptyHist

theorem cuts_within (H₀ : H P E) {K : H P E} (member : K ∈ cuts H₀) : K.val ⊆ H₀.val := by
  obtain ⟨mask,_,rfl⟩ := List.mem_map.mp member
  split
  · exact fun w hw => ((mem_cut ..).mp hw).1
  · exact fun w hw => (mem_emptyHist w hw).elim

theorem cuts_complete (H₀ K : H P E) (within : K.val ⊆ H₀.val) :
    ∃ L ∈ cuts H₀, ∀ w, w ∈ L.val ↔ w ∈ K.val := by
  let wanted : W P E → Bool := fun w => decide (w ∈ K.val.toList)
  obtain ⟨mask,member,agree⟩ := ExposureProfileEnvironment.profiles_complete_on H₀.val.toList wanted
  have matching (w : W P E) (wh : w ∈ H₀.val) : mask w = true ↔ w ∈ K.val := by
    rw [agree w (mem_toList.mpr wh)]
    simp only [wanted,decide_eq_true_eq,mem_toList]
  have closed : ClosedMask H₀ mask := by
    intro w wh wm u uw
    have wH := mem_toList.mp wh
    have uH := H₀.time_subset wH u (mem_toList.mp uw)
    exact (matching u uH).mpr (K.time_subset ((matching w wH).mp wm) u (mem_toList.mp uw))
  refine ⟨cut H₀ mask closed,List.mem_map.mpr ⟨mask,member,by simp only [dif_pos closed]⟩,?_⟩
  intro w
  rw [mem_cut]
  exact ⟨fun h => (matching w h.1).mp h.2,
    fun h => ⟨within w h,(matching w (within w h)).mpr h⟩⟩

def anchorEnabled (H₀ : H P E) (d : W P E) : Bool :=
  decide (∀ u ∈ d.time.toList, u ∈ H₀.val.toList) && !decide (d ∈ H₀.val.toList)

theorem anchorEnabled_spec (H₀ : H P E) (d : W P E) :
    anchorEnabled H₀ d = true ↔ d.time ⊆ H₀.val ∧ d ∉ H₀.val := by
  simp only [anchorEnabled,Bool.and_eq_true,not_decide_eq_true,decide_eq_true_eq,mem_toList]
  rfl

def anchorNext (F H₀ : H P E) : List (H P E) :=
  F.val.toList.attach.flatMap fun entry =>
    if anchorEnabled H₀ entry.val then
      [add H₀ ⟨entry.val.time,F.time_hered (mem_toList.mp entry.property)⟩ entry.val.place entry.val.event]
    else []

theorem anchorNext_spec (F H₀ N : H P E) :
    N ∈ anchorNext F H₀ ↔ ∃ d, ∃ hd : d ∈ F.val, d.time ⊆ H₀.val ∧ d ∉ H₀.val ∧
      N = add H₀ ⟨d.time,F.time_hered hd⟩ d.place d.event := by
  constructor
  · intro member
    obtain ⟨entry,_,member⟩ := List.mem_flatMap.mp member
    split at member
    · rename_i enabled
      have condition := (anchorEnabled_spec H₀ entry.val).mp enabled
      exact ⟨entry.val,mem_toList.mp entry.property,condition.1,condition.2,
        List.mem_singleton.mp member⟩
    · cases member
  · rintro ⟨d,hd,within,fresh,rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨⟨d,mem_toList.mpr hd⟩,List.mem_attach _ _,?_⟩
    have enabled := (anchorEnabled_spec H₀ d).mpr ⟨within,fresh⟩
    simp only [enabled,if_true,List.mem_singleton]

def freshNull (F H₀ K : H P E) (p : P) : H P E :=
  add H₀ (freshPast F H₀ K) p †

def nonseedNext (participants : List P) (F H₀ : H P E) : List (H P E) :=
  (cuts H₀).flatMap fun K =>
    if K.val.toList = [] then [] else participants.map (freshNull F H₀ K)

theorem nonseedNext_spec (participants : List P) (F H₀ N : H P E) :
    N ∈ nonseedNext participants F H₀ ↔
      ∃ K ∈ cuts H₀, (∃ w, w ∈ K.val) ∧ ∃ p ∈ participants, N = freshNull F H₀ K p := by
  constructor
  · intro member
    obtain ⟨K,hK,member⟩ := List.mem_flatMap.mp member
    split at member
    · cases member
    · rename_i nonempty
      obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil K.val.toList nonempty
      obtain ⟨p,hp,equal⟩ := List.mem_map.mp member
      exact ⟨K,hK,⟨w,mem_toList.mp hw⟩,p,hp,equal.symm⟩
  · rintro ⟨K,hK,⟨w,hw⟩,p,hp,rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨K,hK,?_⟩
    have nonempty : K.val.toList ≠ [] := by
      intro nil
      have member := mem_toList.mpr hw
      rw [nil] at member
      cases member
    simp only [if_neg nonempty]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩

def next (participants : List P) (F H₀ : H P E) : List (H P E) :=
  anchorNext F H₀ ++ nonseedNext participants F H₀

/-- A single fresh action; a new initial action must be an exact anchor. -/
def Step (F H₀ N : H P E) : Prop :=
  ∃ K : H P E, ∃ p : P, ∃ label : MaybeEvent E,
    K.val ⊆ H₀.val ∧ (p,label,K.val) ∉ H₀.val ∧
    ((p,label,K.val) ∈ F.val ∨ ∃ w, w ∈ K.val) ∧ N = add H₀ K p label

theorem next_sound (participants : List P) (F H₀ N : H P E)
    (member : N ∈ next participants F H₀) : Step F H₀ N ∧ NullExtension F H₀ N := by
  rcases List.mem_append.mp member with anchor | other
  · obtain ⟨d,hd,within,fresh,rfl⟩ := (anchorNext_spec F H₀ N).mp anchor
    let K : H P E := ⟨d.time,F.time_hered hd⟩
    refine ⟨⟨K,d.place,d.event,within,fresh,Or.inl hd,rfl⟩,subset_add _ _ _ _,?_⟩
    intro w hw absent
    have equal := ((mem_add within).mp hw).resolve_left absent
    exact Or.inl (equal.symm ▸ hd)
  · obtain ⟨K,hK,nonempty,p,_,rfl⟩ := (nonseedNext_spec participants F H₀ N).mp other
    obtain ⟨members,fresh⟩ := freshPast_spec F H₀ K nonempty p († : MaybeEvent E)
    have within : (freshPast F H₀ K).val ⊆ H₀.val :=
      fun w hw => cuts_within H₀ hK w ((members w).mp hw)
    have nonempty' : ∃ w, w ∈ (freshPast F H₀ K).val := by
      obtain ⟨w,hw⟩ := nonempty
      exact ⟨w,(members w).mpr hw⟩
    refine ⟨⟨freshPast F H₀ K,p,†,within,
      fun old => fresh (mem_unionHist.mpr (Or.inr old)),Or.inr nonempty',rfl⟩,subset_add _ _ _ _,?_⟩
    intro w hw absent
    have equal := ((mem_add within).mp hw).resolve_left absent
    exact Or.inr (by rw [equal]; rfl)

/-- Replace a non-anchor action by its canonical fresh-null representative
above an enumerated cut with the same members. -/
theorem nonseed_complete (participants : List P) (allP : ∀ p, p ∈ participants)
    {F H₀ K : H P E} {p : P} {label : MaybeEvent E}
    (within : K.val ⊆ H₀.val) (nonempty : ∃ w, w ∈ K.val)
    (fresh : (p,label,K.val) ∉ H₀.val) (outside : (p,label,K.val) ∉ F.val) :
    ∃ N ∈ nonseedNext participants F H₀, SameState F (add H₀ K p label) N := by
  obtain ⟨L,hL,membersL⟩ := cuts_complete H₀ K within
  have nonemptyL : ∃ w, w ∈ L.val := by
    obtain ⟨w,hw⟩ := nonempty
    exact ⟨w,(membersL w).mpr hw⟩
  let J := freshPast F H₀ L
  obtain ⟨membersJ,freshJ⟩ := freshPast_spec F H₀ L nonemptyL p († : MaybeEvent E)
  have matching (w : W P E) : w ∈ K.val ↔ w ∈ J.val :=
    (membersL w).symm.trans (membersJ w).symm
  have withinJ : J.val ⊆ H₀.val := fun w hw => within w ((matching w).mpr hw)
  have freshH : (p,†,J.val) ∉ H₀.val := fun old => freshJ (mem_unionHist.mpr (Or.inr old))
  have outsideJ : (p,†,J.val) ∉ F.val := fun old => freshJ (mem_unionHist.mpr (Or.inl old))
  have same : SameState F H₀ H₀ := SameState.of_members F H₀ H₀ (fun _ => Iff.rfl)
  have cutMatch : SameCut F H₀ H₀ K J := by
    refine ⟨fun w _ => matching w,?_⟩
    intro q _
    exact ⟨fun covered w hw author => (matching w).mp (covered w hw author),
      fun covered w hw author => (matching w).mpr (covered w hw author)⟩
  refine ⟨freshNull F H₀ L p,(nonseedNext_spec participants F H₀ _).mpr
    ⟨L,hL,nonemptyL,p,allP p,rfl⟩,?_,?_,?_⟩
  · exact sameTypes_add same.types cutMatch within withinJ fresh freshH outside outsideJ
  · exact sameSummary_add same.types same.summary cutMatch within withinJ fresh freshH outside outsideJ
  · exact sameOutside_add same.outside within withinJ outside outsideJ

/-- Every admissible source step has an enumerated successor at any history
with the same finite continuation state. -/
theorem step_complete (participants : List P) (allP : ∀ p, p ∈ participants)
    {F H₀ J N : H P E} (same : SameState F H₀ J) (step : Step F H₀ N) :
    ∃ N' ∈ next participants F J, SameState F N N' := by
  obtain ⟨K,p,label,within,fresh,initial,rfl⟩ := step
  by_cases anchor : (p,label,K.val) ∈ F.val
  · obtain ⟨withinJ,freshJ,matching⟩ := simulate_seed same within fresh anchor
    refine ⟨add J K p label,List.mem_append.mpr (Or.inl ?_),matching⟩
    apply (anchorNext_spec F J _).mpr
    exact ⟨(p,label,K.val),anchor,withinJ,freshJ,rfl⟩
  · have nonempty := initial.resolve_left anchor
    obtain ⟨L,withinJ,nonemptyL,freshL,matching⟩ :=
      simulate_nonseed same within nonempty fresh anchor († : MaybeEvent E)
    have freshJ : (p,†,L.val) ∉ J.val := fun old => freshL (mem_unionHist.mpr (Or.inr old))
    have outsideJ : (p,†,L.val) ∉ F.val := fun old => freshL (mem_unionHist.mpr (Or.inl old))
    obtain ⟨N',member,matching'⟩ := nonseed_complete participants allP withinJ nonemptyL freshJ outsideJ
    exact ⟨N',List.mem_append.mpr (Or.inr member),matching.trans matching'⟩

variable [DecidableEq P]

/-- Exact successor-key simulation for the generic representative explorer. -/
theorem next_same_key (participants : List P) (allP : ∀ p, p ∈ participants)
    {F H₀ J : H P E}
    (same : FiniteContinuationState.summary participants F H₀ = FiniteContinuationState.summary participants F J)
    {N : H P E} (member : N ∈ next participants F H₀) :
    ∃ N' ∈ next participants F J,
      FiniteContinuationState.summary participants F N = FiniteContinuationState.summary participants F N' := by
  have matching := (FiniteContinuationState.summary_eq_iff participants allP F H₀ J).mp same
  obtain ⟨N',inNext,related⟩ := step_complete participants allP matching (next_sound participants F H₀ N member).1
  exact ⟨N',inNext,(FiniteContinuationState.summary_eq_iff participants allP F N N').mpr related⟩

theorem next_keys_iff (participants : List P) (allP : ∀ p, p ∈ participants)
    {F H₀ J : H P E}
    (same : FiniteContinuationState.summary participants F H₀ = FiniteContinuationState.summary participants F J)
    (key : FiniteContinuationState.State) :
    key ∈ (next participants F H₀).map (FiniteContinuationState.summary participants F) ↔
      key ∈ (next participants F J).map (FiniteContinuationState.summary participants F) := by
  constructor
  · rintro member
    obtain ⟨N,hN,equal⟩ := List.mem_map.mp member
    obtain ⟨N',hN',matching⟩ := next_same_key participants allP same hN
    exact List.mem_map.mpr ⟨N',hN',matching.symm.trans equal⟩
  · rintro member
    obtain ⟨N,hN,equal⟩ := List.mem_map.mp member
    obtain ⟨N',hN',matching⟩ := next_same_key participants allP same.symm hN
    exact List.mem_map.mpr ⟨N',hN',matching.symm.trans equal⟩

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationTransitions.next_same_key' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms next_same_key

end ModalDistribution.LowerBound.FiniteContinuationTransitions
