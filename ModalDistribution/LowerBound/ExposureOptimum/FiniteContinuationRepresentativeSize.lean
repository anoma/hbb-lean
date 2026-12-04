import ModalDistribution.LowerBound.ExposureOptimum.ChangingExposureSearchSize

/-! # Raw-list bounds for finite continuation representatives

The explorer selects at most one representative per finite key. Its concrete
histories are constructed by exact anchor additions and fresh-null additions.
Their outer list lengths and every predecessor-list length satisfy an explicit
doubling recurrence. These bounds count repeated list entries.
-/

namespace ModalDistribution.LowerBound.FiniteContinuationRepresentativeSize

open FiniteFrontierExtension FiniteContinuationTransitions
open FiniteSeedErasure (maxPastLength length_le_maxPastLength)
open scoped PreHistory

variable {P E : Type}

theorem maxPastLength_le (xs : List (World P E)) (bound : Nat)
    (past : ∀ w ∈ xs, w.time.toList.length ≤ bound) : maxPastLength xs ≤ bound := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons w ws ih =>
    exact Nat.max_le.mpr ⟨past w (List.mem_cons_self ..),
      ih (fun u member => past u (List.mem_cons_of_mem _ member))⟩

def rawWidth (A H : History P E) : Nat :=
  max (maxPastLength A.val.toList) (max H.val.toList.length (maxPastLength H.val.toList))

theorem rawWidth_le_iff (A H : History P E) (bound : Nat) :
    rawWidth A H ≤ bound ↔
      maxPastLength A.val.toList ≤ bound ∧ H.val.toList.length ≤ bound ∧
        ∀ w ∈ H.val, w.time.toList.length ≤ bound := by
  constructor
  · intro width
    obtain ⟨anchor,outer,past⟩ := (Nat.max_le.mp width).imp_right Nat.max_le.mp
    exact ⟨anchor,outer,fun w member => Nat.le_trans
      (length_le_maxPastLength (mem_toList.mpr member)) past⟩
  · rintro ⟨anchor,outer,past⟩
    exact Nat.max_le.mpr ⟨anchor,Nat.max_le.mpr ⟨outer,
      maxPastLength_le _ _ (fun w member => past w (mem_toList.mp member))⟩⟩

theorem add_width_le {A H K : History P E} {bound : Nat}
    (width : rawWidth A H ≤ bound) (pastLength : K.val.toList.length ≤ bound+1)
    (within : K.val ⊆ H.val) (p : P) (label : MaybeEvent E) :
    rawWidth A (add H K p label) ≤ 2*bound+2 := by
  obtain ⟨anchor,outer,past⟩ := (rawWidth_le_iff A H bound).mp width
  apply (rawWidth_le_iff A (add H K p label) (2*bound+2)).mpr
  refine ⟨by omega,?_,?_⟩
  · change (H.val.toList ++ ((p,label,K.val)::K.val.toList)).length ≤ _
    simp only [List.length_append,List.length_cons]
    omega
  · intro w member
    rcases (mem_add within).mp member with old | rfl
    · have oldBound := past w old
      omega
    · exact Nat.le_trans pastLength (by omega)

variable [DecidableEq (World P E)]

theorem cut_length_le (H K : History P E) (member : K ∈ cuts H) :
    K.val.toList.length ≤ H.val.toList.length := by
  obtain ⟨mask,_,rfl⟩ := List.mem_map.mp member
  split
  · exact List.length_filter_le _ _
  · exact Nat.zero_le _

theorem freshPast_length_le {A H K : History P E} {bound : Nat}
    (width : rawWidth A H ≤ bound) (cut : K ∈ cuts H) :
    (freshPast A H K).val.toList.length ≤ bound+1 := by
  obtain ⟨anchor,outer,past⟩ := (rawWidth_le_iff A H bound).mp width
  have cutBound := Nat.le_trans (cut_length_le H K cut) outer
  have joined : maxPastLength (unionHist A H).val.toList ≤ bound := by
    apply maxPastLength_le
    intro w member
    rcases mem_unionHist.mp (mem_toList.mp member) with fixed | old
    · exact Nat.le_trans (length_le_maxPastLength (mem_toList.mpr fixed)) anchor
    · exact past w old
  have padding : paddingLength A H K ≤ bound+1 := by
    unfold paddingLength
    exact Nat.succ_le_succ (Nat.max_le.mpr ⟨joined,cutBound⟩)
  by_cases empty : K.val.toList = []
  · change (FiniteSeedErasure.pad K.val.toList (paddingLength A H K)).length ≤ _
    simp only [empty,FiniteSeedErasure.pad,List.length_nil]
    exact Nat.zero_le _
  · change (FiniteSeedErasure.pad K.val.toList (paddingLength A H K)).length ≤ _
    rw [FiniteSeedErasure.length_pad empty (by unfold paddingLength; omega)]
    exact padding

theorem next_width_le (participants : List P) (A H N : History P E)
    (member : N ∈ next participants A H) : rawWidth A N ≤ 2*rawWidth A H+2 := by
  rcases List.mem_append.mp member with anchor | fresh
  · obtain ⟨d,hd,within,_,rfl⟩ := (anchorNext_spec A H N).mp anchor
    have pastLength : d.time.toList.length ≤ rawWidth A H+1 := by
      have bound := Nat.le_trans (length_le_maxPastLength (mem_toList.mpr hd))
        ((rawWidth_le_iff A H _).mp (Nat.le_refl _)).1
      omega
    exact add_width_le (Nat.le_refl _) pastLength within d.place d.event
  · obtain ⟨K,cut,_,p,_,rfl⟩ := (nonseedNext_spec participants A H N).mp fresh
    apply add_width_le (Nat.le_refl _) (freshPast_length_le (Nat.le_refl _) cut)
    intro w member
    exact cuts_within H cut w ((mem_padded K _ w).mp member)

section GenericExplorer

variable {Rep Key : Type} [DecidableEq Key]

open FiniteRepresentativeReachability

theorem loop_growth (size : Rep → Nat) (key : Rep → Key) (start : Rep)
    (next : Rep → List Rep)
    (growth : ∀ a b, b ∈ next a → size b ≤ 2*size a+2)
    (fuel bound : Nat) (remaining : List Key) (seen : List Rep)
    (initial : size start ≤ bound) (prior : ∀ r ∈ seen, size r ≤ bound) :
    ∀ r ∈ loop key start next fuel remaining seen,
      size r+2 ≤ (bound+2)*2^fuel := by
  induction fuel generalizing bound remaining seen with
  | zero =>
    intro r member
    simpa only [loop,Nat.pow_zero,Nat.mul_one] using Nat.add_le_add_right (prior r member) 2
  | succ fuel ih =>
    simp only [loop]
    split
    · intro r member
      have old := prior r member
      have power : 1 ≤ 2^(fuel+1) := Nat.one_le_pow _ _ (by omega)
      have scaled := Nat.mul_le_mul_left (bound+2) power
      simp only [Nat.mul_one] at scaled
      omega
    · rename_i selected found
      have chosen := (pick_some key remaining (candidates start next seen) found).1
      have selectedBound : size selected ≤ 2*bound+2 := by
        rcases List.mem_cons.mp chosen with rfl | generated
        · omega
        · obtain ⟨r,member,step⟩ := List.mem_flatMap.mp generated
          have old := prior r member
          have increment := growth r selected step
          omega
      have all : ∀ r ∈ selected::seen, size r ≤ 2*bound+2 := by
        intro r member
        rcases List.mem_cons.mp member with rfl | old
        · exact selectedBound
        · have boundOld := prior r old
          omega
      intro r member
      have estimate := ih (2*bound+2) (remove remaining (key selected)) (selected::seen)
        (by omega) all r member
      calc
        size r+2 ≤ (2*bound+2+2)*2^fuel := estimate
        _ = ((bound+2)*2)*2^fuel := by congr 1; omega
        _ = (bound+2)*2^(fuel+1) := by
          simp only [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm (2^fuel) 2]

theorem explore_growth (size : Rep → Nat) (keys : List Key) (key : Rep → Key)
    (start : Rep) (next : Rep → List Rep)
    (growth : ∀ a b, b ∈ next a → size b ≤ 2*size a+2)
    {r : Rep} (member : r ∈ explore keys key start next) :
    size r+2 ≤ (size start+2)*2^keys.length :=
  loop_growth size key start next growth keys.length (size start) keys []
    (Nat.le_refl _) (fun _ impossible => by cases impossible) r member

end GenericExplorer

variable [DecidableEq P]

theorem representatives_width (participants : List P) (A Start : History P E)
    {H : History P E} (member : H ∈ FiniteContinuationReachability.representatives participants A Start) :
    rawWidth A H+2 ≤ (rawWidth A Start+2)*
      2^(FiniteContinuationState.allStates participants.length A.val.toList.length).length :=
  explore_growth (rawWidth A) _ _ Start (next participants A)
    (next_width_le participants A) member

omit [DecidableEq P] [DecidableEq (World P E)] in
theorem layer_width_le (A H : History P E) (ps : List P) :
    rawWidth A (ObservationClosure.layer H ps) ≤ rawWidth A H+ps.length := by
  obtain ⟨anchor,outer,past⟩ := (rawWidth_le_iff A H _).mp (Nat.le_refl _)
  apply (rawWidth_le_iff A (ObservationClosure.layer H ps) _).mpr
  refine ⟨by omega,?_,?_⟩
  · change ((ps.map (ObservationClosure.tick H)) ++ H.val.toList).length ≤ _
    simp only [List.length_append,List.length_map]
    omega
  · intro w member
    rcases ObservationClosure.mem_layer.mp member with ⟨p,_,rfl⟩ | old
    · exact Nat.le_trans outer (by omega)
    · have bound := past w old
      omega

omit [DecidableEq P] [DecidableEq (World P E)] in
theorem rebase_width_le (A H : History P E) : rawWidth A (rebase A H) ≤ rawWidth A H+1 := by
  obtain ⟨anchor,outer,past⟩ := (rawWidth_le_iff A H _).mp (Nat.le_refl _)
  apply (rawWidth_le_iff A (rebase A H) _).mpr
  refine ⟨by omega,?_,?_⟩
  · change (FiniteSeedErasure.pad H.val.toList (paddingLength A H H)).length ≤ _
    by_cases empty : H.val.toList = []
    · simp only [empty,FiniteSeedErasure.pad,List.length_nil]
      exact Nat.zero_le _
    · rw [FiniteSeedErasure.length_pad empty (by unfold paddingLength; omega)]
      apply Nat.succ_le_succ
      apply Nat.max_le.mpr
      refine ⟨?_,outer⟩
      apply maxPastLength_le
      intro w member
      rcases mem_unionHist.mp (mem_toList.mp member) with fixed | old
      · exact Nat.le_trans (length_le_maxPastLength (mem_toList.mpr fixed)) anchor
      · exact past w old
  · intro w member
    have bound := past w ((mem_padded H _ w).mp member)
    omega

omit [DecidableEq P] [DecidableEq (World P E)] in
theorem normalized_width_le (A H : History P E) (ps : List P) :
    rawWidth A (normalized A H ps) ≤ rawWidth A H+1+2*ps.length := by
  have first := layer_width_le A (rebase A H) ps
  have second := layer_width_le A (ObservationClosure.layer (rebase A H) ps) ps
  have base := rebase_width_le A H
  change rawWidth A (ObservationClosure.layer (ObservationClosure.layer (rebase A H) ps) ps) ≤ _
  omega

section ProtocolSignature

open BudgetDepth.Rounds (signature)
open ChangingExposureSearchSize (keyCount allStates_length)
open FiniteContinuationRepresentatives (reps)

variable {V : Type} [DecidableEq V]

local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

theorem reps_width (participants : List P) (A : History P (signature V).EventType)
    {H : History P (signature V).EventType} (member : H ∈ reps participants A) :
    rawWidth A H+2 ≤ (maxPastLength A.val.toList+2)*
      2^(keyCount participants.length A.val.toList.length) := by
  have bound := representatives_width participants A emptyHist member
  simpa only [rawWidth,emptyHist,maxPastLength,List.length_nil,
    PreHistory.toList,Nat.max_zero,allStates_length] using bound

theorem reps_outer_length (participants : List P) (A : History P (signature V).EventType)
    {H : History P (signature V).EventType} (member : H ∈ reps participants A) :
    H.val.toList.length+2 ≤ (maxPastLength A.val.toList+2)*
      2^(keyCount participants.length A.val.toList.length) := by
  have outer := ((rawWidth_le_iff A H _).mp (Nat.le_refl _)).2.1
  exact Nat.le_trans (Nat.add_le_add_right outer 2) (reps_width participants A member)

theorem reps_past_length (participants : List P) (A : History P (signature V).EventType)
    {H : History P (signature V).EventType} (member : H ∈ reps participants A)
    {w : World P (signature V).EventType} (inside : w ∈ H.val) :
    w.time.toList.length+2 ≤ (maxPastLength A.val.toList+2)*
      2^(keyCount participants.length A.val.toList.length) := by
  have past := ((rawWidth_le_iff A H _).mp (Nat.le_refl _)).2.2 w inside
  exact Nat.le_trans (Nat.add_le_add_right past 2) (reps_width participants A member)

theorem reps_normalized_length (participants : List P) (A : History P (signature V).EventType)
    {H : History P (signature V).EventType} (member : H ∈ reps participants A) (live : List P) :
    (normalized A H live).val.toList.length+1 ≤
      (maxPastLength A.val.toList+2)*2^(keyCount participants.length A.val.toList.length)+
        2*live.length := by
  have outer := ((rawWidth_le_iff A (normalized A H live) _).mp (Nat.le_refl _)).2.1
  have normalized := normalized_width_le A H live
  have representative := reps_width participants A member
  omega

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationRepresentativeSize.reps_outer_length'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reps_outer_length

end ProtocolSignature

end ModalDistribution.LowerBound.FiniteContinuationRepresentativeSize
