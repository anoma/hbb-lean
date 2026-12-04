import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationTransitions
import ModalDistribution.LowerBound.ContinuationKernel.FiniteRepresentativeReachability

/-! # Deciding finite-state reachability through unbounded continuations

Representative exploration terminates after at most the finite state-list
length selections. The concrete representative histories have no imposed
size or depth bound. The Boolean checker is exact for arbitrary finite
extensions in which every newly added initial tuple is a fixed anchor.
-/

namespace ModalDistribution.LowerBound.FiniteContinuationReachability

open FiniteFrontierExtension FiniteContinuationTransitions
open FiniteRepresentativeReachability (Reach)
open scoped PreHistory

variable {P E : Type} [DecidableEq P] [DecidableEq (World P E)]

def representatives (participants : List P) (F Start : History P E) : List (History P E) :=
  FiniteRepresentativeReachability.explore
    (FiniteContinuationState.allStates participants.length F.val.toList.length)
    (FiniteContinuationState.summary participants F) Start (next participants F)

def check (participants : List P) (F Start : History P E)
    (target : FiniteContinuationState.State) : Bool :=
  FiniteRepresentativeReachability.check
    (FiniteContinuationState.allStates participants.length F.val.toList.length)
    (FiniteContinuationState.summary participants F) Start (next participants F) target

theorem representatives_length (participants : List P) (F Start : History P E) :
    (representatives participants F Start).length ≤
      (FiniteContinuationState.allStates participants.length F.val.toList.length).length :=
  FiniteRepresentativeReachability.explore_length _ _ _ _

theorem representatives_spec (participants : List P) (F Start : History P E) :
    FiniteRepresentativeReachability.Result (FiniteContinuationState.summary participants F)
      Start (next participants F) (representatives participants F Start) :=
  FiniteRepresentativeReachability.explore_spec _ _
    (FiniteContinuationState.summary_mem participants F) _ _

private theorem simulation (participants : List P) (allP : ∀ p, p ∈ participants)
    (F : History P E) (H J N : History P E)
    (same : FiniteContinuationState.summary participants F H = FiniteContinuationState.summary participants F J)
    (step : Step F H N) : ∃ N' ∈ next participants F J,
      FiniteContinuationState.summary participants F N' = FiniteContinuationState.summary participants F N := by
  obtain ⟨N',member,matching⟩ := step_complete participants allP
    ((FiniteContinuationState.summary_eq_iff participants allP F H J).mp same) step
  exact ⟨N',member,((FiniteContinuationState.summary_eq_iff participants allP F N N').mpr matching).symm⟩

theorem check_path_spec (participants : List P) (allP : ∀ p, p ∈ participants)
    (F Start : History P E) (target : FiniteContinuationState.State) :
    check participants F Start target = true ↔
      ∃ N, Reach (Step F) Start N ∧ FiniteContinuationState.summary participants F N = target :=
  FiniteRepresentativeReachability.check_spec _ _ (FiniteContinuationState.summary_mem participants F)
    Start (next participants F) (Step F)
    (fun H N member => (next_sound participants F H N member).1)
    (simulation participants allP F) target

/-- The only restriction on fresh initial tuples in a finite continuation. -/
def InitialAnchors (F Start Target : History P E) : Prop :=
  Start.val ⊆ Target.val ∧
    ∀ w ∈ Target.val, w ∉ Start.val → w ∈ F.val ∨ ∃ u, u ∈ w.time

omit [DecidableEq P] [DecidableEq (World P E)] in
theorem InitialAnchors.trans {F H J K : History P E}
    (left : InitialAnchors F H J) (right : InitialAnchors F J K) : InitialAnchors F H K := by
  refine ⟨fun w hw => right.1 w (left.1 w hw),?_⟩
  intro w hw fresh
  by_cases middle : w ∈ J.val
  · exact left.2 w middle fresh
  · exact right.2 w hw middle

omit [DecidableEq P] [DecidableEq (World P E)] in
theorem step_initialAnchors {F H N : History P E} (step : Step F H N) : InitialAnchors F H N := by
  obtain ⟨K,p,label,within,_,initial,rfl⟩ := step
  refine ⟨subset_add H K p label,?_⟩
  intro w hw fresh
  have equal := ((mem_add within).mp hw).resolve_left fresh
  rw [equal]
  exact initial

omit [DecidableEq P] [DecidableEq (World P E)] in
theorem path_initialAnchors {F Start N : History P E} (path : Reach (Step F) Start N) :
    InitialAnchors F Start N := by
  induction path with
  | initial => exact ⟨fun _ hw => hw,fun _ hw fresh => (fresh hw).elim⟩
  | step _ edge ih => exact ih.trans (step_initialAnchors edge)

omit [DecidableEq P] [DecidableEq (World P E)] in
private theorem prepend {A : Type} {R : A → A → Prop} {a b c : A}
    (edge : R a b) (path : Reach R b c) : Reach R a c := by
  induction path with
  | initial => exact .step .initial edge
  | step _ next ih => exact .step ih next

omit [DecidableEq P] in
private theorem extension_path_bounded (F Target : History P E) (fuel : Nat) :
    ∀ Start : History P E, InitialAnchors F Start Target →
      (missing Target Start).length ≤ fuel →
      ∃ N, Reach (Step F) Start N ∧ ∀ w, w ∈ N.val ↔ w ∈ Target.val := by
  induction fuel with
  | zero =>
    intro Start extension bound
    refine ⟨Start,.initial,?_⟩
    intro w
    refine ⟨extension.1 w,?_⟩
    intro member
    by_cases old : w ∈ Start.val
    · exact old
    · have positive := List.length_pos_of_mem (mem_missing.mpr ⟨member,old⟩)
      omega
  | succ fuel ih =>
    intro Start extension bound
    by_cases more : ∃ w, w ∈ missing Target Start
    · obtain ⟨w,member,fresh,within⟩ := first_missing more
      let K : History P E := ⟨w.time,Target.time_hered member⟩
      let Middle := add Start K w.place w.event
      have step : Step F Start Middle :=
        ⟨K,w.place,w.event,within,fresh,extension.2 w member fresh,rfl⟩
      have onward : InitialAnchors F Middle Target := by
        refine ⟨?_,?_⟩
        · intro z hz
          rcases (mem_add within).mp hz with old | equal
          · exact extension.1 z old
          · exact equal.symm ▸ member
        · intro z hz outside
          exact extension.2 z hz (fun old => outside (subset_add Start K w.place w.event z old))
      have lower := missing_add_lt (Target := Target) (H := Start) (K := K)
        (p := w.place) (label := w.event) within fresh member
      have remaining : (missing Target Middle).length ≤ fuel := by
        change (missing Target (add Start K w.place w.event)).length ≤ fuel
        omega
      obtain ⟨N,path,members⟩ := ih Middle onward remaining
      exact ⟨N,prepend step path,members⟩
    · refine ⟨Start,.initial,?_⟩
      intro w
      refine ⟨extension.1 w,?_⟩
      intro member
      by_cases old : w ∈ Start.val
      · exact old
      · exact (more ⟨w,mem_missing.mpr ⟨member,old⟩⟩).elim

omit [DecidableEq P] in
theorem extension_path {F Start Target : History P E} (extension : InitialAnchors F Start Target) :
    ∃ N, Reach (Step F) Start N ∧ ∀ w, w ∈ N.val ↔ w ∈ Target.val :=
  extension_path_bounded F Target (missing Target Start).length Start extension (Nat.le_refl _)

/-- Exact finite-state reachability through arbitrary finite extensions.
Neither the extension depth nor its number of tuples is bounded. -/
theorem check_spec (participants : List P) (allP : ∀ p, p ∈ participants)
    (F Start : History P E) (target : FiniteContinuationState.State) :
    check participants F Start target = true ↔
      ∃ N, InitialAnchors F Start N ∧ FiniteContinuationState.summary participants F N = target := by
  rw [check_path_spec participants allP F Start target]
  constructor
  · rintro ⟨N,path,equal⟩
    exact ⟨N,path_initialAnchors path,equal⟩
  · rintro ⟨Target,extension,equal⟩
    obtain ⟨N,path,members⟩ := extension_path extension
    have matching := (FiniteContinuationState.summary_eq_iff participants allP F N Target).mpr
      (SameState.of_members F N Target members)
    exact ⟨N,path,matching.trans equal⟩

/-- Each selected concrete representative uses only exact anchors and fresh
null tuples beyond the supplied initial history. -/
theorem representatives_null (participants : List P) (F Start : History P E)
    {N : History P E} (member : N ∈ representatives participants F Start) : NullExtension F Start N := by
  have path := (representatives_spec participants F Start).sound N member
  clear member
  induction path with
  | initial => exact ⟨fun _ hw => hw,fun _ hw fresh => (fresh hw).elim⟩
  | @step H J _ edge ih => exact ih.trans (next_sound participants F H J edge).2

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationReachability.check_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_spec

end ModalDistribution.LowerBound.FiniteContinuationReachability
