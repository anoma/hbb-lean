import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationReachability
import ModalDistribution.LowerBound.ContinuationKernel.FiniteFrontierNormalization

/-! # Executable representative lookup for continuation guards

All representatives are computed once from the empty history and the fixed
anchors. Lookup compares finite summaries. Every history with anchored initial
tuples, every enumerated continuation, and every two-layer normalization of a
nonempty such history has a representative in this finite table.
-/

namespace ModalDistribution.LowerBound.FiniteContinuationRepresentatives

open FiniteFrontierExtension FiniteContinuationReachability
open ObservationClosure (layer twice mem_layer subset_layer)
open scoped PreHistory

variable {P E : Type} [DecidableEq P] [DecidableEq (World P E)]

def reps (participants : List P) (A : History P E) : List (History P E) :=
  representatives participants A emptyHist

def lookup (participants : List P) (A : History P E)
    (key : FiniteContinuationState.State) : Option (History P E) :=
  FiniteRepresentativeReachability.pick (FiniteContinuationState.summary participants A)
    [key] (reps participants A)

theorem lookup_sound (participants : List P) (A : History P E)
    {key : FiniteContinuationState.State} {H : History P E}
    (found : lookup participants A key = some H) :
    H ∈ reps participants A ∧ FiniteContinuationState.summary participants A H = key := by
  obtain ⟨member,matching⟩ := FiniteRepresentativeReachability.pick_some
    (FiniteContinuationState.summary participants A) [key] (reps participants A) found
  exact ⟨member,List.mem_singleton.mp matching⟩

theorem lookup_of_represented (participants : List P) (A : History P E)
    {key : FiniteContinuationState.State}
    (represented : ∃ H ∈ reps participants A, FiniteContinuationState.summary participants A H = key) :
    ∃ H, lookup participants A key = some H := by
  cases result : lookup participants A key with
  | some H => exact ⟨H,rfl⟩
  | none =>
    obtain ⟨H,member,matching⟩ := represented
    have impossible := FiniteRepresentativeReachability.pick_none
      (FiniteContinuationState.summary participants A) [key] (reps participants A) result H member
    exact (impossible (List.mem_singleton.mpr matching)).elim

theorem lookup_complete (participants : List P) (allP : ∀ p, p ∈ participants)
    (A H : History P E) (initial : InitialAnchors A emptyHist H) :
    ∃ J, lookup participants A (FiniteContinuationState.summary participants A H) = some J := by
  have reachable := (FiniteContinuationReachability.check_spec participants allP A emptyHist
    (FiniteContinuationState.summary participants A H)).mpr ⟨H,initial,rfl⟩
  change (reps participants A).any (fun J => decide
    (FiniteContinuationState.summary participants A J = FiniteContinuationState.summary participants A H)) = true
    at reachable
  obtain ⟨J,member,equal⟩ := List.any_eq_true.mp reachable
  exact lookup_of_represented participants A ⟨J,member,of_decide_eq_true equal⟩

theorem reps_initial (participants : List P) (A : History P E) {H : History P E}
    (member : H ∈ reps participants A) : InitialAnchors A emptyHist H := by
  have path := (representatives_spec participants A emptyHist).sound H member
  clear member
  induction path with
  | initial => exact ⟨fun _ hw => hw,fun _ hw fresh => (fresh hw).elim⟩
  | @step J K _ next ih =>
    exact ih.trans (step_initialAnchors (FiniteContinuationTransitions.next_sound participants A J K next).1)

theorem lookup_same_state (participants : List P) (allP : ∀ p, p ∈ participants)
    (A H : History P E) {J : History P E}
    (found : lookup participants A (FiniteContinuationState.summary participants A H) = some J) :
    SameState A H J :=
  (FiniteContinuationState.summary_eq_iff participants allP A H J).mp
    (lookup_sound participants A found).2.symm

theorem next_covered (participants : List P) (allP : ∀ p, p ∈ participants)
    (A : History P E) {H N : History P E} (member : H ∈ reps participants A)
    (step : N ∈ FiniteContinuationTransitions.next participants A H) :
    ∃ J, lookup participants A (FiniteContinuationState.summary participants A N) = some J :=
  lookup_complete participants allP A N ((reps_initial participants A member).trans
    (step_initialAnchors (FiniteContinuationTransitions.next_sound participants A H N step).1))

omit [DecidableEq P] [DecidableEq (World P E)] in
theorem layer_initial {A H : History P E} (nonempty : ∃ w, w ∈ H.val) (ps : List P) :
    InitialAnchors A H (layer H ps) := by
  refine ⟨subset_layer H ps,?_⟩
  intro w member fresh
  obtain ⟨p,_,rfl⟩ := (mem_layer.mp member).resolve_right fresh
  exact Or.inr nonempty

omit [DecidableEq P] [DecidableEq (World P E)] in
theorem normalized_initial {A H : History P E} (initial : InitialAnchors A emptyHist H)
    (nonempty : ∃ w, w ∈ H.val) (ps : List P) :
    InitialAnchors A emptyHist (normalized A H ps) := by
  have rebased : InitialAnchors A emptyHist (rebase A H) := by
    refine ⟨fun _ impossible => (mem_emptyHist _ impossible).elim,?_⟩
    intro w member fresh
    exact initial.2 w ((rebase_members A H w).mp member) fresh
  have present : ∃ w, w ∈ (rebase A H).val := by
    obtain ⟨w,member⟩ := nonempty
    exact ⟨w,(rebase_members A H w).mpr member⟩
  have first : InitialAnchors A (rebase A H) (layer (rebase A H) ps) := layer_initial present ps
  have second : InitialAnchors A (layer (rebase A H) ps) (twice (rebase A H) ps) :=
    layer_initial (by
      obtain ⟨w,member⟩ := present
      exact ⟨w,subset_layer _ _ w member⟩) ps
  exact rebased.trans (first.trans second)

theorem normalized_covered (participants : List P) (allP : ∀ p, p ∈ participants)
    (A H : History P E) (initial : InitialAnchors A emptyHist H)
    (nonempty : ∃ w, w ∈ H.val) (ps : List P) :
    ∃ J, lookup participants A
      (FiniteContinuationState.summary participants A (normalized A H ps)) = some J :=
  lookup_complete participants allP A _ (normalized_initial initial nonempty ps)

theorem normalized_representative (participants : List P) (allP : ∀ p, p ∈ participants)
    (A : History P E) {H : History P E} (member : H ∈ reps participants A)
    (nonempty : ∃ w, w ∈ H.val) (ps : List P) :
    ∃ J, lookup participants A
      (FiniteContinuationState.summary participants A (normalized A H ps)) = some J :=
  normalized_covered participants allP A H (reps_initial participants A member) nonempty ps

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationRepresentatives.lookup_complete' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lookup_complete

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationRepresentatives.normalized_representative' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalized_representative

end ModalDistribution.LowerBound.FiniteContinuationRepresentatives
