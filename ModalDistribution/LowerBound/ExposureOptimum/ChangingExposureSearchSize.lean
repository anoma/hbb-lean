import ModalDistribution.LowerBound.ExposureOptimum.ChangingExposureOptimumSearch
import ModalDistribution.LowerBound.SeedSearch.SeedSearchSize

/-! # Explicit finite-list bounds for changing-exposure search

All lengths count repeated entries. These bounds describe the executable
enumerations, not machine time: comparisons and supplied table functions
remain computational inputs, and the present implementation does not memoize
the representative table or the computed safety kernel.
-/

namespace ModalDistribution.LowerBound.ChangingExposureSearchSize

open BudgetDepth.Rounds (signature)
open FiniteContinuationState FiniteContinuationRepresentatives
open FiniteContinuationKernel FiniteContinuationTransitions
open FiniteFrontierTypes.Executable (words words_length)
open scoped PreHistory

variable {α β P V : Type}

private theorem flatMap_length_const (xs : List α) (f : α → List β) (n : Nat)
    (length : ∀ a ∈ xs, (f a).length = n) :
    (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatMap_cons,List.length_append,length a (List.mem_cons_self ..),
      ih (fun b hb => length b (List.mem_cons_of_mem _ hb)),List.length_cons]
    simp only [Nat.add_mul,Nat.one_mul,Nat.add_comm]

private theorem flatMap_length_le (xs : List α) (f : α → List β) (n : Nat)
    (length : ∀ a ∈ xs, (f a).length ≤ n) :
    (xs.flatMap f).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    have head := length a (List.mem_cons_self ..)
    have tail := ih (fun b hb => length b (List.mem_cons_of_mem _ hb))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def keyCount (participants anchors : Nat) : Nat := 2 ^ width participants anchors

theorem allStates_length (n f : Nat) : (allStates n f).length = keyCount n f := by
  calc
    (allStates n f).length = 2^n * (2^(typeCount n f) * (2^n * (2^f * (2^f * 2^n)))) := by
      unfold allStates
      rw [flatMap_length_const (words n) _ (2^(typeCount n f) * (2^n * (2^f * (2^f * 2^n)))),words_length]
      intro _ _
      rw [flatMap_length_const (words (typeCount n f)) _ (2^n * (2^f * (2^f * 2^n))),words_length]
      intro _ _
      rw [flatMap_length_const (words n) _ (2^f * (2^f * 2^n)),words_length]
      intro _ _
      rw [flatMap_length_const (words f) _ (2^f * 2^n),words_length]
      intro _ _
      rw [flatMap_length_const (words f) _ (2^n),words_length]
      intro _ _
      simp only [List.length_map,words_length]
    _ = keyCount n f := by
      simp only [← Nat.pow_add,keyCount,width]
      congr 1
      omega

variable [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

abbrev Hist (P V : Type) := History P (signature V).EventType

theorem reps_length (participants : List P) (A : Hist P V) :
    (reps participants A).length ≤ keyCount participants.length A.val.toList.length := by
  simpa only [reps,allStates_length] using
    FiniteContinuationReachability.representatives_length participants A emptyHist

theorem nodes_length (participants : List P) (values : List V) (A : Hist P V) :
    (nodes participants values A).length = (reps participants A).length * (values.length * values.length) := by
  unfold nodes
  apply flatMap_length_const
  intro _ _
  apply flatMap_length_const
  intro _ _
  exact List.length_map _

theorem nodes_length_le (participants : List P) (values : List V) (A : Hist P V) :
    (nodes participants values A).length ≤
      keyCount participants.length A.val.toList.length * (values.length * values.length) := by
  rw [nodes_length]
  exact Nat.mul_le_mul_right _ (reps_length participants A)

theorem cuts_length (H : Hist P V) : (cuts H).length = 2 ^ H.val.toList.length := by
  simp only [cuts,List.length_map,ExposureProfileEnvironment.profiles_length]

theorem anchorNext_length_le (A H : Hist P V) :
    (anchorNext A H).length ≤ A.val.toList.length := by
  have bound := flatMap_length_le A.val.toList.attach
    (fun entry => if anchorEnabled H entry.val then
      [FiniteFrontierExtension.add H ⟨entry.val.time,A.time_hered (mem_toList.mp entry.property)⟩
        entry.val.place entry.val.event] else []) 1 (by
      intro entry _
      split <;> simp)
  simpa only [anchorNext,List.length_attach,Nat.mul_one] using bound

theorem nonseedNext_length_le (participants : List P) (A H : Hist P V) :
    (nonseedNext participants A H).length ≤ 2 ^ H.val.toList.length * participants.length := by
  have bound := flatMap_length_le (cuts H)
    (fun K => if K.val.toList = [] then [] else participants.map (freshNull A H K))
    participants.length (by intro K _; split <;> simp)
  simpa only [nonseedNext,cuts_length] using bound

theorem next_length_le (participants : List P) (A H : Hist P V) :
    (next participants A H).length ≤
      A.val.toList.length + 2 ^ H.val.toList.length * participants.length := by
  have anchor := anchorNext_length_le A H
  have other := nonseedNext_length_le participants A H
  simpa only [next,List.length_append] using Nat.add_le_add anchor other

theorem extensionNext_length_le (participants : List P) (values : List V)
    (bases : V → List (List P)) (table : ExposureProfileEnvironment.Table P V) (B : V → Nat)
    (A H : Hist P V) (a v : V) :
    (extensionNext participants values bases table B A H a v).length ≤
      A.val.toList.length + 2 ^ H.val.toList.length * participants.length := by
  simp only [extensionNext,List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (next_length_le participants A H)

theorem normalizationNext_length_le (participants : List P) (learners : List V)
    (bases : V → List (List P)) (table : ExposureProfileEnvironment.Table P V)
    (A H : Hist P V) (a v : V) :
    (normalizationNext participants learners bases table A H a v).length ≤
      2 ^ participants.length * (1 + learners.length) := by
  unfold normalizationNext
  split
  · exact Nat.zero_le _
  · rw [← SeedSearchSize.liveLists_length participants]
    apply flatMap_length_le
    intro live _
    have branch := flatMap_length_le learners
      (fun b => if crossCheck participants bases table H live a b then
        [atHistory participants A (FiniteFrontierExtension.normalized A H live) b v] else []) 1
      (by intro b _; split <;> simp)
    simp only [List.length_cons,Nat.mul_one] at branch ⊢
    omega

omit [DecidableEq P] [DecidableEq V] in
theorem anchors_length (participants : List P) (values : List V) (F : Hist P V) :
    (InitialContinuationAnchors.anchors participants values F).val.toList.length =
      F.val.toList.length + participants.length * (1 + values.length) := by
  change (F.val.toList ++ InitialContinuationAnchors.initialList participants values).length = _
  rw [List.length_append]
  congr 1
  unfold InitialContinuationAnchors.initialList
  apply flatMap_length_const
  intro _ _
  simp only [List.length_cons,List.length_map]
  exact Nat.add_comm _ _

omit [DecidableEq P] [DecidableEq V] in
theorem listsUpTo_length_le (alphabet : List α) (bound : Nat) {xs : List α}
    (member : xs ∈ FiniteSeedSyntax.listsUpTo alphabet bound) : xs.length ≤ bound := by
  induction bound generalizing xs with
  | zero =>
    have empty : xs = [] := List.mem_singleton.mp member
    subst xs
    exact Nat.zero_le _
  | succ bound ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact Nat.zero_le _
    · obtain ⟨a,_,tail⟩ := List.mem_flatMap.mp member
      obtain ⟨rest,listed,rfl⟩ := List.mem_map.mp tail
      exact Nat.succ_le_succ (ih listed)

omit [DecidableEq P] [DecidableEq V] in
theorem candidates_past_length_le {E : Type} (participants : List P)
    (alphabet : List (MaybeEvent E)) (listBound cap : Nat) {d : World P E}
    (member : d ∈ FiniteSeedSyntax.candidates participants alphabet listBound cap) :
    d.time.toList.length ≤ listBound := by
  cases cap with
  | zero => cases member
  | succ cap =>
    obtain ⟨p,_,tail⟩ := List.mem_flatMap.mp member
    obtain ⟨event,_,tail⟩ := List.mem_flatMap.mp tail
    obtain ⟨past,listed,rfl⟩ := List.mem_map.mp tail
    exact listsUpTo_length_le _ _ listed

theorem build_length_le (seeds : List (SeedHistoryFinite.W P V)) (bound : Nat)
    (past : ∀ d ∈ seeds, d.time.toList.length ≤ bound) {F : Hist P V}
    (built : SeedHistoryFinite.build seeds = some F) :
    F.val.toList.length ≤ seeds.length * (1 + bound) := by
  induction seeds generalizing F with
  | nil =>
    have empty : emptyHist = F := Option.some.inj built
    subst F
    exact Nat.zero_le _
  | cons d seeds ih =>
    cases first : SeedHistoryFinite.checkedCone d with
    | none => simp only [SeedHistoryFinite.build,first] at built; cases built
    | some C =>
      cases rest : SeedHistoryFinite.build seeds with
      | none => simp only [SeedHistoryFinite.build,first,rest] at built; cases built
      | some G =>
        have same : unionHist C G = F := by
          simpa only [SeedHistoryFinite.build,first,rest,Option.some.injEq] using built
        subst F
        have tail := ih (fun s hs => past s (List.mem_cons_of_mem _ hs)) rest
        have coneProof := (SeedHistoryFinite.checkedCone_spec d C).mp first
        have head := past d (List.mem_cons_self ..)
        have coneLength : (cone d).toList.length = d.time.toList.length + 1 := by
          rcases d with ⟨p,event,time⟩
          cases time
          rfl
        change (C.val.toList ++ G.val.toList).length ≤ _
        rw [List.length_append,coneProof.1,coneLength]
        simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
        omega

theorem assignment_anchors_length_le (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (cap : Nat) {seeds : List (SeedHistoryFinite.W P V)}
    (member : seeds ∈ SeedOptimumSearch.assignments participants values learners bases cap)
    {F : Hist P V} (built : SeedHistoryFinite.build seeds = some F) :
    let targets := (SeedTargetEnumeration.enumerate participants values learners bases).length
    let K := targets * (participants.length * cap)
    (InitialContinuationAnchors.anchors participants values F).val.toList.length ≤
      targets * (1 + 2*K) + participants.length * (1 + values.length) := by
  dsimp only
  obtain ⟨count,bounded⟩ := (SeedHistoryFinite.boundedAssignments_spec participants values
    (SeedTargetEnumeration.enumerate participants values learners bases).length cap seeds).mp member
  rw [anchors_length]
  apply Nat.add_le_add_right
  have bound := build_length_le seeds
    (2 * ((SeedTargetEnumeration.enumerate participants values learners bases).length *
      (participants.length * cap)))
    (fun d hd => candidates_past_length_le _ _ _ _ (bounded d hd)) built
  rwa [count] at bound

/-- info: 'ModalDistribution.LowerBound.ChangingExposureSearchSize.assignment_anchors_length_le'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms assignment_anchors_length_le

end ModalDistribution.LowerBound.ChangingExposureSearchSize
