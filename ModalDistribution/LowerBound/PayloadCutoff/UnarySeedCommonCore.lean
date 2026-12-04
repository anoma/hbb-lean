import ModalDistribution.LowerBound.PayloadCutoff.UnarySeedFamilies
import ModalDistribution.LowerBound.PayloadCutoff.FiniteUnaryDiagram
import ModalDistribution.LowerBound.SyntaxTransport.PayloadEventAutomorphism

/-! # The literal common history of distinct unary payload families

The intersection of two hereditary histories is hereditary. A predecessor
list occurring in both histories has every member in this intersection.
Distinct unary payloads exclude every proper proposal and slow delivery from
the intersection. Under the checked auxiliary-label normalization, its
remaining labels are null or reserved empty-argument votes, so every payload
permutation fixes its worlds and its literal predecessor lists.
-/

namespace ModalDistribution.LowerBound.UnarySeedCommonCore

open BudgetDepth.Rounds (signature)
open scoped PreHistory

variable {P V : Type}

abbrev Hist (P V : Type) := History P (signature V).EventType
abbrev W (P V : Type) := World P (signature V).EventType

noncomputable def intersection (H K : Hist P V) : Hist P V :=
  filterHist H (fun w => w ∈ K.val) (fun _ _ member _ before => K.time_subset member _ before)

theorem mem_intersection (H K : Hist P V) (w : W P V) :
    w ∈ (intersection H K).val ↔ w ∈ H.val ∧ w ∈ K.val := mem_filterHist

theorem no_proposal {H K : Hist P V} {v u : V}
    (left : FiniteUnaryDiagram.Unary H v) (right : FiniteUnaryDiagram.Unary K u)
    (different : v ≠ u) {w : W P V} (member : w ∈ (intersection H K).val) (z : V) :
    w.event ≠ .some ⟨.propose,[z]⟩ := by
  intro label
  have both := (mem_intersection H K w).mp member
  exact different ((left.1 w both.1 z label).symm.trans (right.1 w both.2 z label))

theorem no_slow {H K : Hist P V} {v u : V}
    (left : FiniteUnaryDiagram.Unary H v) (right : FiniteUnaryDiagram.Unary K u)
    (different : v ≠ u) {w : W P V} (member : w ∈ (intersection H K).val) (a z : V) :
    w.event ≠ .some ⟨.deliverSlow,[a,z]⟩ := by
  intro label
  have both := (mem_intersection H K w).mp member
  exact different ((left.2 w both.1 a z label).symm.trans (right.2 w both.2 a z label))

theorem normalized_label {H K : Hist P V} {v u : V}
    (normal : GuardedLearnerFast.Compiler.NormalizedSeed H)
    (left : FiniteUnaryDiagram.Unary H v) (right : FiniteUnaryDiagram.Unary K u)
    (different : v ≠ u) {w : W P V} (member : w ∈ (intersection H K).val) :
    w.event = † ∨ ∃ n, w.event = FiniteSeedLabels.reserved n := by
  rcases normal w ((mem_intersection H K w).mp member).1 with critical | reserved
  · cases label : w.event with
    | none => exact Or.inl rfl
    | some event =>
      rcases event with ⟨symbol,args⟩
      rw [label] at critical
      cases symbol <;> cases args with
      | nil => cases critical
      | cons a rest =>
        cases rest with
        | nil =>
          first
          | exact (no_proposal left right different member a label).elim
          | cases critical
        | cons z tail =>
          cases tail with
          | nil =>
            first
            | exact (no_slow left right different member a z label).elim
            | cases critical
          | cons b tail => cases critical
  · exact Or.inr reserved

theorem payload_label_fixed (payload : V ≃ V) {H K : Hist P V} {v u : V}
    (normal : GuardedLearnerFast.Compiler.NormalizedSeed H)
    (left : FiniteUnaryDiagram.Unary H v) (right : FiniteUnaryDiagram.Unary K u)
    (different : v ≠ u) {w : W P V} (member : w ∈ (intersection H K).val) :
    (PayloadEventAutomorphism.iso payload).equiv.toFun w.event = w.event := by
  rcases normalized_label normal left right different member with label | ⟨n,label⟩
  · rw [label]
    rfl
  · rw [label]
    rfl

theorem payload_world_fixed (payload : V ≃ V) {H K : Hist P V} {v u : V}
    (normal : GuardedLearnerFast.Compiler.NormalizedSeed H)
    (left : FiniteUnaryDiagram.Unary H v) (right : FiniteUnaryDiagram.Unary K u)
    (different : v ≠ u) :
    ∀ w ∈ (intersection H K).val,
      SelectiveEventAutomorphism.world (PayloadEventAutomorphism.iso payload) w = w := by
  let C := intersection H K
  have go : ∀ n, ∀ w ∈ C.val, PreHistory.height w.time = n →
      SelectiveEventAutomorphism.world (PayloadEventAutomorphism.iso payload) w = w := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w member height
      apply Prod.ext
      · rfl
      apply Prod.ext
      · exact payload_label_fixed payload normal left right different member
      · change HistoryRelabel.history (PayloadEventAutomorphism.iso payload).equiv.toFun w.time = w.time
        cases time : w.time with
        | mk xs =>
          rw [HistoryRelabel.history]
          apply congrArg PreHistory.mk
          calc
            _ = xs.map id := by
              apply List.map_congr_left
              intro t listed
              apply ih (PreHistory.height (World.time t))
              · rw [← height]
                apply PreHistory.height_lt_of_happensBefore
                apply History.happensBefore_of_mem
                simp only [time] at listed ⊢; exact listed
              · exact C.time_subset member t (by simp only [time] at listed ⊢; exact listed)
              · rfl
            _ = xs := List.map_id _
  exact fun w member => go _ w member rfl

variable [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (W P V) := ExposureSeedFiniteTest.Executable.worldDecidableEq
local instance : DecidableEq (PreHistory P (signature V).EventType) :=
  FiniteUnaryDiagram.predecessorDecidableEq

def sharedLists (H K : Hist P V) : List (List (W P V)) :=
  [] :: ((FiniteUnaryDiagram.predecessorLists H).filter
    (fun h => decide (h ∈ FiniteUnaryDiagram.predecessorLists K))).map PreHistory.toList

theorem empty_shared (H K : Hist P V) : [] ∈ sharedLists H K := List.mem_cons_self ..

theorem core_pasts (H K : Hist P V) {w : W P V} (member : w ∈ (intersection H K).val) :
    w.time.toList ∈ sharedLists H K := by
  have both := (mem_intersection H K w).mp member
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w.time,List.mem_filter.mpr
    ⟨FiniteUnaryDiagram.predecessorLists_mem H both.1,
      decide_eq_true (FiniteUnaryDiagram.predecessorLists_mem K both.2)⟩,rfl⟩)

theorem predecessor_members {H : Hist P V} {h : PreHistory P (signature V).EventType}
    (member : h ∈ FiniteUnaryDiagram.predecessorLists H) : h ⊆ H.val := by
  obtain ⟨w,listed,equal⟩ := List.mem_map.mp ((FiniteUnaryDiagram.mem_distinct _ _).mp member)
  rw [← equal]
  exact H.time_subset ((FiniteUnaryDiagram.nodes_mem H w).mp listed)

theorem shared_members (H K : Hist P V) {xs : List (W P V)} (member : xs ∈ sharedLists H K)
    {w : W P V} (listed : w ∈ xs) : w ∈ (intersection H K).val := by
  rcases List.mem_cons.mp member with rfl | member
  · cases listed
  · obtain ⟨h,present,rfl⟩ := List.mem_map.mp member
    obtain ⟨left,right⟩ := List.mem_filter.mp present
    exact (mem_intersection H K w).mpr
      ⟨predecessor_members left w (mem_toList.mp listed),
        predecessor_members (of_decide_eq_true right) w (mem_toList.mp listed)⟩

theorem shared_payload_fixed (payload : V ≃ V) {H K : Hist P V} {v u : V}
    (normal : GuardedLearnerFast.Compiler.NormalizedSeed H)
    (left : FiniteUnaryDiagram.Unary H v) (right : FiniteUnaryDiagram.Unary K u)
    (different : v ≠ u) {xs : List (W P V)} (member : xs ∈ sharedLists H K) :
    SelectiveEventAutomorphism.forward (PayloadEventAutomorphism.iso payload) (PreHistory.mk xs) =
      PreHistory.mk xs := by
  change HistoryRelabel.history (PayloadEventAutomorphism.iso payload).equiv.toFun (.mk xs) = .mk xs
  rw [HistoryRelabel.history]
  apply congrArg PreHistory.mk
  calc
    _ = xs.map id := List.map_congr_left fun w listed =>
      payload_world_fixed payload normal left right different w (shared_members H K member listed)
    _ = xs := List.map_id _

/-- info: 'ModalDistribution.LowerBound.UnarySeedCommonCore.payload_world_fixed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms payload_world_fixed

end ModalDistribution.LowerBound.UnarySeedCommonCore
