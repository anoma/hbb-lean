import ModalDistribution.LowerBound.SyntaxTransport.FiniteListFreshening
import ModalDistribution.LowerBound.SyntaxTransport.FiniteSeedDiagram

/-! # Fresh finite copies fixing a literal hereditary core

Shared predecessor lists and core tuples remain literal syntax. Each private
tuple is distinguished from the avoided tuples either by a fresh event label
or by a fresh predecessor-list length. No bound on the original stored list
lengths is assumed, and no tuple is identified with another tuple.
-/

namespace ModalDistribution.LowerBound.FiniteSeedFreshCopy

open HistoryListAutomorphism FiniteSeedSyntax
open scoped PreHistory

variable {P E : Type}

theorem history_toList (f : ListIso (World P E)) (e : MaybeEvent E ≃ MaybeEvent E)
    (h : PreHistory P E) :
    (HistoryRelabel.history e.toFun (forward f h)).toList =
      (f.equiv.toFun h.toList).map (normalize f e) := by
  cases h with
  | mk xs =>
    rw [forward,HistoryRelabel.history]
    simp only [PreHistory.toList,List.map_map,Function.comp_def]
    rfl

theorem normalize_fixed (f : ListIso (World P E)) (e : MaybeEvent E ≃ MaybeEvent E)
    (C : History P E)
    (listsFixed : ∀ w ∈ C.val, f.equiv.toFun w.time.toList = w.time.toList)
    (labelsFixed : ∀ w ∈ C.val, e.toFun w.event = w.event) :
    ∀ w ∈ C.val, normalize f e w = w := by
  have go : ∀ n, ∀ w ∈ C.val, PreHistory.height w.time = n → normalize f e w = w := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hw height
      apply Prod.ext
      · rfl
      apply Prod.ext
      · exact labelsFixed w hw
      apply FiniteSeedDiagram.toList_injective
      change (HistoryRelabel.history e.toFun (forward f w.time)).toList = w.time.toList
      rw [history_toList,listsFixed w hw]
      calc
        _ = w.time.toList.map id := by
          apply List.map_congr_left
          intro t ht
          apply ih (PreHistory.height t.time)
          · rw [← height]
            exact PreHistory.height_lt_of_happensBefore
              (History.happensBefore_of_mem (mem_toList.mp ht))
          · exact C.time_subset hw t (mem_toList.mp ht)
          · rfl
        _ = w.time.toList := List.map_id _
  exact fun w hw => go _ w hw rfl

theorem fresh_copy (nodes avoided : List (World P E))
    (closed : ∀ w ∈ nodes, ∀ t ∈ w.time, t ∈ nodes)
    (C : History P E) (sharedLists : List (List (World P E)))
    (emptyShared : [] ∈ sharedLists)
    (corePasts : ∀ w ∈ C.val, w.time.toList ∈ sharedLists)
    (sharedMembers : ∀ xs ∈ sharedLists, ∀ w ∈ xs, w ∈ C.val)
    (e : MaybeEvent E ≃ MaybeEvent E)
    (coreLabels : ∀ w ∈ C.val, e.toFun w.event = w.event)
    (privateTuple : ∀ w ∈ nodes, w ∉ C.val →
      w.time.toList ∉ sharedLists ∨ ∀ z ∈ avoided, e.toFun w.event ≠ z.event) :
    ∃ f : ListIso (World P E),
      (∀ w ∈ C.val, normalize f e w = w) ∧
      (∀ xs ∈ sharedLists, HistoryRelabel.history e.toFun (forward f (.mk xs)) = .mk xs) ∧
      (∀ w ∈ nodes, w ∉ C.val → normalize f e w ∉ avoided) ∧
      ∀ w ∈ nodes, w.time.toList ∉ sharedLists → ∀ z ∈ avoided,
        z.time.toList.length < (normalize f e w).time.toList.length := by
  let inputs := nodes.map (fun w => w.time.toList)
  let avoidLists := avoided.map (fun w => w.time.toList)
  obtain ⟨f,fixed,fresh⟩ := FiniteListFreshening.freshen nodes inputs sharedLists avoidLists (by
    intro xs member t ht
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp member
    exact closed w hw t (mem_toList.mp ht)) emptyShared
  have coreFixed := normalize_fixed f e C (fun w hw => fixed w.time.toList (corePasts w hw)) coreLabels
  have sharedFixed (xs : List (World P E)) (member : xs ∈ sharedLists) :
      HistoryRelabel.history e.toFun (forward f (.mk xs)) = .mk xs := by
    apply FiniteSeedDiagram.toList_injective
    rw [history_toList]
    change (f.equiv.toFun xs).map (normalize f e) = xs
    rw [fixed xs member]
    calc
      _ = xs.map id := List.map_congr_left (fun w hw => coreFixed w (sharedMembers xs member w hw))
      _ = xs := List.map_id _
  have long (w : World P E) (member : w ∈ nodes) (outside : w.time.toList ∉ sharedLists)
      (z : World P E) (old : z ∈ avoided) :
      z.time.toList.length < (normalize f e w).time.toList.length := by
    have bound := fresh w.time.toList (List.mem_map.mpr ⟨w,member,rfl⟩) outside
      z.time.toList (List.mem_map.mpr ⟨z,old,rfl⟩)
    change z.time.toList.length <
      (HistoryRelabel.history e.toFun (forward f w.time)).toList.length
    rw [history_toList,List.length_map]
    exact bound
  refine ⟨f,coreFixed,sharedFixed,?_,long⟩
  intro w member outside collision
  rcases privateTuple w member outside with freshPast | freshLabel
  · have impossible := long w member freshPast (normalize f e w) collision
    omega
  · exact freshLabel (normalize f e w) collision rfl

/-- info: 'ModalDistribution.LowerBound.FiniteSeedFreshCopy.fresh_copy' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fresh_copy

end ModalDistribution.LowerBound.FiniteSeedFreshCopy
