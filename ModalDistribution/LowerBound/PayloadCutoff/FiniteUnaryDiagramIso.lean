import ModalDistribution.LowerBound.PayloadCutoff.FiniteUnaryDiagram

/-! # Equal finite unary diagrams induce tuple isomorphisms

The correspondence is computed by matching positions in the distinct-node
lists. Equality of the diagram code preserves every item needed by
`FiniteSeedDiagram.realized`, including exact predecessor-list equality.
Label transport is supplied separately, because proper payload labels are
allowed to change while learner identifiers remain fixed.
-/

namespace ModalDistribution.LowerBound.FiniteUnaryDiagramIso

open BudgetDepth.Rounds (signature)
open FiniteUnaryDiagram
open scoped PreHistory

variable {P V : Type} [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (W P V) := ExposureSeedFiniteTest.Executable.worldDecidableEq
local instance : DecidableEq (Label V) := labelDecidableEq
local instance : DecidableEq (PreHistory P (signature V).EventType) := predecessorDecidableEq

def mapWorld (source target : H P V) (w : W P V) : W P V :=
  ((nodes target)[position (nodes source) w]?).getD w

theorem mapWorld_lookup {source target : H P V}
    (count : (nodes source).length = (nodes target).length)
    {w : W P V} (member : w ∈ source.val) :
    (nodes target)[position (nodes source) w]? = some (mapWorld source target w) := by
  have inside := position_lt (nodes source) ((nodes_mem source w).mpr member)
  rw [count] at inside
  cases found : (nodes target)[position (nodes source) w]? with
  | none => exact (Nat.not_le_of_lt inside (List.getElem?_eq_none_iff.mp found)).elim
  | some z => simp only [mapWorld,found,Option.getD_some]

theorem mapWorld_mem {source target : H P V}
    (count : (nodes source).length = (nodes target).length)
    {w : W P V} (member : w ∈ source.val) : mapWorld source target w ∈ target.val :=
  (nodes_mem target _).mp (List.mem_of_getElem? (mapWorld_lookup count member))

theorem mapWorld_position {source target : H P V}
    (count : (nodes source).length = (nodes target).length)
    {w : W P V} (member : w ∈ source.val) :
    position (nodes target) (mapWorld source target w) = position (nodes source) w := by
  have old := position_lt (nodes source) ((nodes_mem source w).mpr member)
  rw [count] at old
  have new := position_get (nodes target) ((nodes_mem target _).mpr (mapWorld_mem count member))
  exact ((List.getElem?_inj old (nodes_nodup target)).mp ((mapWorld_lookup count member).trans new.symm)).symm

theorem mapWorld_injective {source target : H P V}
    (count : (nodes source).length = (nodes target).length)
    {w t : W P V} (hw : w ∈ source.val) (ht : t ∈ source.val)
    (equal : mapWorld source target w = mapWorld source target t) : w = t := by
  apply position_injective (nodes source) ((nodes_mem source w).mpr hw) ((nodes_mem source t).mpr ht)
  rw [← mapWorld_position count hw,← mapWorld_position count ht,equal]

theorem mapWorld_surjective {source target : H P V}
    (count : (nodes source).length = (nodes target).length)
    {z : W P V} (member : z ∈ target.val) :
    ∃ w ∈ source.val, z = mapWorld source target w := by
  let index := position (nodes target) z
  have targetLookup : (nodes target)[index]? = some z :=
    position_get (nodes target) ((nodes_mem target z).mpr member)
  have inside : index < (nodes source).length := by
    rw [count]
    exact position_lt (nodes target) ((nodes_mem target z).mpr member)
  cases sourceLookup : (nodes source)[index]? with
  | none => exact (Nat.not_le_of_lt inside (List.getElem?_eq_none_iff.mp sourceLookup)).elim
  | some w =>
    have sourceMember := List.mem_of_getElem? sourceLookup
    have key : position (nodes source) w = index :=
      ((List.getElem?_inj inside (nodes_nodup source)).mp
        (sourceLookup.trans (position_get (nodes source) sourceMember).symm)).symm
    exact ⟨w,(nodes_mem source w).mp sourceMember,by simp only [mapWorld,key,targetLookup,Option.getD_some]⟩

theorem map_value {A : Type} {source target : H P V} (f g : W P V → A)
    (same : (nodes source).map f = (nodes target).map g)
    {w : W P V} (member : w ∈ source.val) : f w = g (mapWorld source target w) := by
  have count : (nodes source).length = (nodes target).length := by
    simpa only [List.length_map] using congrArg List.length same
  have atIndex := congrArg (fun xs => xs[position (nodes source) w]?) same
  simpa only [List.getElem?_map,position_get (nodes source) ((nodes_mem source w).mpr member),
    mapWorld_lookup count member,Option.map_some,Option.some.injEq] using atIndex

variable {participants : List P} {learners : List V} {source target : H P V}
variable {sourceRoots targetRoots : List (W P V)}

theorem same_count
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots) :
    (nodes source).length = (nodes target).length := by
  simpa only [encode,List.length_map] using congrArg (fun s => s.authors.length) same

theorem authors (allP : ∀ p, p ∈ participants)
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    {w : W P V} (member : w ∈ source.val) : (mapWorld source target w).place = w.place := by
  have index := map_value (fun u => position participants u.place) (fun u => position participants u.place)
    (congrArg Shape.authors same) member
  exact position_injective participants (allP _) (allP _) index.symm

theorem labelCodes
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    {w : W P V} (member : w ∈ source.val) :
    labelCode learners source w.event = labelCode learners target (mapWorld source target w).event :=
  map_value _ _ (congrArg Shape.labels same) member

theorem accessible
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    {w t : W P V} (hw : w ∈ source.val) (ht : t ∈ source.val) :
    t ∈ w.time ↔ mapWorld source target t ∈ (mapWorld source target w).time := by
  have row := map_value
    (fun w => (nodes source).map fun t => decide (t ∈ w.time.toList))
    (fun w => (nodes target).map fun t => decide (t ∈ w.time.toList))
    (congrArg Shape.pasts same) hw
  have bit := map_value _ _ row ht
  simpa only [mem_toList] using decide_eq_decide.mp bit

theorem pasts
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    {w : W P V} (member : w ∈ source.val) (u : W P V) :
    u ∈ (mapWorld source target w).time ↔ ∃ t ∈ w.time, u = mapWorld source target t := by
  constructor
  · intro before
    have inside := target.time_subset (mapWorld_mem (same_count same) member) u before
    obtain ⟨t,ht,rfl⟩ := mapWorld_surjective (same_count same) inside
    exact ⟨t,(accessible same member ht).mpr before,rfl⟩
  · rintro ⟨t,before,rfl⟩
    exact (accessible same member (source.time_subset member t before)).mp before

theorem predecessor_indices
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    {w : W P V} (member : w ∈ source.val) :
    position (predecessorLists source) w.time =
      position (predecessorLists target) (mapWorld source target w).time :=
  map_value _ _ (congrArg Shape.predecessors same) member

theorem predecessor_identity
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    {w t : W P V} (hw : w ∈ source.val) (ht : t ∈ source.val) :
    w.time = t.time ↔ (mapWorld source target w).time = (mapWorld source target t).time := by
  constructor
  · intro equal
    apply position_injective (predecessorLists target)
      (predecessorLists_mem target (mapWorld_mem (same_count same) hw))
      (predecessorLists_mem target (mapWorld_mem (same_count same) ht))
    rw [← predecessor_indices same hw,← predecessor_indices same ht,equal]
  · intro equal
    apply position_injective (predecessorLists source)
      (predecessorLists_mem source hw) (predecessorLists_mem source ht)
    rw [predecessor_indices same hw,predecessor_indices same ht,equal]

private theorem list_eq_of_positions (history : H P V) (xs ys : List (W P V))
    (left : ∀ w ∈ xs, w ∈ history.val) (right : ∀ w ∈ ys, w ∈ history.val)
    (same : xs.map (position (nodes history)) = ys.map (position (nodes history))) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => cases same
  | cons x xs ih =>
    cases ys with
    | nil => cases same
    | cons y ys =>
      have equal := List.cons.inj same
      have head := position_injective (nodes history)
        ((nodes_mem history x).mpr (left x (List.mem_cons_self ..)))
        ((nodes_mem history y).mpr (right y (List.mem_cons_self ..))) equal.1
      have tail := ih ys
        (fun w hw => left w (List.mem_cons_of_mem _ hw))
        (fun w hw => right w (List.mem_cons_of_mem _ hw)) equal.2
      rw [head,tail]

theorem roots
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    (sourceMembers : ∀ w ∈ sourceRoots, w ∈ source.val)
    (targetMembers : ∀ w ∈ targetRoots, w ∈ target.val) :
    sourceRoots.map (mapWorld source target) = targetRoots := by
  apply list_eq_of_positions target
  · intro z member
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp member
    exact mapWorld_mem (same_count same) (sourceMembers w hw)
  · exact targetMembers
  · rw [List.map_map]
    calc
      _ = sourceRoots.map (position (nodes source)) := by
        apply List.map_congr_left
        intro w member
        exact mapWorld_position (same_count same) (sourceMembers w member)
      _ = _ := congrArg Shape.roots same

/-- Equal coded diagrams, together with a label permutation realizing the
payload/auxiliary-label correspondence, are realized by one global raw-list
automorphism. No list lengths or multiplicities are discarded. -/
theorem realized (allP : ∀ p, p ∈ participants)
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    (e : Label V ≃ Label V)
    (labels : ∀ w ∈ source.val, (mapWorld source target w).event = e.toFun w.event) :
    ∃ f : HistoryListAutomorphism.ListIso (W P V),
      ∀ w ∈ source.val, FiniteSeedSyntax.normalize f e w = mapWorld source target w := by
  obtain ⟨f,agrees⟩ := FiniteSeedDiagram.realized (nodes source)
    (fun w hw t before => (nodes_mem source t).mpr
      (source.time_subset ((nodes_mem source w).mp hw) t before))
    (mapWorld source target)
    (fun w hw t ht => mapWorld_injective (same_count same)
      ((nodes_mem source w).mp hw) ((nodes_mem source t).mp ht))
    (fun w hw => authors allP same ((nodes_mem source w).mp hw))
    (fun w hw => pasts same ((nodes_mem source w).mp hw))
    (fun w hw t ht => predecessor_identity same ((nodes_mem source w).mp hw) ((nodes_mem source t).mp ht))
    e (fun w hw => labels w ((nodes_mem source w).mp hw))
  exact ⟨f,fun w hw => agrees w ((nodes_mem source w).mpr hw)⟩

/-- info: 'ModalDistribution.LowerBound.FiniteUnaryDiagramIso.realized' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realized

end ModalDistribution.LowerBound.FiniteUnaryDiagramIso
