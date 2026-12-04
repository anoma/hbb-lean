import ModalDistribution.LowerBound.PayloadCutoff.FiniteSlotCloning
import ModalDistribution.LowerBound.SeedSearch.SeedHistoryFinite
import ModalDistribution.LowerBound.SyntaxTransport.FiniteSeedDiagram

/-! # Finite diagrams of one-payload witness families

The code records authors, proper-label kinds, auxiliary-label indices,
predecessor membership, equality of stored predecessor lists, and ordered
target-root indices. It does not bound the literal lengths of those lists.
Actual auxiliary labels and predecessor lists are retained separately as
injectively indexed tokens for pair-color extraction.
-/

namespace ModalDistribution.LowerBound.FiniteUnaryDiagram

open BudgetDepth.Rounds (signature)
open scoped PreHistory

variable {A P V : Type}

def distinct [DecidableEq A] : List A → List A
  | [] => []
  | a :: rest => if a ∈ distinct rest then distinct rest else a :: distinct rest

theorem mem_distinct [DecidableEq A] (a : A) (xs : List A) : a ∈ distinct xs ↔ a ∈ xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b rest ih =>
    rw [distinct]
    split
    · rename_i old
      have before : b ∈ rest := (ih b).mp old
      rw [ih a,List.mem_cons]
      exact ⟨Or.inr,fun member => member.elim (fun equal => equal ▸ before) id⟩
    · simp only [List.mem_cons,ih]

theorem distinct_nodup [DecidableEq A] (xs : List A) : (distinct xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [distinct]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

theorem distinct_length [DecidableEq A] (xs : List A) : (distinct xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a rest ih =>
    rw [distinct]
    split <;> simp only [List.length_cons] <;> omega

def position [DecidableEq A] : List A → A → Nat
  | [], _ => 0
  | a :: rest, x => if x = a then 0 else position rest x + 1

theorem position_lt [DecidableEq A] (xs : List A) {x : A} (member : x ∈ xs) :
    position xs x < xs.length := by
  induction xs with
  | nil => cases member
  | cons a rest ih =>
    by_cases equal : x = a
    · subst x
      simp [position]
    · have tail := ih ((List.mem_cons.mp member).resolve_left equal)
      simp only [position,if_neg equal,List.length_cons]
      omega

theorem position_get [DecidableEq A] (xs : List A) {x : A} (member : x ∈ xs) :
    xs[position xs x]? = some x := by
  induction xs with
  | nil => cases member
  | cons a rest ih =>
    by_cases equal : x = a
    · subst x
      simp [position]
    · simp only [position,if_neg equal,List.getElem?_cons_succ]
      exact ih ((List.mem_cons.mp member).resolve_left equal)

theorem position_injective [DecidableEq A] (xs : List A) {x y : A}
    (hx : x ∈ xs) (hy : y ∈ xs) (equal : position xs x = position xs y) : x = y := by
  have left := position_get xs hx
  have right := position_get xs hy
  rw [equal,right] at left
  exact Option.some.inj left.symm

def padded (xs : List A) (index : Nat) : Sum A Nat :=
  match xs[index]? with
  | some value => .inl value
  | none => .inr index

theorem padded_injective (xs : List A) (nodup : xs.Nodup) : Function.Injective (padded xs) := by
  intro i j equal
  cases left : xs[i]? with
  | none =>
    cases right : xs[j]? with
    | none => exact Sum.inr.inj (by simpa only [padded,left,right] using equal)
    | some y => simp [padded,left,right] at equal
  | some x =>
    cases right : xs[j]? with
    | none => simp [padded,left,right] at equal
    | some y =>
      have same : x = y := Sum.inl.inj (by simpa only [padded,left,right] using equal)
      exact (List.getElem?_inj (List.getElem?_eq_some_iff.mp left).1 nodup).mp (by rw [left,right,same])

abbrev W (P V : Type) := World P (signature V).EventType
abbrev H (P V : Type) := History P (signature V).EventType
abbrev Label (V : Type) := MaybeEvent (signature V).EventType

variable [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (W P V) := ExposureSeedFiniteTest.Executable.worldDecidableEq
local instance : DecidableEq (signature V).EventSymb :=
  inferInstanceAs (DecidableEq BudgetDepth.Rounds.EventSymbol)
local instance : DecidableEq (signature V).Value := inferInstanceAs (DecidableEq V)
local instance : DecidableEq (signature V).EventType := fun a b => by
  cases a with
  | mk sa xa =>
    cases b with
    | mk sb xb =>
      by_cases hs : sa = sb
      · subst sb
        by_cases hx : xa = xb
        · subst xb; exact isTrue rfl
        · exact isFalse (fun h => hx (congrArg Signature.Event.args h))
      · exact isFalse (fun h => hs (congrArg Signature.Event.sym h))
local instance : DecidableEq (Label V) := HubFast.Executable.instDecidableEqMaybeEvent
local instance : DecidableEq (PreHistory P (signature V).EventType) := fun h k => by
  cases h with
  | mk xs =>
    cases k with
    | mk ys =>
      by_cases equal : xs = ys
      · exact isTrue (congrArg PreHistory.mk equal)
      · exact isFalse (fun same => equal (congrArg PreHistory.toList same))

def labelDecidableEq : DecidableEq (Label V) := inferInstance
def predecessorDecidableEq : DecidableEq (PreHistory P (signature V).EventType) := inferInstance

def nodes (history : H P V) : List (W P V) := distinct history.val.toList

theorem nodes_mem (history : H P V) (w : W P V) : w ∈ nodes history ↔ w ∈ history.val := by
  rw [nodes,mem_distinct,mem_toList]

theorem nodes_nodup (history : H P V) : (nodes history).Nodup := distinct_nodup _

def isAuxiliary : Label V → Bool
  | .none => false
  | .some ⟨.propose,[_]⟩ => false
  | .some ⟨.deliverSlow,[_,_]⟩ => false
  | _ => true

def auxiliary (history : H P V) : List (Label V) :=
  distinct (((nodes history).map World.event).filter isAuxiliary)

def predecessorLists (history : H P V) : List (PreHistory P (signature V).EventType) :=
  distinct ((nodes history).map World.time)

theorem auxiliary_length (history : H P V) : (auxiliary history).length ≤ (nodes history).length := by
  exact Nat.le_trans (distinct_length _)
    (by simpa only [List.length_map] using
      (List.length_filter_le isAuxiliary ((nodes history).map World.event)))

theorem predecessorLists_length (history : H P V) :
    (predecessorLists history).length ≤ (nodes history).length := by
  have hs := distinct_length ((nodes history).map World.time)
  simp only [List.length_map] at hs
  exact hs

theorem auxiliary_mem (history : H P V) {w : W P V} (member : w ∈ history.val)
    (aux : isAuxiliary w.event = true) : w.event ∈ auxiliary history := by
  apply (mem_distinct _ _).mpr
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨w,(nodes_mem history w).mpr member,rfl⟩,aux⟩

theorem predecessorLists_mem (history : H P V) {w : W P V} (member : w ∈ history.val) :
    w.time ∈ predecessorLists history :=
  (mem_distinct _ _).mpr (List.mem_map.mpr ⟨w,(nodes_mem history w).mpr member,rfl⟩)

inductive LabelCode where
  | null
  | proposal
  | slow : Nat → LabelCode
  | auxiliary : Nat → LabelCode
  deriving DecidableEq

def labelCode (learners : List V) (history : H P V) : Label V → LabelCode
  | .none => .null
  | .some ⟨.propose,[_]⟩ => .proposal
  | .some ⟨.deliverSlow,[a,_]⟩ => .slow (position learners a)
  | label => .auxiliary (position (auxiliary history) label)

def labelCodes (learnerCount nodeBound : Nat) : List LabelCode :=
  [.null,.proposal] ++ (List.range learnerCount).map LabelCode.slow ++
    (List.range nodeBound).map LabelCode.auxiliary

def OnlyProtectedSlow (history : H P V) (learners : List V) : Prop :=
  ∀ w ∈ history.val, ∀ a v, w.event = .some ⟨.deliverSlow,[a,v]⟩ → a ∈ learners

def Unary (history : H P V) (own : V) : Prop :=
  (∀ w ∈ history.val, ∀ v, w.event = .some ⟨.propose,[v]⟩ → v = own) ∧
  (∀ w ∈ history.val, ∀ a v, w.event = .some ⟨.deliverSlow,[a,v]⟩ → v = own)

theorem labelCode_mem (learners : List V) (history : H P V) (nodeBound : Nat)
    (bounded : (nodes history).length ≤ nodeBound) (slow : OnlyProtectedSlow history learners)
    {w : W P V} (member : w ∈ history.val) :
    labelCode learners history w.event ∈ labelCodes learners.length nodeBound := by
  have proposalMember : LabelCode.proposal ∈ labelCodes learners.length nodeBound := by
    simp [labelCodes]
  have auxCase {label : Label V} (equal : w.event = label) (aux : isAuxiliary label = true) :
      LabelCode.auxiliary (position (auxiliary history) label) ∈ labelCodes learners.length nodeBound := by
    have listed : label ∈ auxiliary history := by
      have own : isAuxiliary w.event = true := by rw [equal]; exact aux
      simpa only [equal] using auxiliary_mem history member own
    have bound := Nat.lt_of_lt_of_le (position_lt (auxiliary history) listed)
      (Nat.le_trans (auxiliary_length history) bounded)
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_,List.mem_range.mpr bound,rfl⟩))
  cases label : w.event with
  | none => simp [labelCode,labelCodes]
  | some event =>
    rcases event with ⟨symbol,args⟩
    cases symbol <;> cases args with
    | nil => simpa only [labelCode] using auxCase label rfl
    | cons a rest =>
      cases rest with
      | nil =>
        first
        | exact proposalMember
        | simpa only [labelCode] using auxCase label rfl
      | cons b tail =>
        cases tail with
        | nil =>
          first
          | have present := slow w member a b label
            have bound := position_lt learners present
            exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
              (Or.inr (List.mem_map.mpr ⟨_,List.mem_range.mpr bound,rfl⟩))))
          | simpa only [labelCode] using auxCase label rfl
        | cons c tail => simpa only [labelCode] using auxCase label rfl

structure Shape where
  auxiliaryCount : Nat
  predecessorCount : Nat
  authors : List Nat
  labels : List LabelCode
  pasts : List (List Bool)
  predecessors : List Nat
  roots : List Nat
  deriving DecidableEq

def encode (participants : List P) (learners : List V) (history : H P V) (roots : List (W P V)) : Shape := {
  auxiliaryCount := (auxiliary history).length
  predecessorCount := (predecessorLists history).length
  authors := (nodes history).map fun w => position participants w.place
  labels := (nodes history).map fun w => labelCode learners history w.event
  pasts := (nodes history).map fun w => (nodes history).map fun u => decide (u ∈ w.time.toList)
  predecessors := (nodes history).map fun w => position (predecessorLists history) w.time
  roots := roots.map fun w => position (nodes history) w }

def shapes (participantCount learnerCount nodeBound rootBound : Nat) : List Shape :=
  (List.range (nodeBound+1)).flatMap fun auxiliaryCount =>
  (List.range (nodeBound+1)).flatMap fun predecessorCount =>
  (FiniteSeedSyntax.listsUpTo (List.range participantCount) nodeBound).flatMap fun authors =>
  (FiniteSeedSyntax.listsUpTo (labelCodes learnerCount nodeBound) nodeBound).flatMap fun labels =>
  (FiniteSeedSyntax.listsUpTo (FiniteSeedSyntax.listsUpTo [false,true] nodeBound) nodeBound).flatMap fun pasts =>
  (FiniteSeedSyntax.listsUpTo (List.range nodeBound) nodeBound).flatMap fun predecessors =>
  (FiniteSeedSyntax.listsUpTo (List.range nodeBound) rootBound).map fun roots =>
    ⟨auxiliaryCount,predecessorCount,authors,labels,pasts,predecessors,roots⟩

theorem encode_mem (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (history : H P V) (roots : List (W P V)) (nodeBound rootBound : Nat)
    (bounded : (nodes history).length ≤ nodeBound) (rootCount : roots.length ≤ rootBound)
    (rootMembers : ∀ w ∈ roots, w ∈ history.val) (slow : OnlyProtectedSlow history learners) :
    encode participants learners history roots ∈ shapes participants.length learners.length nodeBound rootBound := by
  have indices (xs : List (W P V)) (within : ∀ w ∈ xs, w ∈ history.val) :
      ∀ k ∈ xs.map (fun w => position (nodes history) w), k ∈ List.range nodeBound := by
    intro k member
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp member
    exact List.mem_range.mpr (Nat.lt_of_lt_of_le
      (position_lt (nodes history) ((nodes_mem history w).mpr (within w hw))) bounded)
  simp only [shapes,List.mem_flatMap,List.mem_map]
  refine ⟨(auxiliary history).length,List.mem_range.mpr (by
      have := auxiliary_length history; omega),
    (predecessorLists history).length,List.mem_range.mpr (by
      have := predecessorLists_length history; omega),
    (encode participants learners history roots).authors,?_,
    (encode participants learners history roots).labels,?_,
    (encode participants learners history roots).pasts,?_,
    (encode participants learners history roots).predecessors,?_,
    (encode participants learners history roots).roots,?_,rfl⟩
  · apply FiniteSeedSyntax.listsUpTo_complete
    · simpa only [encode,List.length_map] using bounded
    · intro k member
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp member
      exact List.mem_range.mpr (position_lt participants (allP w.place))
  · apply FiniteSeedSyntax.listsUpTo_complete
    · simpa only [encode,List.length_map] using bounded
    · intro code member
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp member
      exact labelCode_mem learners history nodeBound bounded slow ((nodes_mem history w).mp hw)
  · apply FiniteSeedSyntax.listsUpTo_complete
    · simpa only [encode,List.length_map] using bounded
    · intro row member
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp member
      apply FiniteSeedSyntax.listsUpTo_complete
      · simpa only [List.length_map] using bounded
      · intro bit _
        cases bit <;> simp
  · apply FiniteSeedSyntax.listsUpTo_complete
    · simpa only [encode,List.length_map] using bounded
    · intro k member
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp member
      exact List.mem_range.mpr (Nat.lt_of_lt_of_le
        (position_lt (predecessorLists history) (predecessorLists_mem history ((nodes_mem history w).mp hw)))
        (Nat.le_trans (predecessorLists_length history) bounded))
  · apply FiniteSeedSyntax.listsUpTo_complete
    · simpa only [encode,List.length_map] using rootCount
    · exact indices roots rootMembers

abbrev Token (P V : Type) := Sum (Sum (Label V) Nat) (Sum (PreHistory P (signature V).EventType) Nat)
abbrev Slot (nodeBound : Nat) := Sum (Fin nodeBound) (Fin nodeBound)

def slots (nodeBound : Nat) : List (Slot nodeBound) :=
  (List.finRange nodeBound).map Sum.inl ++ (List.finRange nodeBound).map Sum.inr

def token (nodeBound : Nat) (history : H P V) : Slot nodeBound → Token P V
  | .inl index => .inl (padded (auxiliary history) index.val)
  | .inr index => .inr (padded (predecessorLists history) index.val)

theorem token_injective (nodeBound : Nat) (history : H P V) : Function.Injective (token nodeBound history) := by
  intro x y equal
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      exact congrArg Sum.inl (Fin.ext (padded_injective (auxiliary history) (distinct_nodup _)
        (Sum.inl.inj equal)))
    | inr j => cases equal
  | inr i =>
    cases y with
    | inl j => cases equal
    | inr j =>
      exact congrArg Sum.inr (Fin.ext (padded_injective (predecessorLists history) (distinct_nodup _)
        (Sum.inr.inj equal)))

theorem slots_length (nodeBound : Nat) : (slots nodeBound).length = 2*nodeBound := by
  simp only [slots,List.length_append,List.length_map,List.length_finRange]
  omega

theorem length_le_cover [DecidableEq A] (xs ys : List A) (nodup : xs.Nodup)
    (covered : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have nd := List.nodup_cons.mp nodup
    have member := covered x (List.mem_cons_self ..)
    have remaining := ih (ys.erase x) nd.2 (fun y hy =>
      (List.mem_erase_of_ne (show y ≠ x from fun equal => nd.1 (equal ▸ hy))).mpr
        (covered y (List.mem_cons_of_mem _ hy)))
    have length := List.length_erase_of_mem member
    have positive := List.length_pos_of_mem member
    simp only [List.length_cons]
    omega

theorem nodes_bound_of_roots (participants : List P) (allP : ∀ p, p ∈ participants)
    (history : H P V) (roots : List (W P V)) (cap : Nat)
    (covered : SeedHistoryFinite.Covers roots history)
    (honest : ∀ d ∈ roots, HonestCone d) (depth : ∀ d ∈ roots, worldDepth d ≤ cap) :
    (nodes history).length ≤ roots.length * (participants.length * cap) := by
  have count := length_le_cover (nodes history) (FiniteSeedSyntax.nodes roots) (nodes_nodup history)
    (fun w hw => FiniteSeedSyntax.mem_nodes.mpr ((covered w).mp ((nodes_mem history w).mp hw)))
  exact Nat.le_trans count (FiniteSeedSyntax.nodes_length participants allP roots cap honest depth)

theorem shapes_positive (participantCount learnerCount nodeBound rootBound : Nat) :
    0 < (shapes participantCount learnerCount nodeBound rootBound).length := by
  have empty {X : Type} (alphabet : List X) (n : Nat) : [] ∈ FiniteSeedSyntax.listsUpTo alphabet n :=
    FiniteSeedSyntax.listsUpTo_complete alphabet n [] (Nat.zero_le _) (by simp)
  apply List.length_pos_of_mem (a := Shape.mk 0 0 [] [] [] [] [])
  simp only [shapes,List.mem_flatMap,List.mem_map]
  exact ⟨0,List.mem_range.mpr (by omega),0,List.mem_range.mpr (by omega),
    [],empty _ _,[],empty _ _,[],empty _ _,[],empty _ _,[],empty _ _,rfl⟩

/-- info: 'ModalDistribution.LowerBound.FiniteUnaryDiagram.encode_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms encode_mem

end ModalDistribution.LowerBound.FiniteUnaryDiagram
