import ModalDistribution.LowerBound.PayloadCutoff.FiniteUnaryDiagramIso
import ModalDistribution.LowerBound.PayloadCutoff.UnarySeedCommonCore

/-! # Literal common tuples in coherent unary diagrams

The equality matrix of the auxiliary-label and predecessor-list slots forces
every cross-history equality to use the same slot. Equal unary diagrams then
map every tuple belonging to both histories to itself. A tuple absent from
the other history, but with a predecessor list used there, must distinguish
itself by its proper payload label or by an auxiliary label absent there.
-/

namespace ModalDistribution.LowerBound.FiniteUnarySharedCore

open BudgetDepth.Rounds (signature)
open FiniteUnaryDiagram FiniteUnaryDiagramIso
open scoped PreHistory

variable {P V : Type} [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (W P V) := ExposureSeedFiniteTest.Executable.worldDecidableEq
local instance : DecidableEq (Label V) := labelDecidableEq
local instance : DecidableEq (PreHistory P (signature V).EventType) := predecessorDecidableEq

def AlignedSlots (bound : Nat) (source target : H P V) : Prop :=
  ∀ i ∈ slots bound, ∀ j ∈ slots bound,
    token bound source i = token bound target j → i = j

theorem aligned_of_coherent {bound : Nat} {source target third : H P V}
    (coherent : FiniteSlotCloning.Coherent (slots bound)
      (token bound source) (token bound target) (token bound third)) :
    AlignedSlots bound source target :=
  fun i hi j hj equal => ((coherent.first_middle i hi j hj).mp equal).1

theorem slot_mem {bound : Nat} (i : Slot bound) : i ∈ slots bound := by
  cases i with
  | inl i => exact List.mem_append.mpr (Or.inl
      (List.mem_map.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩))
  | inr i => exact List.mem_append.mpr (Or.inr
      (List.mem_map.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩))

theorem predecessor_position_eq {bound : Nat} {source target : H P V}
    (aligned : AlignedSlots bound source target)
    (sourceBound : (nodes source).length ≤ bound)
    (targetBound : (nodes target).length ≤ bound)
    {past : PreHistory P (signature V).EventType}
    (left : past ∈ predecessorLists source) (right : past ∈ predecessorLists target) :
    position (predecessorLists source) past = position (predecessorLists target) past := by
  let i : Fin bound := ⟨position (predecessorLists source) past,
    Nat.lt_of_lt_of_le (position_lt _ left)
      (Nat.le_trans (predecessorLists_length source) sourceBound)⟩
  let j : Fin bound := ⟨position (predecessorLists target) past,
    Nat.lt_of_lt_of_le (position_lt _ right)
      (Nat.le_trans (predecessorLists_length target) targetBound)⟩
  have equal : token bound source (.inr i) = token bound target (.inr j) := by
    simp only [token,padded,i,j,position_get _ left,position_get _ right]
  exact congrArg Fin.val (Sum.inr.inj
    (aligned (.inr i) (slot_mem _) (.inr j) (slot_mem _) equal))

theorem auxiliary_position_eq {bound : Nat} {source target : H P V}
    (aligned : AlignedSlots bound source target)
    (sourceBound : (nodes source).length ≤ bound)
    (targetBound : (nodes target).length ≤ bound)
    {label : Label V} (left : label ∈ auxiliary source) (right : label ∈ auxiliary target) :
    position (auxiliary source) label = position (auxiliary target) label := by
  let i : Fin bound := ⟨position (auxiliary source) label,
    Nat.lt_of_lt_of_le (position_lt _ left)
      (Nat.le_trans (auxiliary_length source) sourceBound)⟩
  let j : Fin bound := ⟨position (auxiliary target) label,
    Nat.lt_of_lt_of_le (position_lt _ right)
      (Nat.le_trans (auxiliary_length target) targetBound)⟩
  have equal : token bound source (.inl i) = token bound target (.inl j) := by
    simp only [token,padded,i,j,position_get _ left,position_get _ right]
  exact congrArg Fin.val (Sum.inl.inj
    (aligned (.inl i) (slot_mem _) (.inl j) (slot_mem _) equal))

theorem labelCode_null_iff (learners : List V) (history : H P V) (label : Label V) :
    labelCode learners history label = .null ↔ label = .none := by
  cases label with
  | none => simp [labelCode]
  | some event =>
    rcases event with ⟨symbol,args⟩
    cases symbol <;> cases args with
    | nil => simp [labelCode]
    | cons a rest =>
      cases rest with
      | nil => simp [labelCode]
      | cons b tail =>
        cases tail <;> simp [labelCode]

theorem labelCode_auxiliary_iff (learners : List V) (history : H P V) (label : Label V)
    (index : Nat) :
    labelCode learners history label = .auxiliary index ↔
      isAuxiliary label = true ∧ position (auxiliary history) label = index := by
  cases label with
  | none => simp [labelCode,isAuxiliary]
  | some event =>
    rcases event with ⟨symbol,args⟩
    cases symbol <;> cases args with
    | nil => simp [labelCode,isAuxiliary] <;> exact Iff.rfl
    | cons a rest =>
      cases rest with
      | nil => simp [labelCode,isAuxiliary] <;> exact Iff.rfl
      | cons b tail =>
        cases tail <;> simp [labelCode,isAuxiliary] <;> exact Iff.rfl

omit [DecidableEq V] in
theorem label_cases (label : Label V) :
    label = .none ∨ (∃ v, label = .some ⟨.propose,[v]⟩) ∨
      (∃ a v, label = .some ⟨.deliverSlow,[a,v]⟩) ∨ isAuxiliary label = true := by
  cases label with
  | none => exact Or.inl rfl
  | some event =>
    rcases event with ⟨symbol,args⟩
    cases symbol <;> cases args with
    | nil => exact Or.inr (Or.inr (Or.inr rfl))
    | cons a rest =>
      cases rest with
      | nil =>
        first
        | exact Or.inr (Or.inl ⟨a,rfl⟩)
        | exact Or.inr (Or.inr (Or.inr rfl))
      | cons b tail =>
        cases tail with
        | nil =>
          first
          | exact Or.inr (Or.inr (Or.inl ⟨a,b,rfl⟩))
          | exact Or.inr (Or.inr (Or.inr rfl))
        | cons c tail => exact Or.inr (Or.inr (Or.inr rfl))

variable {participants : List P} {learners : List V} {bound : Nat}
variable {source target : H P V} {sourceRoots targetRoots : List (W P V)}

theorem shared_time_fixed
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    (aligned : AlignedSlots bound source target) (sourceBound : (nodes source).length ≤ bound)
    {w : W P V} (member : w ∈ source.val) (shared : w.time ∈ predecessorLists target) :
    (mapWorld source target w).time = w.time := by
  have targetBound : (nodes target).length ≤ bound := by rw [← same_count same]; exact sourceBound
  apply position_injective (predecessorLists target)
    (predecessorLists_mem target (mapWorld_mem (same_count same) member)) shared
  exact (predecessor_indices same member).symm.trans
    (predecessor_position_eq aligned sourceBound targetBound (predecessorLists_mem source member) shared)

theorem null_label_fixed
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    {w : W P V} (member : w ∈ source.val) (null : w.event = .none) :
    (mapWorld source target w).event = w.event := by
  rw [null]
  apply (labelCode_null_iff learners target _).mp
  rw [← labelCodes same member,null]
  rfl

theorem shared_auxiliary_fixed
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    (aligned : AlignedSlots bound source target) (sourceBound : (nodes source).length ≤ bound)
    {w : W P V} (member : w ∈ source.val) (aux : isAuxiliary w.event = true)
    (shared : w.event ∈ auxiliary target) : (mapWorld source target w).event = w.event := by
  have targetBound : (nodes target).length ≤ bound := by rw [← same_count same]; exact sourceBound
  have code : labelCode learners source w.event = .auxiliary (position (auxiliary source) w.event) :=
    (labelCode_auxiliary_iff learners source _ _).mpr ⟨aux,rfl⟩
  rw [labelCodes same member] at code
  obtain ⟨newAux,index⟩ := (labelCode_auxiliary_iff learners target _ _).mp code
  apply position_injective (auxiliary target)
    (auxiliary_mem target (mapWorld_mem (same_count same) member) newAux) shared
  exact index.trans (auxiliary_position_eq aligned sourceBound targetBound
    (auxiliary_mem source member aux) shared)

/-- Matching coded tuples agree literally when their raw predecessor list
and their null or auxiliary label are used by both histories. -/
theorem fixed_of_shared_nonproper (allP : ∀ p, p ∈ participants)
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    (aligned : AlignedSlots bound source target) (sourceBound : (nodes source).length ≤ bound)
    {w : W P V} (member : w ∈ source.val) (past : w.time ∈ predecessorLists target)
    (label : w.event = .none ∨ (isAuxiliary w.event = true ∧ w.event ∈ auxiliary target)) :
    mapWorld source target w = w := by
  apply Prod.ext
  · exact authors allP same member
  apply Prod.ext
  · rcases label with null | ⟨aux,shared⟩
    · exact null_label_fixed same member null
    · exact shared_auxiliary_fixed same aligned sourceBound member aux shared
  · exact shared_time_fixed same aligned sourceBound member past

/-- Every tuple in the literal intersection occupies the corresponding
node of both diagrams. The two unary payloads remain distinct. -/
theorem mapWorld_fixed (allP : ∀ p, p ∈ participants)
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    (aligned : AlignedSlots bound source target) (sourceBound : (nodes source).length ≤ bound)
    {sourceValue targetValue : V} (sourceUnary : Unary source sourceValue)
    (targetUnary : Unary target targetValue) (different : sourceValue ≠ targetValue)
    {w : W P V} (left : w ∈ source.val) (right : w ∈ target.val) :
    mapWorld source target w = w := by
  apply fixed_of_shared_nonproper allP same aligned sourceBound left (predecessorLists_mem target right)
  rcases label_cases w.event with null | ⟨v,proposal⟩ | ⟨a,v,slow⟩ | aux
  · exact Or.inl null
  · exact (different ((sourceUnary.1 w left v proposal).symm.trans
      (targetUnary.1 w right v proposal))).elim
  · exact (different ((sourceUnary.2 w left a v slow).symm.trans
      (targetUnary.2 w right a v slow))).elim
  · exact Or.inr ⟨aux,auxiliary_mem target right aux⟩

/-- If the exact predecessor list is common but the tuple is absent from
the other history, its label is a proper own-payload label or an auxiliary
label that does not occur in the other history. -/
theorem private_shared_past (allP : ∀ p, p ∈ participants)
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    (aligned : AlignedSlots bound source target) (sourceBound : (nodes source).length ≤ bound)
    {own : V} (unary : Unary source own) (slow : OnlyProtectedSlow source learners)
    {w : W P V} (member : w ∈ source.val) (absent : w ∉ target.val)
    (past : w.time ∈ predecessorLists target) :
    w.event = .some ⟨.propose,[own]⟩ ∨
      (∃ a ∈ learners, w.event = .some ⟨.deliverSlow,[a,own]⟩) ∨
      (isAuxiliary w.event = true ∧ w.event ∉ auxiliary target) := by
  have fixedImpossible (labels : w.event = .none ∨
      (isAuxiliary w.event = true ∧ w.event ∈ auxiliary target)) : False := by
    have fixed := fixed_of_shared_nonproper allP same aligned sourceBound member past labels
    exact absent (fixed ▸ mapWorld_mem (same_count same) member)
  rcases label_cases w.event with null | ⟨v,proposal⟩ | ⟨a,v,delivery⟩ | aux
  · exact (fixedImpossible (Or.inl null)).elim
  · exact Or.inl ((unary.1 w member v proposal) ▸ proposal)
  · exact Or.inr (Or.inl ⟨a,slow w member a v delivery,
      (unary.2 w member a v delivery) ▸ delivery⟩)
  · exact Or.inr (Or.inr ⟨aux,fun present => fixedImpossible (Or.inr ⟨aux,present⟩)⟩)

theorem empty_time_fixed
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    {w : W P V} (member : w ∈ source.val) (empty : w.time = .mk []) :
    (mapWorld source target w).time = w.time := by
  rw [empty]
  cases time : (mapWorld source target w).time with
  | mk xs =>
    cases xs with
    | nil => rfl
    | cons z zs =>
      have before : z ∈ (mapWorld source target w).time := by
        rw [time]
        exact List.mem_cons_self ..
      obtain ⟨t,old,_⟩ := (pasts same member z).mp before
      rw [empty] at old
      cases old

theorem shared_list_predecessor
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    {w : W P V} (member : w ∈ source.val)
    (shared : w.time.toList ∈ UnarySeedCommonCore.sharedLists source target) :
    w.time ∈ predecessorLists target := by
  rcases List.mem_cons.mp shared with empty | shared
  · have pastEmpty : w.time = .mk [] := by
      cases time : w.time with
      | mk xs =>
        have listEmpty : xs = [] := by simp only [time] at empty; exact empty
        rw [listEmpty]
    have fixed := empty_time_fixed same member pastEmpty
    exact fixed ▸ predecessorLists_mem target (mapWorld_mem (same_count same) member)
  · obtain ⟨h,present,equal⟩ := List.mem_map.mp shared
    obtain ⟨_,right⟩ := List.mem_filter.mp present
    have samePast : h = w.time := by
      cases h with
      | mk xs =>
        cases time : w.time with
        | mk ys =>
          have listEqual : xs = ys := by simp only [time] at equal; exact equal
          exact congrArg PreHistory.mk listEqual
    exact samePast ▸ of_decide_eq_true right

theorem private_shared_list (allP : ∀ p, p ∈ participants)
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    (aligned : AlignedSlots bound source target) (sourceBound : (nodes source).length ≤ bound)
    {own : V} (unary : Unary source own) (slow : OnlyProtectedSlow source learners)
    {w : W P V} (member : w ∈ source.val) (absent : w ∉ target.val)
    (past : w.time.toList ∈ UnarySeedCommonCore.sharedLists source target) :
    w.event = .some ⟨.propose,[own]⟩ ∨
      (∃ a ∈ learners, w.event = .some ⟨.deliverSlow,[a,own]⟩) ∨
      (isAuxiliary w.event = true ∧ w.event ∉ auxiliary target) :=
  private_shared_past allP same aligned sourceBound unary slow member absent
    (shared_list_predecessor same member past)

/-- info: 'ModalDistribution.LowerBound.FiniteUnarySharedCore.mapWorld_fixed' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mapWorld_fixed

/-- info: 'ModalDistribution.LowerBound.FiniteUnarySharedCore.private_shared_past' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms private_shared_past

end ModalDistribution.LowerBound.FiniteUnarySharedCore
