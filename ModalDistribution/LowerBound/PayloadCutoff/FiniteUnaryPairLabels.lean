import ModalDistribution.LowerBound.PayloadCutoff.FiniteUnarySharedCore
import ModalDistribution.LowerBound.PayloadCutoff.FiniteUnaryLabelTransport
import ModalDistribution.LowerBound.PayloadCutoff.FactoredSeedGeometry

/-! # One label permutation for a pair of unary diagrams

Auxiliary-label positions give a computable bijection between equal unary
shapes. Two proposed auxiliary renamings extend to one global permutation
fixing every proper slow-contract label exactly when their cross equalities
agree with equality of the original labels. A payload permutation is applied
after this auxiliary permutation and never changes learner identifiers.
-/

namespace ModalDistribution.LowerBound.FiniteUnaryPairLabels

open BudgetDepth.Rounds (signature)
open FiniteUnaryDiagram FiniteUnaryDiagramIso FiniteUnarySharedCore
open scoped PreHistory

variable {A P V : Type}

def slotMap [DecidableEq A] (source target : List A) (a : A) : A :=
  (target[position source a]?).getD a

theorem slotMap_lookup [DecidableEq A] {source target : List A}
    (count : source.length = target.length) {a : A} (member : a ∈ source) :
    target[position source a]? = some (slotMap source target a) := by
  have inside := position_lt source member
  rw [count] at inside
  cases found : target[position source a]? with
  | none => exact (Nat.not_le_of_lt inside (List.getElem?_eq_none_iff.mp found)).elim
  | some b => simp only [slotMap,found,Option.getD_some]

theorem slotMap_mem [DecidableEq A] {source target : List A}
    (count : source.length = target.length) {a : A} (member : a ∈ source) :
    slotMap source target a ∈ target := List.mem_of_getElem? (slotMap_lookup count member)

theorem slotMap_position [DecidableEq A] {source target : List A}
    (count : source.length = target.length) (distinct : target.Nodup)
    {a : A} (member : a ∈ source) :
    position target (slotMap source target a) = position source a := by
  have old := position_lt source member
  rw [count] at old
  exact ((List.getElem?_inj old distinct).mp ((slotMap_lookup count member).trans
    (position_get target (slotMap_mem count member)).symm)).symm

theorem slotMap_inverse [DecidableEq A] {source target : List A}
    (count : source.length = target.length) (distinct : target.Nodup)
    {a : A} (member : a ∈ source) :
    slotMap target source (slotMap source target a) = a := by
  change (source[position target (slotMap source target a)]?).getD (slotMap source target a) = a
  rw [slotMap_position count distinct member,position_get source member]
  rfl

theorem slotMap_injective [DecidableEq A] {source target : List A}
    (count : source.length = target.length) (distinct : target.Nodup)
    {a b : A} (ha : a ∈ source) (hb : b ∈ source)
    (equal : slotMap source target a = slotMap source target b) : a = b := by
  have mapped := congrArg (slotMap target source) equal
  simpa only [slotMap_inverse count distinct ha,slotMap_inverse count distinct hb] using mapped

theorem slotMap_surjective [DecidableEq A] {source target : List A}
    (count : source.length = target.length) (distinct : source.Nodup)
    {b : A} (member : b ∈ target) : ∃ a ∈ source, slotMap source target a = b :=
  ⟨slotMap target source b,slotMap_mem count.symm member,slotMap_inverse count.symm distinct member⟩

variable [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (W P V) := ExposureSeedFiniteTest.Executable.worldDecidableEq
local instance : DecidableEq (Label V) := labelDecidableEq
local instance : DecidableEq (PreHistory P (signature V).EventType) := predecessorDecidableEq

def auxiliaryMap (source target : H P V) : Label V → Label V :=
  slotMap (auxiliary source) (auxiliary target)

variable {participants : List P} {learners : List V} {source target : H P V}
variable {sourceRoots targetRoots : List (W P V)}

theorem auxiliary_count
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots) :
    (auxiliary source).length = (auxiliary target).length := congrArg Shape.auxiliaryCount same

theorem auxiliary_map_mem
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    {a : Label V} (member : a ∈ auxiliary source) : auxiliaryMap source target a ∈ auxiliary target :=
  slotMap_mem (auxiliary_count same) member

theorem auxiliary_map_inverse
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    {a : Label V} (member : a ∈ auxiliary source) :
    auxiliaryMap target source (auxiliaryMap source target a) = a :=
  slotMap_inverse (auxiliary_count same) (distinct_nodup _) member

theorem auxiliary_map_injective
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    {a b : Label V} (ha : a ∈ auxiliary source) (hb : b ∈ auxiliary source)
    (equal : auxiliaryMap source target a = auxiliaryMap source target b) : a = b :=
  slotMap_injective (auxiliary_count same) (distinct_nodup _) ha hb equal

theorem auxiliary_map_surjective
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    {b : Label V} (member : b ∈ auxiliary target) :
    ∃ a ∈ auxiliary source, auxiliaryMap source target a = b :=
  slotMap_surjective (auxiliary_count same) (distinct_nodup _) member

theorem auxiliary_map_position
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    {a : Label V} (member : a ∈ auxiliary source) :
    position (auxiliary target) (auxiliaryMap source target a) = position (auxiliary source) a :=
  slotMap_position (auxiliary_count same) (distinct_nodup _) member

theorem world_auxiliary
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    {w : W P V} (member : w ∈ source.val) (aux : isAuxiliary w.event = true) :
    (mapWorld source target w).event = auxiliaryMap source target w.event := by
  have code : labelCode learners source w.event = .auxiliary (position (auxiliary source) w.event) :=
    (labelCode_auxiliary_iff learners source _ _).mpr ⟨aux,rfl⟩
  rw [labelCodes same member] at code
  obtain ⟨newAux,index⟩ := (labelCode_auxiliary_iff learners target _ _).mp code
  apply position_injective (auxiliary target)
    (auxiliary_mem target (mapWorld_mem (same_count same) member) newAux)
    (auxiliary_map_mem same (auxiliary_mem source member aux))
  exact index.trans (auxiliary_map_position same (auxiliary_mem source member aux)).symm

theorem world_proposal
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    {own : V} (unary : Unary target own) (slow : OnlyProtectedSlow target learners)
    {w : W P V} (member : w ∈ source.val) {v : V} (label : w.event = .some ⟨.propose,[v]⟩) :
    (mapWorld source target w).event = .some ⟨.propose,[own]⟩ := by
  have decoded := FiniteUnaryLabelTransport.decode_spec own learners target unary slow
    (mapWorld_mem (same_count same) member)
  rw [← labelCodes same member,label] at decoded
  exact (Option.some.inj decoded).symm

theorem world_slow
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    {own : V} (unary : Unary target own) (sourceSlow : OnlyProtectedSlow source learners)
    (targetSlow : OnlyProtectedSlow target learners)
    {w : W P V} (member : w ∈ source.val) {a v : V}
    (label : w.event = .some ⟨.deliverSlow,[a,v]⟩) :
    (mapWorld source target w).event = .some ⟨.deliverSlow,[a,own]⟩ := by
  have decoded := FiniteUnaryLabelTransport.decode_spec own learners target unary targetSlow
    (mapWorld_mem (same_count same) member)
  rw [← labelCodes same member,label] at decoded
  simp only [labelCode,FiniteUnaryLabelTransport.decode,
    position_get learners (sourceSlow w member a v label)] at decoded
  exact (Option.some.inj decoded).symm

omit [DecidableEq V] in
theorem auxiliary_noncritical (label : Label V) :
    isAuxiliary label = true ↔ ¬ FiniteSeedLabels.Critical label := by
  cases label with
  | none => simp [isAuxiliary,FiniteSeedLabels.Critical]
  | some event =>
    rcases event with ⟨symbol,args⟩
    cases symbol <;> cases args with
    | nil => simp [isAuxiliary,FiniteSeedLabels.Critical]
    | cons a rest =>
      cases rest with
      | nil => simp [isAuxiliary,FiniteSeedLabels.Critical]
      | cons b tail => cases tail <;> simp [isAuxiliary,FiniteSeedLabels.Critical]

theorem auxiliary_member (history : H P V) {label : Label V} (member : label ∈ auxiliary history) :
    (∃ w ∈ history.val, w.event = label) ∧ isAuxiliary label = true := by
  obtain ⟨present,aux⟩ := List.mem_filter.mp ((mem_distinct _ _).mp member)
  obtain ⟨w,old,equal⟩ := List.mem_map.mp present
  exact ⟨⟨w,(nodes_mem history w).mp old,equal⟩,aux⟩

theorem auxiliary_reserved {history : H P V}
    (normal : GuardedLearnerFast.Compiler.NormalizedSeed history)
    {label : Label V} (member : label ∈ auxiliary history) : ∃ n, label = FiniteSeedLabels.reserved n := by
  obtain ⟨⟨w,old,equal⟩,aux⟩ := auxiliary_member history member
  rcases normal w old with critical | ⟨n,reserved⟩
  · exact ((auxiliary_noncritical label).mp aux (equal ▸ critical)).elim
  · exact ⟨n,equal.symm.trans reserved⟩

/-- Extend the two finite auxiliary maps simultaneously. Their images may
be any noncritical labels; a separate payload step is handled below. -/
theorem pair_iso (H K : History P (signature V).EventType) (left right : Label V → Label V)
    (leftInjective : ∀ a ∈ auxiliary H, ∀ b ∈ auxiliary H, left a = left b → a = b)
    (rightInjective : ∀ a ∈ auxiliary K, ∀ b ∈ auxiliary K, right a = right b → a = b)
    (cross : ∀ a ∈ auxiliary H, ∀ b ∈ auxiliary K, left a = right b ↔ a = b)
    (leftFresh : ∀ a ∈ auxiliary H, ¬ FiniteSeedLabels.Critical (left a))
    (rightFresh : ∀ a ∈ auxiliary K, ¬ FiniteSeedLabels.Critical (right a)) :
    ∃ e : EventLabelAutomorphism.Iso V,
      (∀ a ∈ auxiliary H, e.equiv.toFun a = left a) ∧
      (∀ a ∈ auxiliary K, e.equiv.toFun a = right a) := by
  classical
  let next : Label V → Label V := fun a => if a ∈ auxiliary H then left a else right a
  have nextLeft {a : Label V} (member : a ∈ auxiliary H) : next a = left a := if_pos member
  have nextRight {a : Label V} (member : a ∈ auxiliary K) : next a = right a := by
    by_cases old : a ∈ auxiliary H
    · exact (nextLeft old).trans ((cross a old a member).mpr rfl)
    · exact if_neg old
  obtain ⟨permutation,agrees,fixes⟩ := FiniteSeedLabels.extend_fixed
    (auxiliary H ++ auxiliary K) next FiniteSeedLabels.Critical (by
      intro a ha b hb equal
      rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
      · rw [nextLeft ha,nextLeft hb] at equal
        exact leftInjective a ha b hb equal
      · rw [nextLeft ha,nextRight hb] at equal
        exact (cross a ha b hb).mp equal
      · rw [nextRight ha,nextLeft hb] at equal
        exact ((cross b hb a ha).mp equal.symm).symm
      · rw [nextRight ha,nextRight hb] at equal
        exact rightInjective a ha b hb equal) (by
      intro a member
      rcases List.mem_append.mp member with member | member
      · exact ⟨(auxiliary_noncritical a).mp (auxiliary_member H member).2,
          (nextLeft member).symm ▸ leftFresh a member⟩
      · exact ⟨(auxiliary_noncritical a).mp (auxiliary_member K member).2,
          (nextRight member).symm ▸ rightFresh a member⟩)
  exact ⟨⟨permutation,fixes⟩,
    fun a member => (agrees a (List.mem_append.mpr (Or.inl member))).trans (nextLeft member),
    fun a member => (agrees a (List.mem_append.mpr (Or.inr member))).trans (nextRight member)⟩

omit [DecidableEq V] in
theorem payload_reserved (payload : V ≃ V) (n : Nat) :
    (PayloadEventAutomorphism.iso payload).equiv.toFun (FiniteSeedLabels.reserved n) =
      FiniteSeedLabels.reserved n := rfl

/-- Pointwise field conditions for a clone imply the exact composite label
equivalence used by `FiniteSeedAcceptanceTransport`. -/
theorem world_labels (history : H P V) (own nextValue : V) (unary : Unary history own)
    (g : W P V → W P V) (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V)
    (value : payload.toFun own = nextValue) (auxMap : Label V → Label V)
    (auxAgrees : ∀ a ∈ auxiliary history, e.equiv.toFun a = auxMap a)
    (null : ∀ w ∈ history.val, w.event = .none → (g w).event = .none)
    (proposal : ∀ w ∈ history.val, w.event = .some ⟨.propose,[own]⟩ →
      (g w).event = .some ⟨.propose,[nextValue]⟩)
    (slow : ∀ w ∈ history.val, ∀ a, w.event = .some ⟨.deliverSlow,[a,own]⟩ →
      (g w).event = .some ⟨.deliverSlow,[a,nextValue]⟩)
    (aux : ∀ w ∈ history.val, isAuxiliary w.event = true →
      (g w).event = (PayloadEventAutomorphism.iso payload).equiv.toFun (auxMap w.event)) :
    ∀ w ∈ history.val, (g w).event = (FactoredSeedGeometry.labels e payload).toFun w.event := by
  intro w member
  rcases label_cases w.event with empty | ⟨v,proper⟩ | ⟨a,v,proper⟩ | auxiliary
  · rw [null w member empty,empty,FactoredSeedGeometry.labels_null]
  · have ownLabel : w.event = .some ⟨.propose,[own]⟩ := (unary.1 w member v proper) ▸ proper
    rw [proposal w member ownLabel,ownLabel]
    change _ = (PayloadEventAutomorphism.iso payload).equiv.toFun
      (e.equiv.toFun (.some ⟨.propose,[own]⟩))
    rw [e.critical (.some ⟨.propose,[own]⟩) trivial]
    change (.some ⟨.propose,[nextValue]⟩ : Label V) = .some ⟨.propose,[payload.toFun own]⟩
    rw [value]
  · have ownLabel : w.event = .some ⟨.deliverSlow,[a,own]⟩ := (unary.2 w member a v proper) ▸ proper
    rw [slow w member a ownLabel,ownLabel]
    change _ = (PayloadEventAutomorphism.iso payload).equiv.toFun
      (e.equiv.toFun (.some ⟨.deliverSlow,[a,own]⟩))
    rw [e.critical (.some ⟨.deliverSlow,[a,own]⟩) trivial]
    change (.some ⟨.deliverSlow,[a,nextValue]⟩ : Label V) = .some ⟨.deliverSlow,[a,payload.toFun own]⟩
    rw [value]
  · rw [aux w member auxiliary]
    change _ = (PayloadEventAutomorphism.iso payload).equiv.toFun (e.equiv.toFun w.event)
    rw [auxAgrees w.event (auxiliary_mem history member auxiliary)]

theorem world_labels_reserved (history : H P V) (own nextValue : V) (unary : Unary history own)
    (g : W P V → W P V) (e : EventLabelAutomorphism.Iso V) (payload : V ≃ V)
    (value : payload.toFun own = nextValue) (auxMap : Label V → Label V)
    (auxAgrees : ∀ a ∈ auxiliary history, e.equiv.toFun a = auxMap a)
    (reserved : ∀ a ∈ auxiliary history, ∃ n, auxMap a = FiniteSeedLabels.reserved n)
    (null : ∀ w ∈ history.val, w.event = .none → (g w).event = .none)
    (proposal : ∀ w ∈ history.val, w.event = .some ⟨.propose,[own]⟩ →
      (g w).event = .some ⟨.propose,[nextValue]⟩)
    (slow : ∀ w ∈ history.val, ∀ a, w.event = .some ⟨.deliverSlow,[a,own]⟩ →
      (g w).event = .some ⟨.deliverSlow,[a,nextValue]⟩)
    (aux : ∀ w ∈ history.val, isAuxiliary w.event = true → (g w).event = auxMap w.event) :
    ∀ w ∈ history.val, (g w).event = (FactoredSeedGeometry.labels e payload).toFun w.event := by
  apply world_labels history own nextValue unary g e payload value auxMap auxAgrees null proposal slow
  intro w member auxiliary
  obtain ⟨n,label⟩ := reserved w.event (auxiliary_mem history member auxiliary)
  rw [aux w member auxiliary,label,payload_reserved]

/-- info: 'ModalDistribution.LowerBound.FiniteUnaryPairLabels.pair_iso' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pair_iso

/-- info: 'ModalDistribution.LowerBound.FiniteUnaryPairLabels.world_labels_reserved' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms world_labels_reserved

end ModalDistribution.LowerBound.FiniteUnaryPairLabels
