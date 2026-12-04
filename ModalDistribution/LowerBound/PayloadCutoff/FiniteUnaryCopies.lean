import ModalDistribution.LowerBound.PayloadCutoff.FiniteUnaryFreshCopy
import ModalDistribution.LowerBound.SyntaxTransport.PayloadPairPermutation

/-! # Finite families of unary copies with one common equality pattern

Each copy fixes the literal common history, common predecessor lists and
common auxiliary labels of the prototype pair. Private worlds, predecessor
lists and auxiliary labels of different copies are distinct. The statements
refer to tuple identity and raw-list identity, not only causal membership.
-/

namespace ModalDistribution.LowerBound.FiniteUnaryCopies

open BudgetDepth.Rounds (signature)
open FiniteUnaryDiagram
open UnarySeedCommonCore (intersection sharedLists)
open FiniteUnaryFreshCopy (commonLabels)
open scoped PreHistory

variable {P V : Type} [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (W P V) := ExposureSeedFiniteTest.Executable.worldDecidableEq
local instance : DecidableEq (Label V) := labelDecidableEq
local instance : DecidableEq (PreHistory P (signature V).EventType) := predecessorDecidableEq

structure Clone (source target : H P V) (sourceValue : V) where
  value : V
  lists : HistoryListAutomorphism.ListIso (W P V)
  events : EventLabelAutomorphism.Iso V
  payload : V ≃ V
  payload_value : payload.toFun sourceValue = value
  fixedWorlds : ∀ w ∈ (intersection source target).val,
    FiniteSeedAcceptanceTransport.world lists events payload w = w
  fixedLists : ∀ xs ∈ sharedLists source target,
    FactoredSeedGeometry.forward lists events payload (.mk xs) = .mk xs
  fixedLabels : ∀ label ∈ commonLabels source target, events.equiv.toFun label = label
  reservedLabels : ∀ label ∈ auxiliary source,
    ∃ n, events.equiv.toFun label = FiniteSeedLabels.reserved n

namespace Clone

variable {source target : H P V} {sourceValue : V}

abbrev world (copy : Clone source target sourceValue) : W P V → W P V :=
  FiniteSeedAcceptanceTransport.world copy.lists copy.events copy.payload

abbrev forward (copy : Clone source target sourceValue) :
    PreHistory P (signature V).EventType → PreHistory P (signature V).EventType :=
  FactoredSeedGeometry.forward copy.lists copy.events copy.payload

def history (copy : Clone source target sourceValue) : H P V :=
  FactoredSeedGeometry.image copy.lists copy.events copy.payload source

theorem members (copy : Clone source target sourceValue) (w : W P V) :
    w ∈ copy.history.val ↔ ∃ t ∈ source.val, w = copy.world t :=
  FactoredSeedGeometry.image_members copy.lists copy.events copy.payload source w

theorem world_mem (copy : Clone source target sourceValue) {w : W P V}
    (member : w ∈ source.val) : copy.world w ∈ copy.history.val :=
  (copy.members _).mpr ⟨w,member,rfl⟩

theorem injective (copy : Clone source target sourceValue) : Function.Injective copy.world :=
  FactoredSeedGeometry.world_injective copy.lists copy.events copy.payload

theorem forward_injective (copy : Clone source target sourceValue) : Function.Injective copy.forward :=
  FactoredSeedGeometry.forward_injective copy.lists copy.events copy.payload

theorem time (copy : Clone source target sourceValue) (w : W P V) :
    (copy.world w).time = copy.forward w.time :=
  FactoredSeedGeometry.world_time copy.lists copy.events copy.payload w

theorem fixed_time (copy : Clone source target sourceValue)
    (past : PreHistory P (signature V).EventType)
    (shared : past.toList ∈ sharedLists source target) : copy.forward past = past := by
  cases past with
  | mk xs => exact copy.fixedLists xs shared

theorem unary (copy : Clone source target sourceValue) (old : Unary source sourceValue) :
    Unary copy.history copy.value := by
  have result := FactoredSeedGeometry.unary copy.lists copy.events copy.payload
    (FactoredSeedGeometry.image_members copy.lists copy.events copy.payload source) old
  rwa [copy.payload_value] at result

theorem onlyProtectedSlow (copy : Clone source target sourceValue) (learners : List V)
    (old : OnlyProtectedSlow source learners) : OnlyProtectedSlow copy.history learners :=
  FactoredSeedGeometry.onlyProtectedSlow copy.lists copy.events copy.payload
    (FactoredSeedGeometry.image_members copy.lists copy.events copy.payload source) learners old

theorem normalized (copy : Clone source target sourceValue)
    (old : GuardedLearnerFast.Compiler.NormalizedSeed source) :
    GuardedLearnerFast.Compiler.NormalizedSeed copy.history :=
  FactoredSeedGeometry.normalized copy.lists copy.events copy.payload
    (FactoredSeedGeometry.image_members copy.lists copy.events copy.payload source) old copy.reservedLabels

theorem auxiliary_label (copy : Clone source target sourceValue) {w : W P V}
    (member : w ∈ source.val) (aux : isAuxiliary w.event = true) :
    (copy.world w).event = copy.events.equiv.toFun w.event := by
  obtain ⟨n,mapped⟩ := copy.reservedLabels w.event (auxiliary_mem source member aux)
  change PayloadEventAutomorphism.relabel copy.payload.toFun
    (copy.events.equiv.toFun w.event) = copy.events.equiv.toFun w.event
  rw [mapped]
  rfl

end Clone

structure PairPattern {source target : H P V} {sourceValue : V}
    (left right : Clone source target sourceValue) : Prop where
  worlds : ∀ w ∈ source.val, ∀ t ∈ source.val,
    left.world w = right.world t ↔ w = t ∧ w ∈ (intersection source target).val
  pasts : ∀ w ∈ source.val, ∀ t ∈ source.val,
    (left.world w).time = (right.world t).time ↔
      w.time = t.time ∧ w.time.toList ∈ sharedLists source target
  labels : ∀ a ∈ auxiliary source, ∀ b ∈ auxiliary source,
    left.events.equiv.toFun a = right.events.equiv.toFun b ↔
      a = b ∧ a ∈ commonLabels source target

namespace PairPattern

variable {source target : H P V} {sourceValue : V}
variable {left right : Clone source target sourceValue}

theorem symm (pattern : PairPattern left right) : PairPattern right left := by
  constructor
  · intro w hw t ht
    constructor
    · intro equal
      have result := (pattern.worlds t ht w hw).mp equal.symm
      exact ⟨result.1.symm,result.1 ▸ result.2⟩
    · rintro ⟨rfl,member⟩
      exact ((pattern.worlds w hw w ht).mpr ⟨rfl,member⟩).symm
  · intro w hw t ht
    constructor
    · intro equal
      have result := (pattern.pasts t ht w hw).mp equal.symm
      exact ⟨result.1.symm,by simpa only [result.1] using result.2⟩
    · rintro ⟨equal,shared⟩
      exact ((pattern.pasts t ht w hw).mpr
        ⟨equal.symm,by simpa only [equal] using shared⟩).symm
  · intro a ha b hb
    constructor
    · intro equal
      have result := (pattern.labels b hb a ha).mp equal.symm
      exact ⟨result.1.symm,result.1 ▸ result.2⟩
    · rintro ⟨rfl,member⟩
      exact ((pattern.labels a ha a hb).mpr ⟨rfl,member⟩).symm

/-- The construction may avoid a larger finite family. For one old copy,
only these three private-identity inequalities are needed. -/
theorem of_fresh
    (privateWorlds : ∀ t ∈ source.val, t ∉ (intersection source target).val →
      right.world t ∉ left.history.val)
    (privatePasts : ∀ t ∈ source.val, t.time.toList ∉ sharedLists source target →
      ∀ w ∈ source.val, (left.world w).time.toList.length < (right.world t).time.toList.length)
    (privateLabels : ∀ b ∈ auxiliary source, b ∉ commonLabels source target →
      ∀ a ∈ auxiliary source, right.events.equiv.toFun b ≠ left.events.equiv.toFun a) :
    PairPattern left right := by
  classical
  constructor
  · intro w hw t ht
    constructor
    · intro equal
      have core : t ∈ (intersection source target).val := by
        apply Classical.byContradiction
        intro absent
        exact privateWorlds t ht absent (equal ▸ left.world_mem hw)
      have identical : w = t := left.injective
        (equal.trans ((right.fixedWorlds t core).trans (left.fixedWorlds t core).symm))
      exact ⟨identical,identical.symm ▸ core⟩
    · rintro ⟨rfl,core⟩
      exact (left.fixedWorlds w core).trans (right.fixedWorlds w core).symm
  · intro w hw t ht
    constructor
    · intro equal
      have shared : t.time.toList ∈ sharedLists source target := by
        apply Classical.byContradiction
        intro absent
        have longer := privatePasts t ht absent w hw
        rw [equal] at longer
        exact Nat.lt_irrefl _ longer
      have identical : w.time = t.time := by
        apply left.forward_injective
        rw [← left.time w,equal,right.time t,right.fixed_time t.time shared,
          left.fixed_time t.time shared]
      exact ⟨identical,by simpa only [identical] using shared⟩
    · rintro ⟨equal,shared⟩
      rw [left.time w,right.time t,left.fixed_time w.time shared]
      have rightShared : t.time.toList ∈ sharedLists source target := by
        simpa only [equal] using shared
      rw [right.fixed_time t.time rightShared,equal]
  · intro a ha b hb
    constructor
    · intro equal
      have common : b ∈ commonLabels source target := by
        apply Classical.byContradiction
        intro absent
        exact privateLabels b hb absent a ha equal.symm
      have identical : a = b := EventLabelAutomorphism.label_injective left.events
        (equal.trans ((right.fixedLabels b common).trans (left.fixedLabels b common).symm))
      exact ⟨identical,identical.symm ▸ common⟩
    · rintro ⟨rfl,common⟩
      exact (left.fixedLabels a common).trans (right.fixedLabels a common).symm

end PairPattern

theorem auxiliary_witness (source : H P V) {label : Label V}
    (member : label ∈ auxiliary source) :
    ∃ w ∈ source.val, w.event = label ∧ isAuxiliary label = true := by
  obtain ⟨present,aux⟩ := List.mem_filter.mp ((mem_distinct _ _).mp member)
  obtain ⟨w,listed,label⟩ := List.mem_map.mp present
  exact ⟨w,(nodes_mem source w).mp listed,label,aux⟩

theorem auxiliary_reserved (source : H P V)
    (normal : GuardedLearnerFast.Compiler.NormalizedSeed source)
    {label : Label V} (member : label ∈ auxiliary source) :
    ∃ n, label = FiniteSeedLabels.reserved n := by
  obtain ⟨w,member,equal,aux⟩ := auxiliary_witness source member
  rcases normal w member with critical | reserved
  · exact (FiniteUnaryFreshLabels.auxiliary_not_critical aux (equal ▸ critical)).elim
  · exact equal ▸ reserved

def avoided {source target : H P V} {sourceValue : V}
    (copies : List (Clone source target sourceValue)) : List (W P V) :=
  copies.flatMap (fun copy => copy.history.val.toList)

theorem avoided_mem {source target : H P V} {sourceValue : V}
    (copies : List (Clone source target sourceValue)) (w : W P V) :
    w ∈ avoided copies ↔ ∃ copy ∈ copies, w ∈ copy.history.val := by
  simp only [avoided,List.mem_flatMap,mem_toList]

/-- One additional payload can be added to any finite collection of copies.
The old collection need not itself satisfy PairPattern for this step. -/
theorem fresh_clone (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (source target : H P V) (sourceRoots targetRoots : List (W P V))
    (bound : Nat)
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    (aligned : FiniteUnarySharedCore.AlignedSlots bound source target)
    (sourceBound : (nodes source).length ≤ bound)
    (sourceValue targetValue : V) (sourceUnary : Unary source sourceValue)
    (targetUnary : Unary target targetValue) (different : sourceValue ≠ targetValue)
    (sourceSlow : OnlyProtectedSlow source learners)
    (normal : GuardedLearnerFast.Compiler.NormalizedSeed source)
    (copies : List (Clone source target sourceValue)) (value : V)
    (newValue : ∀ copy ∈ copies, copy.value ≠ value) :
    ∃ copy : Clone source target sourceValue,
      copy.value = value ∧ ∀ old ∈ copies, PairPattern old copy := by
  classical
  let payload : V ≃ V := ⟨PayloadPairPermutation.swap sourceValue value,
    PayloadPairPermutation.swap sourceValue value,
    PayloadPairPermutation.swap_twice sourceValue value,
    PayloadPairPermutation.swap_twice sourceValue value⟩
  have payloadValue : payload.toFun sourceValue = value := PayloadPairPermutation.swap_left sourceValue value
  have noProposal : ∀ z ∈ avoided copies,
      z.event ≠ .some ⟨.propose,[payload.toFun sourceValue]⟩ := by
    intro z member label
    obtain ⟨copy,present,prior⟩ := (avoided_mem copies z).mp member
    have own := (copy.unary sourceUnary).1 z prior _ label
    exact newValue copy present (own.symm.trans payloadValue)
  have noSlow : ∀ z ∈ avoided copies, ∀ a : V,
      z.event ≠ .some ⟨.deliverSlow,[a,payload.toFun sourceValue]⟩ := by
    intro z member a label
    obtain ⟨copy,present,prior⟩ := (avoided_mem copies z).mp member
    have own := (copy.unary sourceUnary).2 z prior a _ label
    exact newValue copy present (own.symm.trans payloadValue)
  obtain ⟨e,f,fixedLabels,freshLabels,fixedWorlds,fixedLists,freshWorlds,freshPasts⟩ :=
    FiniteUnaryFreshCopy.fresh participants allP learners source target sourceRoots targetRoots bound
      same aligned sourceBound sourceValue targetValue sourceUnary targetUnary different sourceSlow normal
      payload (avoided copies) noProposal noSlow
  have reservedLabels : ∀ label ∈ auxiliary source, ∃ n, e.equiv.toFun label = FiniteSeedLabels.reserved n := by
    intro label member
    by_cases common : label ∈ commonLabels source target
    · obtain ⟨n,equal⟩ := auxiliary_reserved source normal member
      exact ⟨n,(fixedLabels label common).trans equal⟩
    · obtain ⟨n,equal,_⟩ := freshLabels label member common
      exact ⟨n,equal⟩
  let copy : Clone source target sourceValue := {
    value := value
    lists := f
    events := e
    payload := payload
    payload_value := payloadValue
    fixedWorlds := fixedWorlds
    fixedLists := fixedLists
    fixedLabels := fixedLabels
    reservedLabels := reservedLabels }
  refine ⟨copy,rfl,?_⟩
  intro old present
  apply PairPattern.of_fresh
  · intro t member privateWorld collision
    exact freshWorlds t member privateWorld ((avoided_mem copies _).mpr ⟨old,present,collision⟩)
  · intro t member privatePast w prior
    exact freshPasts t member privatePast (old.world w)
      ((avoided_mem copies _).mpr ⟨old,present,old.world_mem prior⟩)
  · intro b hb privateLabel a ha equal
    obtain ⟨w,member,label,aux⟩ := auxiliary_witness source ha
    obtain ⟨n,mapped,outside⟩ := freshLabels b hb privateLabel
    have oldLabel : (old.world w).event = old.events.equiv.toFun a := by
      rw [old.auxiliary_label member (by simpa only [label] using aux),label]
    have collision : FiniteSeedLabels.reserved n = (old.world w).event :=
      mapped.symm.trans (equal.trans oldLabel.symm)
    apply outside
    apply List.mem_append_right
    exact collision.symm ▸ List.mem_map.mpr
      ⟨old.world w,(avoided_mem copies _).mpr ⟨old,present,old.world_mem member⟩,rfl⟩

def Coherent {source target : H P V} {sourceValue : V}
    (copies : List (Clone source target sourceValue)) : Prop :=
  ∀ left ∈ copies, ∀ right ∈ copies, left.value ≠ right.value → PairPattern left right

/-- Every finite set of payloads admits copies of the extracted unary
diagram with the prototype pair's literal common/private equality pattern. -/
theorem finite_family (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (source target : H P V) (sourceRoots targetRoots : List (W P V))
    (bound : Nat)
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    (aligned : FiniteUnarySharedCore.AlignedSlots bound source target)
    (sourceBound : (nodes source).length ≤ bound)
    (sourceValue targetValue : V) (sourceUnary : Unary source sourceValue)
    (targetUnary : Unary target targetValue) (different : sourceValue ≠ targetValue)
    (sourceSlow : OnlyProtectedSlow source learners)
    (normal : GuardedLearnerFast.Compiler.NormalizedSeed source)
    (payloads : List V) (distinct : payloads.Nodup) :
    ∃ copies : List (Clone source target sourceValue),
      copies.map Clone.value = payloads ∧ Coherent copies := by
  induction payloads with
  | nil => exact ⟨[],rfl,fun _ member => nomatch member⟩
  | cons value rest ih =>
    obtain ⟨absent,distinctRest⟩ := List.nodup_cons.mp distinct
    obtain ⟨copies,values,coherent⟩ := ih distinctRest
    have newValue : ∀ copy ∈ copies, copy.value ≠ value := by
      intro copy member equal
      have own : copy.value ∈ rest := values ▸ List.mem_map.mpr ⟨copy,member,rfl⟩
      exact absent (equal ▸ own)
    obtain ⟨copy,valueEq,patterns⟩ := fresh_clone participants allP learners source target sourceRoots targetRoots
      bound same aligned sourceBound sourceValue targetValue sourceUnary targetUnary different sourceSlow normal
      copies value newValue
    refine ⟨copy :: copies,?_,?_⟩
    · simp only [List.map_cons,valueEq,values]
    · intro left hl right hr unequal
      rcases List.mem_cons.mp hl with firstLeft | oldLeft
      · subst left
        rcases List.mem_cons.mp hr with firstRight | oldRight
        · subst right
          exact (unequal rfl).elim
        · exact (patterns right oldRight).symm
      · rcases List.mem_cons.mp hr with firstRight | oldRight
        · subst right
          exact patterns left oldLeft
        · exact coherent left oldLeft right oldRight unequal

/-- info: 'ModalDistribution.LowerBound.FiniteUnaryCopies.PairPattern.of_fresh' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PairPattern.of_fresh

/-- info: 'ModalDistribution.LowerBound.FiniteUnaryCopies.finite_family' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_family

end ModalDistribution.LowerBound.FiniteUnaryCopies
