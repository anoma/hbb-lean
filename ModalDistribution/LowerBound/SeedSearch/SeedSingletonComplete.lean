import ModalDistribution.LowerBound.SeedSearch.SeedOptimumSearch

/-! # Completeness of finite seed search for a singleton value type

Agreement and every seed-safety test are automatic when all payload values
are equal. Each eligible target then uses one proper proposal followed by
its designated delivery. These literal depth-two cones already belong to
the bounded syntax enumeration, without invoking a protocol automorphism.
-/

namespace ModalDistribution.LowerBound.SeedSingletonComplete

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append append_mem mem_append)
open HBB4.HeterogeneousRecovery.Concrete (Environment)
open ExposureSeedSafety
open SeedHistoryFinite
open SeedTargetEnumeration (Key Eligible Witness enumerate target)
open TopologyDepth.Synthesis (Target Within Realizable)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

def proposal (p : P) (v : V) : W P V := (p,.some ⟨.propose,[v]⟩,.mk [])
def delivery (k : Key P V) (p : P) : W P V :=
  (k.deliverer,.some ⟨.deliverSlow,[k.learner,k.value]⟩,.mk [proposal p k.value])

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem delivery_wellformed (k : Key P V) (p : P) :
    isHereditarilyTransitive (delivery k p).time :=
  (singleHist (E := (signature V).EventType) p (.some ⟨.propose,[k.value]⟩)).hered

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem cone_delivery (k : Key P V) (p : P) (w : W P V) :
    w ∈ cone (delivery k p) ↔ w = delivery k p ∨ w = proposal p k.value := by
  rw [mem_cone]
  change (w = delivery k p ∨ w ∈ [proposal p k.value]) ↔ _
  rw [List.mem_singleton]

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem delivery_witness (k : Key P V) (p : P) (member : p ∈ k.quorum)
    (designated : k.deliverer ∈ k.quorum) (different : p ≠ k.deliverer)
    (cap : Nat) (depth : 2 ≤ cap) : Witness cap k (delivery k p) := by
  refine ⟨rfl,rfl,⟨designated,?_⟩,?_,?_,?_,?_⟩
  · intro w hw
    exact (mem_singleHist.mp hw) ▸ member
  · intro q w z hw hz wp zp
    rcases (cone_delivery k p w).mp hw with rfl | rfl <;>
      rcases (cone_delivery k p z).mp hz with rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact (different (zp.trans wp.symm)).elim
    · exact (different (wp.trans zp.symm)).elim
    · exact Or.inr (Or.inr rfl)
  · intro w hw author
    rcases (cone_delivery k p w).mp hw with rfl | rfl
    · exact ⟨proposal p k.value,List.mem_cons_self ..,k.value,rfl⟩
    · exact (different author).elim
  · exact depth
  · refine ⟨proposal p k.value,List.mem_cons_self ..,rfl,?_⟩
    intro w hw u label
    rcases (cone_delivery k p w).mp hw with rfl | rfl
    · cases label
    · rfl

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem cone_input (k : Key P V) (p : P) {w : W P V}
    (member : w ∈ cone (delivery k p)) (a v : V)
    (label : w.event = .some ⟨.deliverSlow,[a,v]⟩) : PaddedEcho.Proposed w.time v := by
  rcases (cone_delivery k p w).mp member with rfl | rfl
  · have eq : k.learner = a ∧ k.value = v := by
      have hs := congrArg Signature.Event.args (MaybeEvent.some.inj label)
      simp at hs
      exact hs
    exact ⟨proposal p k.value,List.mem_cons_self ..,eq.2 ▸ rfl⟩
  · cases label

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem cone_critical (k : Key P V) (p : P) {w : W P V}
    (member : w ∈ cone (delivery k p)) : FiniteSeedLabels.Critical w.event := by
  rcases (cone_delivery k p w).mp member with rfl | rfl <;> trivial

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem cone_length (k : Key P V) (p : P) {w : W P V}
    (member : w ∈ cone (delivery k p)) : w.time.toList.length ≤ 1 := by
  rcases (cone_delivery k p w).mp member with rfl | rfl
  · exact Nat.le_refl 1
  · exact Nat.zero_le 1

variable [Subsingleton V]

omit [DecidableEq P] [DecidableEq V] in
theorem safe (F K : H P V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (B : V → Nat) (a v : V) : Safe F K T κ B a v := by
  intro d hd b u label
  dsimp only
  exact fun _ _ => Subsingleton.elim _ _

theorem checks (F : H P V) (participants : List P) (values learners : List V)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat) :
    ExposureSeedFiniteTest.Checks F participants values learners T κ B := by
  constructor
  · intro E _ rs _ r _ d hd a v _ b _ J C _ _ _ _ _
    exact safe F J T κ B b v
  · intro E _ rs _ r _ b _ v _ J _ _ _ _ _
    exact safe F J T κ B b v

omit [DecidableEq P] [DecidableEq V] in
theorem agreement (F : H P V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (B : V → Nat) : SeedReady.SeedAgreement F T κ B := by
  intro d hd e he a b v u dl el valid
  exact Subsingleton.elim (α := V) v u

/-- With one payload value, the sole depth requirement is two for each
eligible protected target. The resulting assignment passes every compiler
test and belongs to the explicit finite enumeration. -/
theorem accepted_of_lower (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : ExposureProfileEnvironment.QuorumBasis T bases)
    (cap : Nat)
    (lower : ∀ k ∈ enumerate participants values learners bases, 2 ≤ cap) :
    ∃ seeds ∈ SeedOptimumSearch.assignments participants values learners bases cap,
      SeedOptimumSearch.Accepted T κ B participants values learners cap seeds := by
  classical
  let keys := enumerate participants values learners bases
  have eligible {k : Key P V} (hk : k ∈ keys) : Eligible T k :=
    SeedTargetEnumeration.enumerate_eligible T bases basis participants values learners hk
  let pick (entry : {k : Key P V // k ∈ keys}) : P :=
    Classical.choose (eligible entry.property).2.2
  have picked (entry : {k : Key P V // k ∈ keys}) :
      pick entry ∈ entry.val.quorum ∧ pick entry ≠ entry.val.deliverer :=
    Classical.choose_spec (eligible entry.property).2.2
  let seeds := keys.attach.map fun entry => delivery entry.val (pick entry)
  have count : seeds.length = keys.length := by simp only [seeds,List.length_map,List.length_attach]
  have source {d : W P V} (member : d ∈ seeds) :
      ∃ entry : {k : Key P V // k ∈ keys}, d = delivery entry.val (pick entry) := by
    obtain ⟨entry,_,rfl⟩ := List.mem_map.mp member
    exact ⟨entry,rfl⟩
  have formed : ∀ d ∈ seeds, isHereditarilyTransitive d.time := by
    intro d hd
    obtain ⟨entry,rfl⟩ := source hd
    exact delivery_wellformed ..
  obtain ⟨F,built⟩ := build_complete seeds formed
  have cover := (build_sound built).1
  have memberFor (k : Key P V) (hk : k ∈ keys) : delivery k (pick ⟨k,hk⟩) ∈ seeds :=
    List.mem_map.mpr ⟨⟨k,hk⟩,List.mem_attach _ _,rfl⟩
  have targets : ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget F cap x := by
    intro x member
    obtain ⟨k,hk,matching⟩ := SeedTargetEnumeration.enumerate_complete T bases basis participants allP
      values allV learners x member
    have witness := delivery_witness k (pick ⟨k,hk⟩) (picked ⟨k,hk⟩).1 (eligible hk).2.1
      (picked ⟨k,hk⟩).2 cap (lower k hk)
    have seed : SeedReady.SeedTarget F cap (target T k (eligible hk)) :=
      ⟨_,seed_mem cover (memberFor k hk),witness⟩
    rwa [SeedTargetEnumeration.target_eq matching (eligible hk)] at seed
  have input : SeedReady.SeedInput F := by
    intro w hw a v label
    obtain ⟨d,hd,member⟩ := (cover w).mp hw
    obtain ⟨entry,rfl⟩ := source hd
    exact cone_input entry.val (pick entry) member a v label
  have bounded : seeds ∈ SeedOptimumSearch.assignments participants values learners bases cap := by
    apply (boundedAssignments_spec participants values keys.length cap seeds).mpr
    refine ⟨count,?_⟩
    intro d hd
    obtain ⟨entry,rfl⟩ := source hd
    have capLow := lower entry.val entry.property
    have keyPos : 0 < keys.length := List.length_pos_of_mem entry.property
    have pPos : 0 < participants.length := List.length_pos_of_mem (allP (pick entry))
    have width : 1 ≤ 2 * (keys.length * (participants.length * cap)) := by
      have cp : 0 < participants.length * cap := Nat.mul_pos pPos (by omega)
      have kp : 0 < keys.length * (participants.length * cap) := Nat.mul_pos keyPos cp
      omega
    have labels : ∀ w ∈ F.val.toList,
        w.event ∈ FiniteSeedLabels.alphabet values (keys.length * (participants.length * cap)) := by
      intro w hw
      obtain ⟨s,hs,member⟩ := (cover w).mp (mem_toList.mp hw)
      obtain ⟨e,rfl⟩ := source hs
      exact List.mem_append.mpr (Or.inl (FiniteSeedLabels.critical_covered values allV w.event
        (cone_critical e.val (pick e) member)))
    have lengths : ∀ w ∈ F.val.toList,
        w.time.toList.length ≤ 2 * (keys.length * (participants.length * cap)) := by
      intro w hw
      obtain ⟨s,hs,member⟩ := (cover w).mp (mem_toList.mp hw)
      obtain ⟨e,rfl⟩ := source hs
      exact Nat.le_trans (cone_length e.val (pick e) member) width
    exact FiniteSeedSyntax.candidates_complete participants _ _ F.val.toList
      (fun w hw t ht => mem_toList.mpr (F.time_subset (mem_toList.mp hw) t ht))
      (fun w _ => allP w.place) labels lengths cap
      (mem_toList.mpr (seed_mem cover (memberFor entry.val entry.property))) capLow
  exact ⟨seeds,bounded,F,built,input,agreement F T κ B,
    checks F participants values learners T κ B,targets⟩

/-- The complete search covers singleton values too. The premise is exactly
the original minimax realization, and the conclusion is membership in the
explicit finite assignment list with all compiler checks. -/
theorem complete (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (bases : V → List (List P)) (basis : ExposureProfileEnvironment.QuorumBasis T bases) :
    SeedOptimumSearch.Complete T κ B participants values bases := by
  intro cap real
  apply accepted_of_lower T κ B participants allP values allV values bases basis cap
  intro k hk
  have eligible := SeedTargetEnumeration.enumerate_eligible T bases basis participants values values hk
  obtain ⟨_,_,_,_,_,attains⟩ := real
  obtain ⟨_,_,_,_,within⟩ := attains (target T k eligible)
  obtain ⟨_,_,_,d,_,_,_,_,_,after,dep⟩ := within
  exact Nat.le_trans (TopologyDepth.after_lower after) dep

end ModalDistribution.LowerBound.SeedSingletonComplete
