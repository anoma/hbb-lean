import ModalDistribution.LowerBound.SeedReadyFastInitial
import ModalDistribution.LowerBound.GuardedLearnerFastValuePool

/-! # Initial completion histories over a finite payload pool

The finite pool covers only proposal payloads already present in the old
history. Hidden completion proposes that pool and leaves every other value
unused. No covering list for the full value type is assumed.
-/

namespace ModalDistribution.LowerBound.SeedReady.Fast.ValuePool.Completion

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append append_mem append_subset)
open ExposureSeedExtension
open SeedReady.Fast.Completion
open GuardedLearnerFast.ValuePool (ArgumentsIn arguments arguments_cover)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

omit [Nonempty P] in
theorem addInputs_arguments {K : History P (signature V).EventType} {values : List V}
    (bound : ArgumentsIn K values) (r : P) : ArgumentsIn (addInputs K r values) values := by
  intro w hw E label z hz
  by_cases old : w ∈ K.val
  · exact bound w old E label z hz
  · obtain ⟨_,v,member,prop⟩ := addInputs_new K r values hw old
    have eq := MaybeEvent.some.inj (prop.symm.trans label)
    have same : z = v := by simpa [← eq] using hz
    exact same ▸ member

omit [Nonempty P] in
theorem sealed_arguments {F K : History P (signature V).EventType} {values : List V}
    (bound : ArgumentsIn K values) {r : P} {rs : List P} (member : r ∈ rs) :
    ArgumentsIn (sealed F.val.toList K r rs) values := by
  intro w hw E label z hz
  by_cases old : w ∈ K.val
  · exact bound w old E label z hz
  · have null := (sealed_new _ _ _ _ member hw old).2
    cases null.symm.trans label

theorem ordinary_initial
    (F Old : History P (signature V).EventType) (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (learners : Set V) (anchor : V) (tag : Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V)
    (inputsOld : ∀ w ∈ Old.val, ∀ v : V, w.event = .some ⟨.propose,[v]⟩ → v ∈ values)
    (rules : Rules F T κ B learners anchor tag Old) (seedInput : SeedInputs F)
    (Live : Set P) :
    ∃ Start : History P (signature V).EventType,
      Good F Old Start T κ B learners anchor tag Live values Start ∧
      (∀ w ∈ Old.val, w.place ∈ Live → w ∈ Start.val) ∧
      (∀ w ∈ Start.val, w ∉ Old.val → w.place ∈ Live) ∧
      (∀ w ∈ Start.val, w ∉ Old.val → ∀ v : V, w.event ≠ .some ⟨.propose,[v]⟩) ∧
      (∀ d ∈ Old.val, d ∈ F.val → ∀ a v : V,
        d.event = .some ⟨.deliverSlow,[a,v]⟩ → (∃ p, p ∈ Live) →
        PaddedEcho.Proposed Start.val v) ∧
      (ArgumentsIn Old values → ArgumentsIn Start values) := by
  classical
  by_cases inhabited : ∃ p, p ∈ Live
  · obtain ⟨r,hr⟩ := inhabited
    let rs := participants.filter (fun p => decide (p ∈ Live))
    have listed (p : P) : p ∈ rs ↔ p ∈ Live := by simp [rs,allP]
    have rmem := (listed r).mpr hr
    let Start := sealed F.val.toList Old r rs
    have sub : Old.val ⊆ Start.val := sealed_subset F.val.toList Old r rs
    have inputs : ∀ w ∈ Start.val, ∀ v : V,
        w.event = .some ⟨.propose,[v]⟩ → v ∈ values := by
      intro w hw v label
      by_cases old : w ∈ Old.val
      · exact inputsOld w old v label
      · have null := (sealed_new _ _ _ _ rmem hw old).2
        cases null.symm.trans label
    have good : Good F Old Start T κ B learners anchor tag Live values Start := by
      refine ⟨nullSeals_rules rules r rs rmem,fun _ h => h,fun _ h _ => h,
        fun _ h fresh => (fresh h).elim,?_,?_,?_,?_⟩
      · intro p
        exact (union_sealed_sequential rmem (fun _ h _ => h) p).trans
          (union_right_sub_sequential (fun _ h => h) p)
      · intro p hp
        exact sealed_has_deep_seals F.val.toList Old r rs p ((listed p).mpr hp)
      · exact inputs
      · intro w hw _ a v label
        by_cases old : w ∈ Old.val
        · exact old
        · have null := (sealed_new _ _ _ _ rmem hw old).2
          cases null.symm.trans label
    refine ⟨Start,good,fun w hw _ => sub w hw,?_,?_,?_,?_⟩
    · exact fun w hw old => (listed w.place).mp (sealed_new _ _ _ _ rmem hw old).1
    · intro w hw old v label
      have null := (sealed_new _ _ _ _ rmem hw old).2
      cases null.symm.trans label
    · intro d hd df a v label _
      obtain ⟨s,hs,proposal⟩ := seedInput d df a v label
      exact ⟨s,sub s (Old.time_subset hd s hs),proposal⟩
    · exact fun bound => sealed_arguments bound rmem
  · refine ⟨Old,?_,fun _ hw _ => hw,fun _ hw fresh => (fresh hw).elim,
      fun _ hw fresh => (fresh hw).elim,?_,fun h => h⟩
    · refine ⟨rules,fun _ h => h,fun _ h _ => h,fun _ h fresh => (fresh h).elim,
        union_right_sub_sequential (fun _ h => h),?_,inputsOld,
        fun _ h _ _ _ _ => h⟩
      intro p hp
      exact (inhabited ⟨p,hp⟩).elim
    · exact fun _ _ _ _ _ _ nonempty => (inhabited nonempty).elim

theorem hidden_initial
    (F Old : History P (signature V).EventType) (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (learners : Set V) (anchor : V) (tag : Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V)
    (inputsOld : ∀ w ∈ Old.val, ∀ v : V, w.event = .some ⟨.propose,[v]⟩ → v ∈ values)
    (rules : Rules F T κ B learners anchor tag Old) (seedInput : SeedInputs F)
    (Live : Set P) (Vis : Set (World P (signature V).EventType))
    (down : ∀ w ∈ Old.val, w ∈ Vis → ∀ u, u ≪ w → u ∈ Vis)
    (visible : ∀ w ∈ Old.val, w.place ∈ Live → w ∈ Vis) :
    ∃ Start : History P (signature V).EventType,
      Good F Old Start T κ B learners anchor tag Live values Start ∧
      (∀ w ∈ Old.val, w.place ∈ Live → w ∈ Start.val) ∧
      (∀ w ∈ Start.val, w ∉ Old.val → w.place ∈ Live) ∧
      (∀ w ∈ Start.val, w ∈ Old.val → w ∈ Vis) ∧
      (∀ d ∈ Old.val, d ∈ F.val → ∀ a v : V,
        d.event = .some ⟨.deliverSlow,[a,v]⟩ → (∃ p, p ∈ Live) →
        PaddedEcho.Proposed Start.val v) ∧
      (ArgumentsIn Old values → ArgumentsIn Start values) := by
  classical
  let K := filterHist Old (fun w => w ∈ Vis) down
  have ksub : K.val ⊆ Old.val := fun _ hw => (mem_filterHist.mp hw).1
  have kvis : ∀ w ∈ Old.val, w.place ∈ Live → w ∈ K.val :=
    fun w hw hp => mem_filterHist.mpr ⟨hw,visible w hw hp⟩
  have krules : Rules F T κ B learners anchor tag K :=
    fun w hw A label => rules w (ksub w hw) A label
  by_cases inhabited : ∃ p, p ∈ Live
  · obtain ⟨r,hr⟩ := inhabited
    let rs := participants.filter (fun p => decide (p ∈ Live))
    have listed (p : P) : p ∈ rs ↔ p ∈ Live := by simp [rs,allP]
    have rmem := (listed r).mpr hr
    let Inputs := addInputs K r values
    let Start := sealed F.val.toList Inputs r rs
    have inputSub : K.val ⊆ Inputs.val := addInputs_subset K r values
    have sub : Inputs.val ⊆ Start.val := sealed_subset F.val.toList Inputs r rs
    have oldAuthor : ∀ w ∈ Old.val, w.place = r → w ∈ K.val :=
      fun w hw hp => kvis w hw (hp ▸ hr)
    have startNew : ∀ w ∈ Start.val, w ∉ K.val → w.place ∈ Live := by
      intro w hw fresh
      by_cases inInputs : w ∈ Inputs.val
      · exact (addInputs_new K r values inInputs fresh).1 ▸ hr
      · exact (listed w.place).mp (sealed_new _ _ _ _ rmem hw inInputs).1
    have noSlowNew : ∀ w ∈ Start.val, ∀ a v : V,
        w.event = .some ⟨.deliverSlow,[a,v]⟩ → w ∈ K.val := by
      intro w hw a v label
      by_cases old : w ∈ K.val
      · exact old
      · by_cases inInputs : w ∈ Inputs.val
        · obtain ⟨_,u,_,proposal⟩ := addInputs_new K r values inInputs old
          cases proposal.symm.trans label
        · have null := (sealed_new _ _ _ _ rmem hw inInputs).2
          cases null.symm.trans label
    have inputs : ∀ w ∈ Start.val, ∀ v : V,
        w.event = .some ⟨.propose,[v]⟩ → v ∈ values := by
      intro w hw v label
      by_cases inInputs : w ∈ Inputs.val
      · by_cases inK : w ∈ K.val
        · exact inputsOld w (ksub w inK) v label
        · obtain ⟨_,u,member,proposal⟩ := addInputs_new K r values inInputs inK
          have same : u = v := by
            have hs := congrArg Signature.Event.args (MaybeEvent.some.inj (proposal.symm.trans label))
            simp at hs
            exact hs
          exact same ▸ member
      · have null := (sealed_new _ _ _ _ rmem hw inInputs).2
        cases null.symm.trans label
    have good : Good F Old Start T κ B learners anchor tag Live values Start := by
      refine ⟨nullSeals_rules (addInputs_rules krules r values) r rs rmem,
        fun _ h => h,fun _ h _ => h,fun _ h fresh => (fresh h).elim,?_,?_,
        inputs,?_⟩
      · intro p
        exact (union_sealed_sequential rmem
          (fun w hw hp => inputSub w (kvis w hw ((listed w.place).mp hp))) p).trans
          ((union_addInputs_sequential oldAuthor values p).trans (union_right_sub_sequential ksub p))
      · intro p hp
        exact sealed_has_deep_seals F.val.toList Inputs r rs p ((listed p).mpr hp)
      · exact fun w hw _ a v label => ksub w (noSlowNew w hw a v label)
    refine ⟨Start,good,fun w hw hp => sub w (inputSub w (kvis w hw hp)),?_,?_,?_,?_⟩
    · intro w hw fresh
      exact startNew w hw (fun wk => fresh (ksub w wk))
    · intro w hw old
      by_cases inK : w ∈ K.val
      · exact (mem_filterHist.mp inK).2
      · exact visible w old (startNew w hw inK)
    · intro d hd df a v label _
      obtain ⟨s,sd,sl⟩ := seedInput d df a v label
      have member := inputsOld s (Old.time_subset hd s sd) v sl
      obtain ⟨t,ht,tl⟩ := addInputs_proposed K r values member
      exact ⟨t,sub t ht,tl⟩
    · exact fun bound => sealed_arguments (addInputs_arguments (bound.sub ksub) r) rmem
  · refine ⟨K,?_,kvis,fun w hw fresh => (fresh (ksub w hw)).elim,
      fun _ hw _ => (mem_filterHist.mp hw).2,?_,fun bound => bound.sub ksub⟩
    · refine ⟨krules,fun _ h => h,fun _ h _ => h,fun _ h fresh => (fresh h).elim,
        union_right_sub_sequential ksub,?_,fun w hw => inputsOld w (ksub w hw),
        fun w hw _ _ _ _ => ksub w hw⟩
      intro p hp
      exact (inhabited ⟨p,hp⟩).elim
    · exact fun _ _ _ _ _ _ nonempty => (inhabited nonempty).elim

/-- info: 'ModalDistribution.LowerBound.SeedReady.Fast.ValuePool.Completion.hidden_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hidden_initial

end ModalDistribution.LowerBound.SeedReady.Fast.ValuePool.Completion
