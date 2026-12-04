import ModalDistribution.LowerBound.SeedReadyFastSaturation

/-! # Starting histories for ordinary and hiding seed-ready completions

Ordinary completion only adds null seals. Hiding completion first restricts
the old history to the prescribed visible hereditary subset. When a live
participant exists, it then freely proposes each listed value and adds null
seals. Both constructions preserve the exact sequential profile after the
hidden old history is retained.
-/

namespace ModalDistribution.LowerBound.SeedReady.Fast.Completion

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append append_mem append_subset)
open ExposureSeedExtension
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

abbrev W (P V : Type) := World P (signature V).EventType
abbrev H (P V : Type) := History P (signature V).EventType

def addInputs (H₀ : H P V) (p : P) : List V → H P V
  | [] => H₀
  | v :: vs => append (addInputs H₀ p vs) p (.some ⟨.propose,[v]⟩)

omit [Nonempty P] in
theorem addInputs_subset (H₀ : H P V) (p : P) (values : List V) :
    H₀.val ⊆ (addInputs H₀ p values).val := by
  induction values with
  | nil => exact fun _ h => h
  | cons v vs ih => exact fun w hw => append_subset _ _ _ w (ih w hw)

omit [Nonempty P] in
theorem addInputs_new (H₀ : H P V) (p : P) (values : List V) {w : W P V}
    (member : w ∈ (addInputs H₀ p values).val) (fresh : w ∉ H₀.val) :
    w.place = p ∧ ∃ v ∈ values, w.event = .some ⟨.propose,[v]⟩ := by
  induction values with
  | nil => exact (fresh member).elim
  | cons v vs ih =>
    rcases mem_append.mp member with rfl | prior
    · exact ⟨rfl,v,List.mem_cons_self ..,rfl⟩
    · obtain ⟨author,u,hu,label⟩ := ih prior
      exact ⟨author,u,List.mem_cons_of_mem _ hu,label⟩

omit [Nonempty P] in
theorem addInputs_proposed (H₀ : H P V) (p : P) (values : List V)
    {v : V} (member : v ∈ values) : PaddedEcho.Proposed (addInputs H₀ p values).val v := by
  induction values with
  | nil => cases member
  | cons u us ih =>
    rcases List.mem_cons.mp member with rfl | prior
    · exact ⟨_,append_mem ..,rfl⟩
    · obtain ⟨s,hs,label⟩ := ih prior
      exact ⟨s,append_subset _ _ _ s hs,label⟩

theorem addInputs_rules
    {F H₀ : H P V} {T : Topology (signature V) P} {κ : Correlation (signature V) P}
    {B : V → Nat} {learners : Set V} {anchor : V} {tag : Nat}
    (rules : Rules F T κ B learners anchor tag H₀) (p : P) (values : List V) :
    Rules F T κ B learners anchor tag (addInputs H₀ p values) := by
  intro w hw A label
  by_cases old : w ∈ H₀.val
  · exact rules w old A label
  · obtain ⟨_,v,_,proposal⟩ := addInputs_new H₀ p values hw old
    exact .proposal v proposal

theorem nullSeals_rules
    {F H₀ : H P V} {T : Topology (signature V) P} {κ : Correlation (signature V) P}
    {B : V → Nat} {learners : Set V} {anchor : V} {tag : Nat}
    (rules : Rules F T κ B learners anchor tag H₀)
    (p : P) (participants : List P) (member : p ∈ participants) :
    Rules F T κ B learners anchor tag (sealed F.val.toList H₀ p participants) := by
  intro w hw A label
  by_cases old : w ∈ H₀.val
  · exact rules w old A label
  · have null := (sealed_new _ _ _ _ member hw old).2
    cases null.symm.trans label

omit [Nonempty P] in
theorem union_right_sub_sequential {Old K : H P V} (sub : K.val ⊆ Old.val) (p : P) :
    isSequential p (unionHist Old K).val ↔ isSequential p Old.val := by
  constructor
  · exact fun seq => isSequential_of_events_in
      (fun _ hw _ => mem_unionHist.mpr (Or.inl hw)) seq
  · intro seq
    apply isSequential_of_events_in (H' := Old.val) _ seq
    intro w hw _
    exact (mem_unionHist.mp hw).elim id (sub w)

omit [Nonempty P] in
theorem union_nullPad_sequential {Old K : H P V} {r : P}
    (visible : ∀ w ∈ Old.val, w.place = r → w ∈ K.val) (n : Nat) (p : P) :
    isSequential p (unionHist Old (nullPad K r n)).val ↔
      isSequential p (unionHist Old K).val := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    exact (HiddenObservation.union_append_sequential_iff
      (fun w hw hp => nullPad_subset K r n w (visible w hw hp))).trans ih

omit [Nonempty P] in
theorem union_sealed_sequential {F Old K : H P V} {r : P} {rs : List P}
    (hr : r ∈ rs) (visible : ∀ w ∈ Old.val, w.place ∈ rs → w ∈ K.val) (p : P) :
    isSequential p (unionHist Old (sealed F.val.toList K r rs)).val ↔
      isSequential p (unionHist Old K).val :=
  (HiddenObservation.union_layer_sequential_iff
    (fun w hw hp => nullPad_subset K r _ w (visible w hw hp))).trans
    (union_nullPad_sequential (fun w hw hp => visible w hw (hp ▸ hr)) _ p)

omit [Nonempty P] in
theorem union_addInputs_sequential {Old K : H P V} {r : P}
    (visible : ∀ w ∈ Old.val, w.place = r → w ∈ K.val)
    (values : List V) (p : P) :
    isSequential p (unionHist Old (addInputs K r values)).val ↔
      isSequential p (unionHist Old K).val := by
  induction values with
  | nil => exact Iff.rfl
  | cons v vs ih =>
    exact (HiddenObservation.union_append_sequential_iff
      (fun w hw hp => addInputs_subset K r vs w (visible w hw hp))).trans ih

/-- The seed's own causal past witnesses its delivered input. -/
def SeedInputs (F : H P V) : Prop :=
  ∀ d ∈ F.val, ∀ a v : V, d.event = .some ⟨.deliverSlow,[a,v]⟩ →
    PaddedEcho.Proposed d.time v

theorem ordinary_initial
    (F Old : H P V) (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (learners : Set V) (anchor : V) (tag : Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (rules : Rules F T κ B learners anchor tag Old) (seedInput : SeedInputs F)
    (Live : Set P) :
    ∃ Start : H P V,
      Good F Old Start T κ B learners anchor tag Live values Start ∧
      (∀ w ∈ Old.val, w.place ∈ Live → w ∈ Start.val) ∧
      (∀ w ∈ Start.val, w ∉ Old.val → w.place ∈ Live) ∧
      (∀ w ∈ Start.val, w ∉ Old.val → ∀ v : V, w.event ≠ .some ⟨.propose,[v]⟩) ∧
      (∀ d ∈ Old.val, d ∈ F.val → ∀ a v : V,
        d.event = .some ⟨.deliverSlow,[a,v]⟩ → (∃ p, p ∈ Live) →
        PaddedEcho.Proposed Start.val v) := by
  classical
  by_cases inhabited : ∃ p, p ∈ Live
  · obtain ⟨r,hr⟩ := inhabited
    let rs := participants.filter (fun p => decide (p ∈ Live))
    have listed (p : P) : p ∈ rs ↔ p ∈ Live := by simp [rs,allP]
    have rmem := (listed r).mpr hr
    let Start := sealed F.val.toList Old r rs
    have sub : Old.val ⊆ Start.val := sealed_subset F.val.toList Old r rs
    have good : Good F Old Start T κ B learners anchor tag Live values Start := by
      refine ⟨nullSeals_rules rules r rs rmem,fun _ h => h,fun _ h _ => h,
        fun _ h fresh => (fresh h).elim,?_,?_,?_,?_⟩
      · intro p
        exact (union_sealed_sequential rmem (fun _ h _ => h) p).trans
          (union_right_sub_sequential (fun _ h => h) p)
      · intro p hp
        exact sealed_has_deep_seals F.val.toList Old r rs p ((listed p).mpr hp)
      · exact fun _ _ v _ => allV v
      · intro w hw _ a v label
        by_cases old : w ∈ Old.val
        · exact old
        · have null := (sealed_new _ _ _ _ rmem hw old).2
          cases null.symm.trans label
    refine ⟨Start,good,fun w hw _ => sub w hw,?_,?_,?_⟩
    · exact fun w hw old => (listed w.place).mp (sealed_new _ _ _ _ rmem hw old).1
    · intro w hw old v label
      have null := (sealed_new _ _ _ _ rmem hw old).2
      cases null.symm.trans label
    · intro d hd df a v label _
      obtain ⟨s,hs,proposal⟩ := seedInput d df a v label
      exact ⟨s,sub s (Old.time_subset hd s hs),proposal⟩
  · refine ⟨Old,?_,fun _ hw _ => hw,fun _ hw fresh => (fresh hw).elim,
      fun _ hw fresh => (fresh hw).elim,?_⟩
    · refine ⟨rules,fun _ h => h,fun _ h _ => h,fun _ h fresh => (fresh h).elim,
        union_right_sub_sequential (fun _ h => h),?_,fun _ _ v _ => allV v,
        fun _ h _ _ _ _ => h⟩
      intro p hp
      exact (inhabited ⟨p,hp⟩).elim
    · exact fun _ _ _ _ _ _ nonempty => (inhabited nonempty).elim

theorem hidden_initial
    (F Old : H P V) (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (learners : Set V) (anchor : V) (tag : Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (rules : Rules F T κ B learners anchor tag Old)
    (Live : Set P) (Vis : Set (W P V))
    (down : ∀ w ∈ Old.val, w ∈ Vis → ∀ u, u ≪ w → u ∈ Vis)
    (visible : ∀ w ∈ Old.val, w.place ∈ Live → w ∈ Vis) :
    ∃ Start : H P V,
      Good F Old Start T κ B learners anchor tag Live values Start ∧
      (∀ w ∈ Old.val, w.place ∈ Live → w ∈ Start.val) ∧
      (∀ w ∈ Start.val, w ∉ Old.val → w.place ∈ Live) ∧
      (∀ w ∈ Start.val, w ∈ Old.val → w ∈ Vis) ∧
      (∀ d ∈ Old.val, d ∈ F.val → ∀ a v : V,
        d.event = .some ⟨.deliverSlow,[a,v]⟩ → (∃ p, p ∈ Live) →
        PaddedEcho.Proposed Start.val v) := by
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
    have good : Good F Old Start T κ B learners anchor tag Live values Start := by
      refine ⟨nullSeals_rules (addInputs_rules krules r values) r rs rmem,
        fun _ h => h,fun _ h _ => h,fun _ h fresh => (fresh h).elim,?_,?_,
        fun _ _ v _ => allV v,?_⟩
      · intro p
        exact (union_sealed_sequential rmem
          (fun w hw hp => inputSub w (kvis w hw ((listed w.place).mp hp))) p).trans
          ((union_addInputs_sequential oldAuthor values p).trans (union_right_sub_sequential ksub p))
      · intro p hp
        exact sealed_has_deep_seals F.val.toList Inputs r rs p ((listed p).mpr hp)
      · exact fun w hw _ a v label => ksub w (noSlowNew w hw a v label)
    refine ⟨Start,good,fun w hw hp => sub w (inputSub w (kvis w hw hp)),?_,?_,?_⟩
    · intro w hw fresh
      exact startNew w hw (fun wk => fresh (ksub w wk))
    · intro w hw old
      by_cases inK : w ∈ K.val
      · exact (mem_filterHist.mp inK).2
      · exact visible w old (startNew w hw inK)
    · intro _ _ _ _ v _ _
      obtain ⟨s,hs,label⟩ := addInputs_proposed K r values (allV v)
      exact ⟨s,sub s hs,label⟩
  · refine ⟨K,?_,kvis,fun w hw fresh => (fresh (ksub w hw)).elim,
      fun _ hw _ => (mem_filterHist.mp hw).2,?_⟩
    · refine ⟨krules,fun _ h => h,fun _ h _ => h,fun _ h fresh => (fresh h).elim,
        union_right_sub_sequential ksub,?_,fun _ _ v _ => allV v,
        fun w hw _ _ _ _ => ksub w hw⟩
      intro p hp
      exact (inhabited ⟨p,hp⟩).elim
    · exact fun _ _ _ _ _ _ nonempty => (inhabited nonempty).elim

end ModalDistribution.LowerBound.SeedReady.Fast.Completion
