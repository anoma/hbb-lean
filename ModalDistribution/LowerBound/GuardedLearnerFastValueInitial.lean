import ModalDistribution.LowerBound.GuardedLearnerFastValueTerminal

/-! # Hiding initialization for a finite requested payload list

Only the supplied finite list is freely proposed.  In the completion wrapper
this list is extracted from the old finite history, not from the value type.
-/

namespace ModalDistribution.LowerBound.GuardedLearnerFast.ValuePool.Completion

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append append_mem append_subset)
open FiniteFrontierExtension FiniteContinuationReachability
open GuardedLearnerFast.Completion
open SeedClass.Completion (addInputs addInputs_subset addInputs_new addInputs_proposed
  union_right_sub_sequential union_addInputs_sequential)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

theorem hidden_initial (cfg : Config P V) (A Old : Hist P V)
    (anchors : Anchors cfg A) (rules : Rules cfg Old) (live : List P)
    (values : List V)
    (Vis : Set (World P (signature V).EventType))
    (down : ∀ w ∈ Old.val, w ∈ Vis → ∀ u, u ≪ w → u ∈ Vis)
    (visible : ∀ w ∈ Old.val, w.place ∈ live → w ∈ Vis) :
    ∃ Start : Hist P V, Good cfg A Old Start live Start ∧
      (∀ w ∈ Old.val, w.place ∈ live → w ∈ Start.val) ∧
      (∀ w ∈ Start.val, w ∉ Old.val → w.place ∈ live) ∧
      (∀ w ∈ Start.val, w ∈ Old.val → w ∈ Vis) ∧
      ((∃ p, p ∈ live) → ∃ w, w ∈ Start.val) ∧
      (∀ v ∈ values, (∃ p, p ∈ live) → PaddedEcho.Proposed Start.val v) := by
  classical
  let K := filterHist Old (fun w => w ∈ Vis) down
  have ksub : K.val ⊆ Old.val := fun _ hw => (mem_filterHist.mp hw).1
  have own : ∀ w ∈ Old.val, w.place ∈ live → w ∈ K.val :=
    fun w hw author => mem_filterHist.mpr ⟨hw,visible w hw author⟩
  have rulesK : Rules cfg K := rules_sub rules ksub
  by_cases inhabited : ∃ p, p ∈ live
  · obtain ⟨r,hr⟩ := inhabited
    let Base := append K r †
    let Start := addInputs Base r values
    have kBase : K.val ⊆ Base.val := append_subset K r †
    have baseStart : Base.val ⊆ Start.val := addInputs_subset Base r values
    have kStart : K.val ⊆ Start.val := fun w hw => baseStart w (kBase w hw)
    have rulesStart : Rules cfg Start := addInputs_rules (append_null_rules rulesK r) r values
    have newAuthor : ∀ w ∈ Start.val, w ∉ K.val → w.place = r := by
      intro w hw absent
      by_cases base : w ∈ Base.val
      · have equal := (mem_append.mp base).resolve_right absent
        exact congrArg World.place equal
      · exact (addInputs_new Base r values hw base).1
    have slowOld : ∀ w ∈ Start.val, ∀ a v : V,
        w.event = .some ⟨.deliverSlow,[a,v]⟩ → w ∈ K.val := by
      intro w hw a v label
      by_cases base : w ∈ Base.val
      · rcases mem_append.mp base with rfl | old
        · cases label
        · exact old
      · obtain ⟨_,u,_,proposal⟩ := addInputs_new Base r values hw base
        cases proposal.symm.trans label
    have good : Good cfg A Old Start live Start := by
      refine ⟨rulesStart,fun _ hw => hw,fun _ hw _ => hw,
        fun _ hw absent => (absent hw).elim,?_,rules_initial anchors rulesStart,?_⟩
      · intro p
        exact (union_addInputs_sequential
          (fun w hw author => kBase w (own w hw (author ▸ hr))) values p).trans
          ((HiddenObservation.union_append_sequential_iff
            (fun w hw author => own w hw (author ▸ hr))).trans (union_right_sub_sequential ksub p))
      · intro w hw _ a v label
        exact ksub w (slowOld w hw a v label)
    refine ⟨Start,good,fun w hw author => kStart w (own w hw author),?_,?_,?_,?_⟩
    · intro w hw fresh
      exact (newAuthor w hw (fun old => fresh (ksub w old))) ▸ hr
    · intro w hw old
      by_cases prior : w ∈ K.val
      · exact (mem_filterHist.mp prior).2
      · exact visible w old ((newAuthor w hw prior) ▸ hr)
    · intro _
      exact ⟨(r,†,K.val),baseStart _ (append_mem K r †)⟩
    · intro v listed _
      exact addInputs_proposed Base r values listed
  · refine ⟨K,⟨rulesK,fun _ hw => hw,fun _ hw _ => hw,
      fun _ hw absent => (absent hw).elim,union_right_sub_sequential ksub,
      rules_initial anchors rulesK,fun w hw _ _ _ _ => ksub w hw⟩,
      own,fun w hw absent => (absent (ksub w hw)).elim,
      fun _ hw _ => (mem_filterHist.mp hw).2,
      fun existsLive => (inhabited existsLive).elim,?_⟩
    exact fun _ _ existsLive => (inhabited existsLive).elim

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerFast.ValuePool.Completion.hidden_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hidden_initial

end ModalDistribution.LowerBound.GuardedLearnerFast.ValuePool.Completion
