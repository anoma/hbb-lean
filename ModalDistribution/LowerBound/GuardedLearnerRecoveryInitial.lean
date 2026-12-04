import ModalDistribution.LowerBound.GuardedLearnerRecoveryState
import ModalDistribution.LowerBound.SeedClassInitial

/-! # Initial and normalized prefixes for guarded recovery

Ordinary completion adds only nulls before recovery starts. Hidden completion
uses the prescribed hereditary visible cut and freely adds all listed
proposals. A selected live participant first supplies a null tuple, ensuring
a nonempty visible base even when the old visible history is empty.
-/

namespace ModalDistribution.LowerBound.GuardedLearnerRecovery.Completion

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append append_mem append_subset)
open FiniteFrontierExtension FiniteContinuationReachability
open SeedClass.Completion (addInputs addInputs_subset addInputs_new addInputs_proposed
  union_right_sub_sequential union_addInputs_sequential)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

abbrev Hist (P V : Type) := History P (signature V).EventType

omit [Nonempty P] in
theorem normalized_subset (A H : Hist P V) (live : List P) : H.val ⊆ (normalized A H live).val :=
  fun w hw => ObservationClosure.subset_twice _ live w ((rebase_members A H w).mpr hw)

omit [Nonempty P] in
theorem normalized_new {A H : Hist P V} {live : List P}
    {w : World P (signature V).EventType} (member : w ∈ (normalized A H live).val)
    (fresh : w ∉ H.val) : w.place ∈ live ∧ w.event = † :=
  ObservationClosure.twice_new member (fun old => fresh ((rebase_members A H w).mp old))

omit [Nonempty P] in
theorem normalized_atom_original {A H : Hist P V} {live : List P}
    {w : World P (signature V).EventType} {atom : (signature V).EventType}
    (member : w ∈ (normalized A H live).val) (label : w.event = .some atom) : w ∈ H.val :=
  (rebase_members A H w).mp (ObservationClosure.twice_atom_original member label)

theorem normalized_rules {cfg : Config P V} {A H : Hist P V} (live : List P)
    (rules : Rules cfg H) : Rules cfg (normalized A H live) :=
  fun w hw atom label => rules w (normalized_atom_original hw label) atom label

omit [Nonempty P] in
theorem union_normalized_sequential {A Old H : Hist P V} {live : List P}
    (visible : ∀ w ∈ Old.val, w.place ∈ live → w ∈ H.val) (p : P) :
    isSequential p (unionHist Old (normalized A H live)).val ↔
      isSequential p (unionHist Old H).val := by
  apply (HiddenObservation.union_twice_sequential_iff
    (fun w hw author => (rebase_members A H w).mpr (visible w hw author))).trans
  have members : ∀ w, w ∈ (unionHist Old (rebase A H)).val ↔ w ∈ (unionHist Old H).val := by
    intro w
    rw [mem_unionHist,mem_unionHist,rebase_members]
  exact ⟨fun seq => isSequential_of_events_in (fun w hw _ => (members w).mpr hw) seq,
    fun seq => isSequential_of_events_in (fun w hw _ => (members w).mp hw) seq⟩

theorem rules_initial {cfg : Config P V} {A H : Hist P V}
    (anchors : Anchors cfg A) (rules : Rules cfg H) : InitialAnchors A emptyHist H := by
  refine ⟨fun w impossible => (mem_emptyHist w impossible).elim,?_⟩
  intro w hw _
  by_cases nonempty : ∃ u, u ∈ w.time
  · exact Or.inr nonempty
  · have empty : w.time = PreHistory.empty := by
      cases time : w.time with
      | mk xs =>
        have nil : xs = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro u hu
          exact nonempty ⟨u,by rw [time]; exact hu⟩
        rw [nil]
        rfl
    apply Or.inl
    cases label : w.event with
    | none =>
      have equal : w = (w.place,†,PreHistory.empty) := by
        rcases w with ⟨p,event,past⟩
        change event = † at label
        change past = PreHistory.empty at empty
        simp only [World.place,label,empty]
      rw [equal]
      exact anchors.2.1 _
    | some atom =>
      cases rules w hw atom label with
      | seed old => exact anchors.1 w old
      | proposal v proposal =>
        have equal : w = (w.place,.some ⟨.propose,[v]⟩,PreHistory.empty) := by
          rcases w with ⟨p,event,past⟩
          change event = .some ⟨.propose,[v]⟩ at proposal
          change past = PreHistory.empty at empty
          simp only [World.place,proposal,empty]
        rw [equal]
        exact anchors.2.2 _ _
      | late _ _ _ present _ => exact (nonempty present).elim

theorem normalize_good {cfg : Config P V} {A Old Start G : Hist P V} {live : List P}
    (good : Good cfg A Old Start live G) (nonempty : ∃ w, w ∈ G.val)
    (visible : ∀ w ∈ Old.val, w.place ∈ live → w ∈ Start.val) :
    Good cfg A Old Start live (normalized A G live) := by
  refine ⟨normalized_rules live good.rules,
    fun w hw => normalized_subset A G live w (good.subset w hw),?_,?_,?_,?_,?_⟩
  · intro w hw old
    by_cases prior : w ∈ G.val
    · exact good.oldVisible w prior old
    · exact visible w old (normalized_new hw prior).1
  · intro w hw fresh
    by_cases prior : w ∈ G.val
    · exact good.newOnly w prior fresh
    · have info := normalized_new hw prior
      exact ⟨info.1,fun _ label => by cases info.2.symm.trans label⟩
  · intro p
    exact (union_normalized_sequential (fun w hw author => good.subset w (visible w hw author)) p).trans
      (good.sequential p)
  · exact FiniteContinuationRepresentatives.normalized_initial good.initial nonempty live
  · intro w hw seed a v label
    exact good.early w (normalized_atom_original hw label) seed a v label

theorem append_null_rules {cfg : Config P V} {H : Hist P V}
    (rules : Rules cfg H) (p : P) : Rules cfg (append H p †) := by
  intro w hw atom label
  rcases mem_append.mp hw with rfl | old
  · cases label
  · exact rules w old atom label

theorem addInputs_rules {cfg : Config P V} {H : Hist P V}
    (rules : Rules cfg H) (p : P) (values : List V) : Rules cfg (addInputs H p values) := by
  intro w hw atom label
  by_cases old : w ∈ H.val
  · exact rules w old atom label
  · obtain ⟨_,v,_,proposal⟩ := addInputs_new H p values hw old
    exact .proposal v proposal

theorem ordinary_initial (cfg : Config P V) (A Old : Hist P V)
    (anchors : Anchors cfg A) (rules : Rules cfg Old) (live : List P) :
    ∃ Start : Hist P V, Good cfg A Old Start live Start ∧
      Old.val ⊆ Start.val ∧
      (∀ w ∈ Start.val, w ∉ Old.val → w.place ∈ live) ∧
      (∀ w ∈ Start.val, w ∉ Old.val → ∀ v : V, w.event ≠ .some ⟨.propose,[v]⟩) ∧
      ((∃ p, p ∈ live) → ∃ w, w ∈ Start.val) := by
  classical
  by_cases inhabited : ∃ p, p ∈ live
  · obtain ⟨r,hr⟩ := inhabited
    let Start := append Old r †
    have rulesStart : Rules cfg Start := append_null_rules rules r
    have subset : Old.val ⊆ Start.val := append_subset Old r †
    refine ⟨Start,⟨rulesStart,fun _ hw => hw,fun _ hw _ => hw,
      fun _ hw absent => (absent hw).elim,?_,rules_initial anchors rulesStart,?_⟩,
      subset,?_,?_,fun _ => ⟨(r,†,Old.val),append_mem ..⟩⟩
    · intro p
      exact (HiddenObservation.union_append_sequential_iff (fun _ hw _ => hw)).trans
        (union_right_sub_sequential (fun _ hw => hw) p)
    · intro w hw _ _ _ label
      rcases mem_append.mp hw with rfl | old
      · cases label
      · exact old
    · intro w hw fresh
      have equal := (mem_append.mp hw).resolve_right fresh
      exact equal ▸ hr
    · intro w hw fresh _ label
      have equal := (mem_append.mp hw).resolve_right fresh
      rw [equal] at label
      cases label
  · exact ⟨Old,⟨rules,fun _ hw => hw,fun _ hw _ => hw,
      fun _ hw absent => (absent hw).elim,union_right_sub_sequential (fun _ hw => hw),
      rules_initial anchors rules,fun _ hw _ _ _ _ => hw⟩,
      fun _ hw => hw,fun _ hw absent => (absent hw).elim,
      fun _ hw absent => (absent hw).elim,fun existsLive => (inhabited existsLive).elim⟩

theorem hidden_initial (cfg : Config P V) (A Old : Hist P V)
    (anchors : Anchors cfg A) (rules : Rules cfg Old) (live : List P)
    (values : List V) (allV : ∀ v, v ∈ values)
    (Vis : Set (World P (signature V).EventType))
    (down : ∀ w ∈ Old.val, w ∈ Vis → ∀ u, u ≪ w → u ∈ Vis)
    (visible : ∀ w ∈ Old.val, w.place ∈ live → w ∈ Vis) :
    ∃ Start : Hist P V, Good cfg A Old Start live Start ∧
      (∀ w ∈ Old.val, w.place ∈ live → w ∈ Start.val) ∧
      (∀ w ∈ Start.val, w ∉ Old.val → w.place ∈ live) ∧
      (∀ w ∈ Start.val, w ∈ Old.val → w ∈ Vis) ∧
      ((∃ p, p ∈ live) → ∃ w, w ∈ Start.val) ∧
      (∀ v : V, (∃ p, p ∈ live) → PaddedEcho.Proposed Start.val v) := by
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
    · intro v _
      exact addInputs_proposed Base r values (allV v)
  · refine ⟨K,⟨rulesK,fun _ hw => hw,fun _ hw _ => hw,
      fun _ hw absent => (absent hw).elim,union_right_sub_sequential ksub,
      rules_initial anchors rulesK,fun w hw _ _ _ _ => ksub w hw⟩,
      own,fun w hw absent => (absent (ksub w hw)).elim,
      fun _ hw _ => (mem_filterHist.mp hw).2,
      fun existsLive => (inhabited existsLive).elim,?_⟩
    exact fun _ existsLive => (inhabited existsLive).elim

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerRecovery.Completion.normalize_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalize_good

end ModalDistribution.LowerBound.GuardedLearnerRecovery.Completion
