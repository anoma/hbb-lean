import ModalDistribution.LowerBound.ContinuationKernel.ExposureContinuationCascade

/-! # Hidden seed decisions force normalized support

A hidden completion is projected to its visible old tuples and its new
live-authored tuples. This projected execution has the original environment
by exposure stability. Its final null layer has the canonical two-layer
state of the visible prefix, while retaining the forced target delivery.
-/

namespace ModalDistribution.LowerBound.ExposureContinuationSupport

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open FiniteFrontierExtension ExposureSeedProjection
open ObservationClosure (tick layer twice)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

theorem hidden_supported_after_first
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (learners : Set V) (correct : HBB4.Local.CorrectOn Proto learners)
    (hide : Proto.HidingCompletion) (environment : Proto.env = Environment B T κ 0)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (A G C : Hist P V) (ps : List P)
    (permissions : SeedPermissions Proto T κ A)
    (fresh : ∀ p ∈ ps, tick G p ∉ A.val)
    (source : PaddedEcho.run T κ ∅ (layer G ps) ∈ Proto.executions)
    (within : C.val ⊆ A.val)
    (valid : Environment B T κ 0 (PaddedEcho.run T κ ∅ (unionHist (layer G ps) C)))
    (sequential : ∀ p ∈ ps, isSequential p (unionHist (layer G ps) C).val)
    (visible : ∀ w ∈ C.val, w.place ∈ ps → w ∈ (layer G ps).val)
    {a b v : V} (member : b ∈ learners)
    (edge : ∀ p, κ p (unionHist (layer G ps) C).val a b)
    (quorum : ∃ Q ∈ (T b).quorums, ∀ p ∈ Q, p ∈ ps)
    (decision : ∃ d ∈ C.val, d.event = .some ⟨.deliverSlow,[a,v]⟩) :
    Supported Proto A T κ B (twice G ps) b v := by
  classical
  let S := layer G ps
  let M := PaddedEcho.run T κ ∅ (unionHist S C)
  have extension : NullExtension A S M.history := by
    refine ⟨fun w hw => mem_unionHist.mpr (Or.inl hw),?_⟩
    intro w hw absent
    exact Or.inl (within w ((mem_unionHist.mp hw).resolve_left absent))
  have runM : M ∈ Proto.executions :=
    null_extension_execution Proto T κ A permissions source extension
  have visibleAll : ∀ w ∈ M.history.val, w.place ∈ ps → w ∈ S.val := by
    intro w hw live
    exact (mem_unionHist.mp hw).elim id (fun early => visible w early live)
  obtain ⟨N,runN,fairN,envN,topology,correlation,marks,sub,control⟩ :=
    hide M runM (environment.symm ▸ valid) (fun p => p ∈ ps) (fun w => w ∈ S.val)
      sequential (fun w _ hw u hu => S.time_subset hw u hu) visibleAll
  have validN : Environment B T κ 0 N := environment ▸ envN
  have seqN (p : P) (live : p ∈ ps) : isSequential p N.history.val :=
    Proto.fair_sequential N fairN p ((marks p N.history.val).mpr live)
  have profiles (p : P) : isSequential p M.history.val ↔ isSequential p N.history.val :=
    OrdinaryCompletionProfiles.sequential_iff sub (fun w hw fresh => (control w hw fresh).1) seqN p
  have edgeN : ∀ p, Correlated N (symbols 0).correlationSymb (finalWorld N p) a b := by
    intro p
    change corrOf (symbols 0).toBase N p N.history.val a b
    rw [validN.2.2,← exposure p M.history.val N.history.val profiles]
    exact edge p
  obtain ⟨Q,hQ,qLive⟩ := quorum
  have liveQuorum : ∃ Q ∈ (N.learner b).quorums,
      ∀ p ∈ Q, IsLive (symbols 0).toBase N p N.history.val := by
    exact ⟨Q,validN.2.1.symm ▸ hQ,fun p hp => (marks p N.history.val).mpr (qLive p hp)⟩
  have sourceN : Occurs N ((symbols 0).toBase.deliver a v) := by
    obtain ⟨d,hd,label⟩ := decision
    have dn : d ∈ N.history.val := sub d (mem_unionHist.mpr (Or.inr hd))
    exact ⟨d,dn,ofEvent_iff.mpr ⟨label,dn⟩⟩
  obtain ⟨p,hp,_⟩ := (T b).pairwiseInter hQ hQ
  obtain ⟨out,hout,author,label⟩ :=
    correct.2.2 N runN envN fairN a b v member edgeN liveQuorum sourceN p
      ((marks p N.history.val).mpr (qLive p hp))
  let retain (w : World P (signature V).EventType) := w ∈ S.val ∨ w ∉ M.history.val
  have down : ∀ w ∈ N.history.val, retain w → ∀ u ∈ w.time, retain u := by
    intro w hw kept u before
    rcases kept with old | fresh
    · exact Or.inl (S.time_subset old u before)
    · by_cases oldU : u ∈ M.history.val
      · exact Or.inl ((control w hw fresh).2 u before oldU)
      · exact Or.inr oldU
  let J := filterHist N.history retain down
  have jN : J.val ⊆ N.history.val := fun _ hw => (mem_filterHist.mp hw).1
  have sJ : S.val ⊆ J.val := by
    intro w hw
    exact mem_filterHist.mpr ⟨sub w (mem_unionHist.mpr (Or.inl hw)),Or.inl hw⟩
  have newJ : ∀ w ∈ J.val, w ∉ S.val → w.place ∈ ps := by
    intro w hw absent
    obtain ⟨member,kept⟩ := mem_filterHist.mp hw
    exact (control w member (kept.resolve_left absent)).1
  have seqJ : ∀ p ∈ ps, isSequential p J.val :=
    fun p live => isSequential_of_events_in (fun w hw _ => jN w hw) (seqN p live)
  have outJ : out ∈ J.val := by
    apply mem_filterHist.mpr
    refine ⟨hout,?_⟩
    by_cases old : out ∈ M.history.val
    · exact Or.inl (visibleAll out old (author ▸ qLive p hp))
    · exact Or.inr old
  have runJ : PaddedEcho.run T κ ∅ J ∈ Proto.executions := by
    apply Proto.local_closure
    intro w hw _ _
    exact ⟨N,runN,validN.2.1,validN.2.2.trans (PaddedEcho.run_corr ..).symm,jN w hw⟩
  let L := layer J ps
  have validL : Environment B T κ 0 (PaddedEcho.run T κ ∅ L) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable validN rfl
      (PaddedEcho.run_corr ..) (fun p seq => ObservationClosure.sequential_layer
        (isSequential_of_events_in (fun w hw _ => jN w hw) seq))
  have finalExtension : NullExtension A J L := layer_null_extension A J ps
  refine ⟨L,normalize_continuation fresh sJ newJ seqJ,
    null_extension_execution Proto T κ A permissions runJ finalExtension,validL,?_⟩
  have outL := finalExtension.1 out outJ
  exact ⟨out,outL,ofEvent_iff.mpr ⟨(ofEvent_iff.mp label).1,outL⟩⟩

omit [Nonempty P] in
private theorem union_sequential_comm (H C : Hist P V) (p : P) :
    isSequential p (unionHist H C).val ↔ isSequential p (unionHist C H).val := by
  have members : ∀ w, w ∈ (unionHist H C).val ↔ w ∈ (unionHist C H).val := by
    intro w
    rw [mem_unionHist,mem_unionHist]
    exact or_comm
  exact ⟨fun seq => isSequential_of_events_in (fun w hw _ => (members w).mpr hw) seq,
    fun seq => isSequential_of_events_in (fun w hw _ => (members w).mp hw) seq⟩

omit [Nonempty P] in
theorem visible_layer_profile {G C : Hist P V} {ps : List P}
    (visible : ∀ w ∈ C.val, w.place ∈ ps → w ∈ G.val) (p : P) :
    isSequential p (unionHist (layer G ps) C).val ↔ isSequential p (unionHist G C).val :=
  (union_sequential_comm (layer G ps) C p).trans
    ((HiddenObservation.union_layer_sequential_iff visible).trans (union_sequential_comm C G p))

/-- A raw visible seed-Cascade obligation can be normalized without changing
its hidden graft profile or its original correlation edge. -/
theorem hidden_supported
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (learners : Set V) (correct : HBB4.Local.CorrectOn Proto learners)
    (hide : Proto.HidingCompletion) (environment : Proto.env = Environment B T κ 0)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (A H C : Hist P V) (ps : List P)
    (permissions : SeedPermissions Proto T κ A)
    (source : PaddedEcho.run T κ ∅ H ∈ Proto.executions)
    (nonempty : ∃ w, w ∈ H.val) (within : C.val ⊆ A.val)
    (valid : Environment B T κ 0 (PaddedEcho.run T κ ∅ (unionHist H C)))
    (sequential : ∀ p ∈ ps, isSequential p (unionHist H C).val)
    (visible : ∀ w ∈ C.val, w.place ∈ ps → w ∈ H.val)
    {a b v : V} (member : b ∈ learners)
    (edge : ∀ p, κ p (unionHist H C).val a b)
    (quorum : ∃ Q ∈ (T b).quorums, ∀ p ∈ Q, p ∈ ps)
    (decision : ∃ d ∈ C.val, d.event = .some ⟨.deliverSlow,[a,v]⟩) :
    Supported Proto A T κ B (normalized A H ps) b v := by
  let G := rebase A H
  have matching : SameState A H G := SameState.of_members A H G
    (fun w => (rebase_members A H w).symm)
  have visibleG : ∀ w ∈ C.val, w.place ∈ ps → w ∈ G.val :=
    fun w hw live => (rebase_members A H w).mpr (visible w hw live)
  have profiles (p : P) : isSequential p (unionHist H C).val ↔
      isSequential p (unionHist (layer G ps) C).val :=
    (FiniteSeedSummary.sequential_union_iff matching.summary within p).trans
      (visible_layer_profile visibleG p).symm
  have valid' : Environment B T κ 0 (PaddedEcho.run T κ ∅ (unionHist (layer G ps) C)) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid rfl
      (PaddedEcho.run_corr ..) (fun p => (profiles p).mp)
  apply hidden_supported_after_first Proto T κ B learners correct hide environment exposure stable
    A G C ps permissions (fun p _ => rebase_fresh A H nonempty p)
    (null_extension_execution Proto T κ A permissions source (rebase_null_extension A H ps))
    within valid' (fun p live => (profiles p).mp (sequential p live))
    (fun w hw live => ObservationClosure.subset_layer G ps w (visibleG w hw live)) member
  · intro p
    rw [← exposure p (unionHist H C).val (unionHist (layer G ps) C).val profiles]
    exact edge p
  · exact quorum
  · exact decision

/-- info: 'ModalDistribution.LowerBound.ExposureContinuationSupport.hidden_supported' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hidden_supported

end ModalDistribution.LowerBound.ExposureContinuationSupport
