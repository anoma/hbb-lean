import ModalDistribution.LowerBound.ContinuationKernel.ExposureContinuationCascade

/-! # Happy obligations produce supported normalized continuation states

An original execution with one proposal value and a protected live quorum
can be completed after a fresh common-view null layer. Happy Termination
then supplies the decision, and the final null layer has the canonical finite
state. No bound on the original protocol's completion is assumed.
-/

namespace ModalDistribution.LowerBound.ExposureContinuationSupport

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open FiniteFrontierExtension ExposureSeedProjection
open ObservationClosure (tick layer twice)
open HBB4.Stable.Construction (append mem_append append_mem append_subset append_sequential_iff)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

theorem happy_supported
    {Proto : Protocol (signature V) P (symbols 0).toBase}
    {A H : Hist P V} {T : Topology (signature V) P} {κ : Correlation (signature V) P}
    {B : V → Nat} {learners : Set V} {a v : V}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (permissions : SeedPermissions Proto T κ A)
    (environment : Proto.env = Environment B T κ 0)
    (correct : HBB4.Local.CorrectOn Proto learners)
    (execution : PaddedEcho.run T κ ∅ H ∈ Proto.executions)
    (valid : Environment B T κ 0 (PaddedEcho.run T κ ∅ H))
    (ps : List P) (sequential : ∀ p ∈ ps, isSequential p H.val)
    (member : a ∈ learners)
    (quorum : ∃ Q ∈ (T a).quorums, ∀ p ∈ Q, p ∈ ps)
    (proposal : ∃ s ∈ H.val, s.event = .some ⟨.propose,[v]⟩)
    (unique : ∀ s ∈ H.val, ∀ u : V, s.event = .some ⟨.propose,[u]⟩ → u = v) :
    Supported Proto A T κ B (normalized A H ps) a v := by
  obtain ⟨s,hs,label⟩ := proposal
  have nonempty : ∃ w, w ∈ H.val := ⟨s,hs⟩
  let G := rebase A H
  let S := layer G ps
  have first : NullExtension A H S := rebase_null_extension A H ps
  have seqHS (p : P) : isSequential p H.val ↔ isSequential p S.val :=
    ((SameState.of_members A H G (fun w => (rebase_members A H w).symm)).summary.sequential p).trans
      ObservationClosure.sequential_layer_iff.symm
  have executionS : PaddedEcho.run T κ ∅ S ∈ Proto.executions :=
    null_extension_execution Proto T κ A permissions execution first
  have validS : Environment B T κ 0 (PaddedEcho.run T κ ∅ S) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid rfl
      (PaddedEcho.run_corr ..) (fun p => (seqHS p).mp)
  obtain ⟨N,runN,fairN,envN,_,_,marks,subN,newOnly,_⟩ :=
    OrdinaryCompletionProfiles.fair_completion Proto executionS (environment.symm ▸ validS)
      (fun p => p ∈ ps) (fun p hp => (seqHS p).mp (sequential p hp))
  have validN : Environment B T κ 0 N := environment ▸ envN
  have sN : s ∈ N.history.val := subN s (first.1 s hs)
  have proposalN : Occurs N ((symbols 0).toBase.propose v) :=
    ⟨s,sN,ofEvent_iff.mpr ⟨label,sN⟩⟩
  have uniqueN : UniqueOccurrence N (symbols 0).toBase.propose := by
    refine ⟨v,proposalN,?_⟩
    rintro u ⟨w,hw,proposes⟩
    have lab := (ofEvent_iff.mp proposes).1
    by_cases old : w ∈ S.val
    · rcases ObservationClosure.mem_layer.mp old with ⟨p,_,rfl⟩ | earlier
      · cases lab
      · exact unique w ((rebase_members A H w).mp earlier) u lab
    · exact ((newOnly w hw old).2 u lab).elim
  obtain ⟨Q,hQ,liveQ⟩ := quorum
  obtain ⟨p,hp,_⟩ := (T a).pairwiseInter hQ hQ
  have livep : p ∈ ps := liveQ p hp
  have quorumN : ∃ Q ∈ (N.learner a).quorums,
      ∀ p ∈ Q, IsLive (symbols 0).toBase N p N.history.val :=
    ⟨Q,validN.2.1.symm ▸ hQ,fun q hq => (marks q N.history.val).mpr (liveQ q hq)⟩
  have tickN : tick G p ∈ N.history.val := subN _ (ObservationClosure.tick_mem livep)
  have observedN : ∃ e ∈ N.history.val,
      (⟪e⟫ ⊨[N] (symbols 0).toBase.live) ∧
      ObservedAt N e ((symbols 0).toBase.propose v) := by
    refine ⟨tick G p,tickN,(marks p G.val).mpr livep,s,?_,ofEvent_iff.mpr ⟨label,sN⟩⟩
    exact (rebase_members A H s).mpr hs
  obtain ⟨d,hd,_,delivers⟩ := correct.2.1 N runN envN fairN a v member
    quorumN uniqueN observedN p ((marks p N.history.val).mpr livep)
  let L := layer N.history ps
  have finalExtension : NullExtension A N.history L := layer_null_extension A N.history ps
  have executionN : PaddedEcho.run T κ ∅ N.history ∈ Proto.executions :=
    canonical_execution Proto T κ runN validN.2.1 validN.2.2
  have validL : Environment B T κ 0 (PaddedEcho.run T κ ∅ L) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable validN rfl
      (PaddedEcho.run_corr ..) (fun _ => ObservationClosure.sequential_layer)
  have same : SameState A (normalized A H ps) L :=
    normalize_continuation (fun q _ => rebase_fresh A H nonempty q) subN
      (fun w hw fresh => (newOnly w hw fresh).1)
      (fun q hq => Proto.fair_sequential N fairN q ((marks q N.history.val).mpr hq))
  refine ⟨L,same,null_extension_execution Proto T κ A permissions executionN finalExtension,validL,?_⟩
  exact delivery_mono finalExtension.1 ⟨d,hd,delivers⟩

/-- A finite Happy test need only rule out existing proposals of other values.
If no proposal is present, a free proposal by a live participant after the
first null layer yields the same canonical state after completion. -/
theorem happy_supported_optional
    {Proto : Protocol (signature V) P (symbols 0).toBase}
    {A H : Hist P V} {T : Topology (signature V) P} {κ : Correlation (signature V) P}
    {B : V → Nat} {learners : Set V} {a v : V}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (permissions : SeedPermissions Proto T κ A)
    (environment : Proto.env = Environment B T κ 0)
    (correct : HBB4.Local.CorrectOn Proto learners)
    (execution : PaddedEcho.run T κ ∅ H ∈ Proto.executions)
    (valid : Environment B T κ 0 (PaddedEcho.run T κ ∅ H))
    (nonempty : ∃ w, w ∈ H.val)
    (ps : List P) (sequential : ∀ p ∈ ps, isSequential p H.val)
    (member : a ∈ learners)
    (quorum : ∃ Q ∈ (T a).quorums, ∀ p ∈ Q, p ∈ ps)
    (unique : ∀ s ∈ H.val, ∀ u : V, s.event = .some ⟨.propose,[u]⟩ → u = v) :
    Supported Proto A T κ B (normalized A H ps) a v := by
  obtain ⟨Q,hQ,liveQ⟩ := quorum
  obtain ⟨p,hp,_⟩ := (T a).pairwiseInter hQ hQ
  have livep : p ∈ ps := liveQ p hp
  let G := rebase A H
  let S := layer G ps
  let proposal : World P (signature V).EventType := (p,.some ⟨.propose,[v]⟩,S.val)
  let K := append S p proposal.event
  have first : NullExtension A H S := rebase_null_extension A H ps
  have seqHS (q : P) : isSequential q H.val ↔ isSequential q S.val :=
    ((SameState.of_members A H G (fun w => (rebase_members A H w).symm)).summary.sequential q).trans
      ObservationClosure.sequential_layer_iff.symm
  have seqHK (q : P) : isSequential q H.val ↔ isSequential q K.val :=
    (seqHS q).trans append_sequential_iff.symm
  have executionS : PaddedEcho.run T κ ∅ S ∈ Proto.executions :=
    null_extension_execution Proto T κ A permissions execution first
  have executionK : PaddedEcho.run T κ ∅ K ∈ Proto.executions := by
    apply Proto.propose_free (PaddedEcho.run T κ ∅ S) (PaddedEcho.run T κ ∅ K)
      executionS rfl rfl proposal v rfl
    intro w
    exact mem_append.trans or_comm
  have validK : Environment B T κ 0 (PaddedEcho.run T κ ∅ K) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid rfl
      (PaddedEcho.run_corr ..) (fun q => (seqHK q).mp)
  have uniqueK : ∀ s ∈ K.val, ∀ u : V, s.event = .some ⟨.propose,[u]⟩ → u = v := by
    intro w hw u label
    rcases mem_append.mp hw with rfl | old
    · have hs := (congrArg Signature.Event.args (MaybeEvent.some.inj label)).symm
      simp at hs; exact hs
    · rcases ObservationClosure.mem_layer.mp old with ⟨q,_,rfl⟩ | earlier
      · cases label
      · exact unique w ((rebase_members A H w).mp earlier) u label
  have supportK := happy_supported exposure stable permissions environment correct executionK validK
    ps (fun q hq => (seqHK q).mp (sequential q hq)) member ⟨Q,hQ,liveQ⟩
    ⟨proposal,append_mem S p proposal.event,rfl⟩ uniqueK
  let N := layer (rebase A K) ps
  have subS : S.val ⊆ N.val := by
    intro w hw
    exact ObservationClosure.subset_layer _ _ w
      ((rebase_members A K w).mpr (append_subset S p proposal.event w hw))
  have newOnly : ∀ w ∈ N.val, w ∉ S.val → w.place ∈ ps := by
    intro w hw fresh
    rcases ObservationClosure.mem_layer.mp hw with ⟨q,hq,rfl⟩ | old
    · exact hq
    · have inK := (rebase_members A K w).mp old
      obtain rfl := (mem_append.mp inK).resolve_right fresh
      exact livep
  have seqN : ∀ q ∈ ps, isSequential q N.val := by
    intro q hq
    apply ObservationClosure.sequential_layer
    exact ((SameState.of_members A K (rebase A K)
      (fun w => (rebase_members A K w).symm)).summary.sequential q).mp
        ((seqHK q).mp (sequential q hq))
  have matching : SameState A (normalized A H ps) (normalized A K ps) :=
    normalize_continuation (fun q _ => rebase_fresh A H nonempty q) subS newOnly seqN
  exact supportK.congr matching.symm

/-- info: 'ModalDistribution.LowerBound.ExposureContinuationSupport.happy_supported' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms happy_supported

/-- info: 'ModalDistribution.LowerBound.ExposureContinuationSupport.happy_supported_optional' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms happy_supported_optional

end ModalDistribution.LowerBound.ExposureContinuationSupport
