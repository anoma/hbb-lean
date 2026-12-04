import ModalDistribution.LowerBound.ContinuationKernel.FiniteFrontierNormalization
import ModalDistribution.LowerBound.ContinuationKernel.ExposureSeedSafety
import ModalDistribution.LowerBound.ContinuationKernel.OrdinaryCompletionProfiles
import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationSemantics

/-! # Original-protocol support for finite continuation states

A state is supported for a learner/value when an execution of the original
protocol with that finite state has already delivered the value. Such support
survives arbitrary anchored-initial extensions, and a normalized live
completion transfers it to each protected correlated learner with a live
quorum. These are necessity statements for the finite safety kernel.
-/

namespace ModalDistribution.LowerBound.ExposureContinuationSupport

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open FiniteFrontierExtension ExposureSeedProjection ExposureSeedSafety
open ObservationClosure (tick layer twice)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

abbrev Hist (P V : Type) := History P (signature V).EventType

def Supported (Proto : Protocol (signature V) P (symbols 0).toBase)
    (A : Hist P V) (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (H : Hist P V) (a v : V) : Prop :=
  ∃ J : Hist P V, SameState A H J ∧
    PaddedEcho.run T κ ∅ J ∈ Proto.executions ∧
    Environment B T κ 0 (PaddedEcho.run T κ ∅ J) ∧
    Occurs (PaddedEcho.run T κ ∅ J) ((symbols 0).toBase.deliver a v)

theorem Supported.congr
    {Proto : Protocol (signature V) P (symbols 0).toBase}
    {A H K : Hist P V} {T : Topology (signature V) P} {κ : Correlation (signature V) P}
    {B : V → Nat} {a v : V}
    (supported : Supported Proto A T κ B H a v) (same : SameState A H K) :
    Supported Proto A T κ B K a v := by
  obtain ⟨J,matching,execution,valid,delivery⟩ := supported
  exact ⟨J,same.symm.trans matching,execution,valid,delivery⟩

theorem null_extension_execution
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (A : Hist P V)
    (permissions : SeedPermissions Proto T κ A)
    {H J : Hist P V} (execution : PaddedEcho.run T κ ∅ H ∈ Proto.executions)
    (extension : NullExtension A H J) : PaddedEcho.run T κ ∅ J ∈ Proto.executions := by
  apply Proto.local_closure
  intro w hw atom label
  by_cases old : w ∈ H.val
  · exact ⟨PaddedEcho.run T κ ∅ H,execution,rfl,rfl,old⟩
  · rcases extension.2 w hw old with anchor | null
    · obtain ⟨M,run,topology,correlation,member⟩ := permissions w anchor atom label
      exact ⟨M,run,topology,correlation.trans (PaddedEcho.run_corr ..).symm,member⟩
    · cases null.symm.trans label

theorem delivery_mono {M N : Model (signature V) P}
    (sub : M.history.val ⊆ N.history.val) {a v : V}
    (delivery : Occurs M ((symbols 0).toBase.deliver a v)) :
    Occurs N ((symbols 0).toBase.deliver a v) := by
  obtain ⟨w,hw,label⟩ := delivery
  exact ⟨w,sub w hw,ofEvent_iff.mpr ⟨(ofEvent_iff.mp label).1,sub w hw⟩⟩

theorem canonical_execution
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    {M : Model (signature V) P} (execution : M ∈ Proto.executions)
    (topology : M.learner = T) (correlation : corrOf (symbols 0).toBase M = κ) :
    PaddedEcho.run T κ ∅ M.history ∈ Proto.executions := by
  apply Proto.local_closure
  intro w hw _ _
  exact ⟨M,execution,topology,correlation.trans (PaddedEcho.run_corr ..).symm,hw⟩

theorem Supported.safe
    {Proto : Protocol (signature V) P (symbols 0).toBase}
    {A F H : Hist P V} {T : Topology (signature V) P} {κ : Correlation (signature V) P}
    {B : V → Nat} {a v : V}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (permissions : SeedPermissions Proto T κ A)
    (environment : Proto.env = Environment B T κ 0) (agreement : Proto.Agreement)
    (within : F.val ⊆ A.val) (supported : Supported Proto A T κ B H a v) :
    Safe F H T κ B a v := by
  obtain ⟨J,same,execution,_,delivery⟩ := supported
  apply (FiniteContinuationSemantics.safe_iff exposure stable same.summary within a v).mpr
  intro d hd b u label
  dsimp only
  intro valid edge
  let L := unionHist J (coneHist F d hd)
  have extension : NullExtension A J L := by
    refine ⟨fun w hw => mem_unionHist.mpr (Or.inl hw),?_⟩
    intro w hw fresh
    apply Or.inl
    have early := (mem_unionHist.mp hw).resolve_left fresh
    rcases mem_coneHist.mp early with rfl | before
    · exact within _ hd
    · exact within w (F.time_subset hd w before)
  apply agreement (PaddedEcho.run T κ ∅ L)
    (null_extension_execution Proto T κ A permissions execution extension)
    (environment.symm ▸ valid) a b v u edge (delivery_mono extension.1 delivery)
  have member : d ∈ L.val := mem_unionHist.mpr (Or.inr (mem_coneHist.mpr (Or.inl rfl)))
  exact ⟨d,member,ofEvent_iff.mpr ⟨label,member⟩⟩

variable [DecidableEq (World P (signature V).EventType)]

theorem Supported.extend
    {Proto : Protocol (signature V) P (symbols 0).toBase}
    {A H K : Hist P V} {T : Topology (signature V) P} {κ : Correlation (signature V) P}
    {B : V → Nat} {a v : V}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (permissions : SeedPermissions Proto T κ A)
    (supported : Supported Proto A T κ B H a v) (sub : H.val ⊆ K.val)
    (initial : ∀ w ∈ K.val, w ∉ H.val → w ∈ A.val ∨ ∃ u, u ∈ w.time)
    (valid : Environment B T κ 0 (PaddedEcho.run T κ ∅ K)) :
    Supported Proto A T κ B K a v := by
  obtain ⟨J,same,execution,_,delivery⟩ := supported
  obtain ⟨L,matching,extension⟩ := simulate_extension same sub initial
  have validL : Environment B T κ 0 (PaddedEcho.run T κ ∅ L) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid rfl
      (PaddedEcho.run_corr ..) (fun p => (matching.summary.sequential p).mp)
  exact ⟨L,matching,null_extension_execution Proto T κ A permissions execution extension,validL,
    delivery_mono extension.1 delivery⟩

omit [DecidableEq (World P (signature V).EventType)] [Nonempty P] in
theorem rebase_null_extension (A H : Hist P V) (ps : List P) :
    NullExtension A H (layer (rebase A H) ps) := by
  refine ⟨fun w hw => ObservationClosure.subset_layer _ ps w ((rebase_members A H w).mpr hw),?_⟩
  intro w hw absent
  rcases ObservationClosure.mem_layer.mp hw with ⟨p,_,rfl⟩ | old
  · exact Or.inr rfl
  · exact (absent ((rebase_members A H w).mp old)).elim

omit [DecidableEq (World P (signature V).EventType)] [Nonempty P] in
theorem layer_null_extension (A H : Hist P V) (ps : List P) : NullExtension A H (layer H ps) :=
  ⟨ObservationClosure.subset_layer H ps,fun _ hw absent =>
    Or.inr (ObservationClosure.layer_new hw absent).2⟩

omit [DecidableEq (World P (signature V).EventType)] in
theorem Supported.normalize
    {Proto : Protocol (signature V) P (symbols 0).toBase}
    {A H : Hist P V} {T : Topology (signature V) P} {κ : Correlation (signature V) P}
    {B : V → Nat} {a v : V}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (permissions : SeedPermissions Proto T κ A)
    (supported : Supported Proto A T κ B H a v) (nonempty : ∃ w, w ∈ H.val)
    (ps : List P) : Supported Proto A T κ B (normalized A H ps) a v := by
  obtain ⟨J,same,execution,valid,delivery⟩ := supported
  have first := rebase_null_extension A J ps
  have second := layer_null_extension A (layer (rebase A J) ps) ps
  have extension : NullExtension A J (normalized A J ps) := first.trans second
  have oldSeq (p : P) : isSequential p J.val ↔ isSequential p (normalized A J ps).val := by
    apply ((SameState.of_members A J (rebase A J) (fun w => (rebase_members A J w).symm)).summary.sequential p).trans
    exact ObservationClosure.sequential_twice_iff.symm
  have validN : Environment B T κ 0 (PaddedEcho.run T κ ∅ (normalized A J ps)) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid rfl
      (PaddedEcho.run_corr ..) (fun p => (oldSeq p).mp)
  exact ⟨normalized A J ps,same.normalized nonempty,
    null_extension_execution Proto T κ A permissions execution extension,validN,
    delivery_mono extension.1 delivery⟩

/-- info: 'ModalDistribution.LowerBound.ExposureContinuationSupport.Supported.extend' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Supported.extend

end ModalDistribution.LowerBound.ExposureContinuationSupport
