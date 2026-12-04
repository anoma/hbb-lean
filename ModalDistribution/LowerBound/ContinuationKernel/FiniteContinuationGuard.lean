import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationKernel
import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationSemantics

/-! # History-facing rules of the finite continuation guard

Kernel membership implies the original seed safety test. It persists under
all admitted anchored-initial extensions, and canonical live normalization
transfers it to each protected correlated learner with a live quorum.
-/

namespace ModalDistribution.LowerBound.FiniteContinuationGuard

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable table_exposure environmentCheck environmentCheck_spec)
open ExposureSeedFiniteTest (liveLists)
open ExposureSeedFiniteTest.Executable (worldDecidableEq)
open FiniteFrontierExtension FiniteContinuationKernel FiniteContinuationRepresentatives
open FiniteContinuationReachability ExposureSeedSafety
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) := worldDecidableEq

abbrev Hist (P V : Type) := History P (signature V).EventType

def Guard (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (A F H : Hist P V) (a v : V) : Prop :=
  kernelCheck participants values learners bases table B A F (atHistory participants A H a v) = true

variable {participants : List P} {values learners : List V}
variable {bases : V → List (List P)} {table : Table P V} {B : V → Nat}
variable {A F H J : Hist P V} {a b v : V}

omit [Nonempty P] in
theorem history_node_eq (allP : ∀ p, p ∈ participants) (same : SameState A H J) :
    atHistory participants A H a v = atHistory participants A J a v :=
  congrArg (fun key => Node.mk key a v)
    ((FiniteContinuationState.summary_eq_iff participants allP A H J).mpr same)

omit [Nonempty P] in
theorem Guard.congr (allP : ∀ p, p ∈ participants) (same : SameState A H J)
    (guarded : Guard participants values learners bases table B A F H a v) :
    Guard participants values learners bases table B A F J a v := by
  unfold Guard at *
  rwa [← history_node_eq allP same]

omit [Nonempty P] in
theorem Guard.representative (allP : ∀ p, p ∈ participants)
    (guarded : Guard participants values learners bases table B A F H a v) :
    ∃ R : Hist P V, lookup participants A (FiniteContinuationState.summary participants A H) = some R ∧
      SameState A H R := by
  have safe := (kernelCheck_sound participants values learners bases table B A F _ guarded).2.1
  cases found : lookup participants A (FiniteContinuationState.summary participants A H) with
  | none =>
    change baseSafe participants values bases table B A F (atHistory participants A H a v) = true at safe
    simp only [baseSafe,atHistory,found,Bool.false_eq_true] at safe
  | some R => exact ⟨R,rfl,lookup_same_state participants allP A H found⟩

theorem Guard.safe (T : Topology (signature V) P)
    (allP : ∀ p, p ∈ participants) (allV : ∀ z, z ∈ values)
    (basis : QuorumBasis T bases) (stable : LocalEnvStable T (fromTable table) B)
    (within : F.val ⊆ A.val)
    (guarded : Guard participants values learners bases table B A F H a v) :
    Safe F H T (fromTable table) B a v := by
  obtain ⟨R,found,same⟩ := guarded.representative allP
  have base := (kernelCheck_sound participants values learners bases table B A F _ guarded).2.1
  have safeR := (baseSafe_spec T participants allP values allV bases basis table B stable A F found).mp base
  exact (FiniteContinuationSemantics.safe_iff (table_exposure table) stable same.summary within a v).mpr safeR

theorem Guard.step (T : Topology (signature V) P)
    (allP : ∀ p, p ∈ participants) (allV : ∀ z, z ∈ values)
    (basis : QuorumBasis T bases) (stable : LocalEnvStable T (fromTable table) B)
    (guarded : Guard participants values learners bases table B A F H a v)
    (step : FiniteContinuationTransitions.Step A H J)
    (valid : Environment B T (fromTable table) 0 (PaddedEcho.run T (fromTable table) ∅ J)) :
    Guard participants values learners bases table B A F J a v := by
  obtain ⟨R,found,same⟩ := guarded.representative allP
  obtain ⟨N,next,matching⟩ := FiniteContinuationTransitions.step_complete participants allP same step
  have validN := (FiniteContinuationSemantics.environment_iff (table_exposure table) stable matching.summary).mp valid
  have checked := (environmentCheck_spec T participants allP values allV bases basis table B stable
    (PaddedEcho.run T (fromTable table) ∅ N) rfl (PaddedEcho.run_corr ..)).mpr validN
  have successor : atHistory participants A N a v ∈
      successors participants values learners bases table B A (atHistory participants A H a v) := by
    simp only [successors,atHistory,found]
    apply List.mem_append.mpr
    apply Or.inl
    exact (extensionNext_spec participants values bases table B A R a v _).mpr ⟨N,next,checked,rfl⟩
  have guardedN := (kernelCheck_sound participants values learners bases table B A F _ guarded).2.2 _ successor
  change Guard participants values learners bases table B A F N a v at guardedN
  exact guardedN.congr allP matching.symm

theorem Guard.extend (T : Topology (signature V) P)
    (allP : ∀ p, p ∈ participants) (allV : ∀ z, z ∈ values)
    (basis : QuorumBasis T bases) (stable : LocalEnvStable T (fromTable table) B)
    (guarded : Guard participants values learners bases table B A F H a v)
    (extension : InitialAnchors A H J)
    (valid : Environment B T (fromTable table) 0 (PaddedEcho.run T (fromTable table) ∅ J)) :
    Guard participants values learners bases table B A F J a v := by
  have along : ∀ K : Hist P V,
      FiniteRepresentativeReachability.Reach (FiniteContinuationTransitions.Step A) H K →
      Environment B T (fromTable table) 0 (PaddedEcho.run T (fromTable table) ∅ K) →
      Guard participants values learners bases table B A F K a v := by
    intro K path
    induction path with
    | initial => exact fun _ => guarded
    | @step K L path edge ih =>
      intro validL
      have subKL := (step_initialAnchors edge).1
      have validK : Environment B T (fromTable table) 0 (PaddedEcho.run T (fromTable table) ∅ K) :=
        ExposureProfileEnvironment.environment_of_sequential_mono (table_exposure table) stable validL rfl
          (PaddedEcho.run_corr ..) (fun _ =>
            isSequential_of_events_in (fun w hw _ => subKL w hw))
      exact (ih validK).step T allP allV basis stable edge validL
  obtain ⟨K,path,members⟩ := extension_path extension
  have same : SameState A K J := SameState.of_members A K J members
  have validK := (FiniteContinuationSemantics.environment_iff (table_exposure table) stable same.summary).mpr valid
  exact (along K path validK).congr allP same

omit [Nonempty P] in
theorem Guard.normalize (allP : ∀ p, p ∈ participants)
    (guarded : Guard participants values learners bases table B A F H a v)
    (nonempty : ∃ w, w ∈ H.val) (live : List P) (listed : live ∈ liveLists participants) :
    Guard participants values learners bases table B A F (normalized A H live) a v := by
  obtain ⟨R,found,same⟩ := guarded.representative allP
  have nonemptyR : ∃ w, w ∈ R.val := by
    obtain ⟨w,hw⟩ := nonempty
    obtain ⟨z,hz,_⟩ := same.types.forward w hw
    exact ⟨z,hz⟩
  have successor : atHistory participants A (normalized A R live) a v ∈
      successors participants values learners bases table B A (atHistory participants A H a v) := by
    simp only [successors,atHistory,found]
    apply List.mem_append.mpr
    apply Or.inr
    exact (normalizationNext_spec participants learners bases table A R a v _).mpr
      ⟨nonemptyR,live,listed,Or.inl rfl⟩
  have yes := (kernelCheck_sound participants values learners bases table B A F _ guarded).2.2 _ successor
  change Guard participants values learners bases table B A F (normalized A R live) a v at yes
  exact yes.congr allP (same.normalized nonempty).symm

omit [Nonempty P] in
theorem Guard.cross (T : Topology (signature V) P)
    (allP : ∀ p, p ∈ participants) (basis : QuorumBasis T bases)
    (guarded : Guard participants values learners bases table B A F H a v)
    (nonempty : ∃ w, w ∈ H.val) (live : List P) (listed : live ∈ liveLists participants)
    (sequential : ∀ p ∈ live, isSequential p H.val) (member : b ∈ learners)
    (correlated : ∀ p, fromTable table p H.val a b)
    (quorum : ∃ Q ∈ (T b).quorums, ∀ p ∈ Q, p ∈ live) :
    Guard participants values learners bases table B A F (normalized A H live) b v := by
  obtain ⟨R,found,same⟩ := guarded.representative allP
  have nonemptyR : ∃ w, w ∈ R.val := by
    obtain ⟨w,hw⟩ := nonempty
    obtain ⟨z,hz,_⟩ := same.types.forward w hw
    exact ⟨z,hz⟩
  have checked : crossCheck participants bases table R live a b = true := by
    apply (crossCheck_spec T participants allP bases basis table R live a b).mpr
    refine ⟨fun p hp => (same.summary.sequential p).mp (sequential p hp),?_,quorum⟩
    intro p
    rw [← FiniteContinuationSemantics.correlation_eq (table_exposure table) same.summary p]
    exact correlated p
  have successor : atHistory participants A (normalized A R live) b v ∈
      successors participants values learners bases table B A (atHistory participants A H a v) := by
    simp only [successors,atHistory,found]
    apply List.mem_append.mpr
    apply Or.inr
    exact (normalizationNext_spec participants learners bases table A R a v _).mpr
      ⟨nonemptyR,live,listed,Or.inr ⟨b,member,checked,rfl⟩⟩
  have yes := (kernelCheck_sound participants values learners bases table B A F _ guarded).2.2 _ successor
  change Guard participants values learners bases table B A F (normalized A R live) b v at yes
  exact yes.congr allP (same.normalized nonempty).symm

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationGuard.Guard.extend' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Guard.extend

end ModalDistribution.LowerBound.FiniteContinuationGuard
