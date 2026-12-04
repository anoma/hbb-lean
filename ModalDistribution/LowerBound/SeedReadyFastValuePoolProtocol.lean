import ModalDistribution.LowerBound.SeedReadyFastValuePoolInitial
import ModalDistribution.LowerBound.SeedReadyFastPoolArguments

/-! # Completion and protocol assembly without a finite ambient value type

A finite pool is chosen from protected learner names and actual old event
arguments. Completion never introduces an argument outside that pool. The
finite seed family may mention additional guard representatives, which stay
unused throughout the completion.
-/

namespace ModalDistribution.LowerBound.SeedReady.Fast.ValuePool

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open GuardedLearnerFast.ValuePool (ArgumentsIn arguments arguments_cover)
open ExposureSeedProjection
open SeedReady.Fast.Completion
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]
variable [DecidableEq P] [DecidableEq (World P (signature V).EventType)]

theorem complete
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : Clean F)
    (seedInput : SeedInput F)
    (M : Model (signature V) P)
    (rules : Rules F T κ B (fun a => a ∈ learners) anchor (freshTag F) M.history)
    (valid : Environment B T κ 0 M)
    (names : ∀ a ∈ learners, a ∈ values)
    (oldArgs : ArgumentsIn M.history values)
    (Live : Set P) (sequential : ∀ p ∈ Live, isSequential p M.history.val) :
    ∃ N : Model (signature V) P,
      Rules F T κ B (fun a => a ∈ learners) anchor (freshTag F) N.history ∧
      Fair learners N ∧ Environment B T κ 0 N ∧
      N.learner = M.learner ∧ corrOf (symbols 0).toBase N = corrOf (symbols 0).toBase M ∧
      (∀ p h, IsLive (symbols 0).toBase N p h ↔ p ∈ Live) ∧
      M.history.val ⊆ N.history.val ∧
      (∀ w ∈ N.history.val, w ∉ M.history.val → w.place ∈ Live ∧
        ∀ v : V, w.event ≠ .some ⟨.propose,[v]⟩) ∧ ArgumentsIn N.history values := by
  have inputsOld : ∀ w ∈ M.history.val, ∀ v : V,
      w.event = .some ⟨.propose,[v]⟩ → v ∈ values :=
    fun w hw v label => oldArgs w hw _ label v (by simp)
  obtain ⟨Start,good,visible,newLive,noProposal,seedSeen,startArgs⟩ :=
    ValuePool.Completion.ordinary_initial F M.history T κ B
      (fun a => a ∈ learners) anchor (freshTag F) participants allP values inputsOld rules seedInput Live
  have oldValid : Environment B T κ 0 (PaddedEcho.run T κ ∅ M.history) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid
      rfl (PaddedEcho.run_corr ..) (fun _ => id)
  obtain ⟨N,run,fair,env,topology,correlation,marks,sub,_,control,proposals,startSub⟩ :=
    ValuePool.Completion.terminal_from_sealed F M.history Start T κ B participants allP values learners
      anchor (freshTag F) clean (freshTag_spec clean) exposure stable total checks rules oldValid Live
      sequential good visible newLive seedSeen
  have seqN : ∀ p ∈ Live, isSequential p N.history.val := by
    intro p hp
    exact thyLive_liveSeq fair.1 (t := finalWorld N p) (PreHistory.happensBeforeEq_refl _)
      ((marks p _).mpr hp)
  have args := ValuePool.Completion.arguments_of_completed F M.history Start T κ B learners values
    anchor (freshTag F) (freshTag_spec clean) clean total names oldArgs (startArgs oldArgs)
    Live good.seals run env startSub (fun w hw fresh => (control w hw fresh).1) seqN proposals
  refine ⟨N,run,fair,env,topology.trans valid.2.1.symm,
    correlation.trans valid.2.2.symm,marks,sub,?_,args⟩
  intro w hw fresh
  refine ⟨(control w hw fresh).1,?_⟩
  intro v label
  rcases proposals w hw v label with old | start
  · exact fresh old
  · exact noProposal w start fresh v label

theorem complete_hidden
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : Clean F) (seedInput : SeedInput F)
    (M : Model (signature V) P)
    (rules : Rules F T κ B (fun a => a ∈ learners) anchor (freshTag F) M.history)
    (valid : Environment B T κ 0 M)
    (names : ∀ a ∈ learners, a ∈ values)
    (oldArgs : ArgumentsIn M.history values)
    (Live : Set P) (Vis : Set (World P (signature V).EventType))
    (sequential : ∀ p ∈ Live, isSequential p M.history.val)
    (down : ∀ w ∈ M.history.val, w ∈ Vis → ∀ u, u ≪ w → u ∈ Vis)
    (visible : ∀ w ∈ M.history.val, w.place ∈ Live → w ∈ Vis) :
    ∃ N : Model (signature V) P,
      Rules F T κ B (fun a => a ∈ learners) anchor (freshTag F) N.history ∧
      Fair learners N ∧ Environment B T κ 0 N ∧
      N.learner = M.learner ∧ corrOf (symbols 0).toBase N = corrOf (symbols 0).toBase M ∧
      (∀ p h, IsLive (symbols 0).toBase N p h ↔ p ∈ Live) ∧
      M.history.val ⊆ N.history.val ∧
      (∀ w ∈ N.history.val, w ∉ M.history.val → w.place ∈ Live ∧
        ∀ u, u ≪ w → u ∈ M.history.val → u ∈ Vis) ∧ ArgumentsIn N.history values := by
  have inputsOld : ∀ w ∈ M.history.val, ∀ v : V,
      w.event = .some ⟨.propose,[v]⟩ → v ∈ values :=
    fun w hw v label => oldArgs w hw _ label v (by simp)
  obtain ⟨Start,good,own,newLive,oldVisible,seedSeen,startArgs⟩ :=
    ValuePool.Completion.hidden_initial F M.history T κ B
      (fun a => a ∈ learners) anchor (freshTag F) participants allP values inputsOld rules seedInput
      Live Vis down visible
  have oldValid : Environment B T κ 0 (PaddedEcho.run T κ ∅ M.history) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid
      rfl (PaddedEcho.run_corr ..) (fun _ => id)
  obtain ⟨N,run,fair,env,topology,correlation,marks,sub,_,control,proposals,startSub⟩ :=
    ValuePool.Completion.terminal_from_sealed F M.history Start T κ B participants allP values learners
      anchor (freshTag F) clean (freshTag_spec clean) exposure stable total checks rules oldValid Live
      sequential good own newLive seedSeen
  have seqN : ∀ p ∈ Live, isSequential p N.history.val := by
    intro p hp
    exact thyLive_liveSeq fair.1 (t := finalWorld N p) (PreHistory.happensBeforeEq_refl _)
      ((marks p _).mpr hp)
  have args := ValuePool.Completion.arguments_of_completed F M.history Start T κ B learners values
    anchor (freshTag F) (freshTag_spec clean) clean total names oldArgs (startArgs oldArgs)
    Live good.seals run env startSub (fun w hw fresh => (control w hw fresh).1) seqN proposals
  refine ⟨N,run,fair,env,topology.trans valid.2.1.symm,
    correlation.trans valid.2.2.symm,marks,sub,?_,args⟩
  intro w hw fresh
  exact ⟨(control w hw fresh).1,
    fun u hu old => oldVisible u ((control w hw fresh).2 u hu old) old⟩

def protocol
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ∀ values : List V, ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : Clean F)
    (seedInput : SeedInput F) : Protocol (signature V) P (symbols 0).toBase where
  executions := fun M => Rules F T κ B (fun a => a ∈ learners) anchor (freshTag F) M.history
  env := Environment B T κ 0
  fair := Fair learners
  fair_sequential := by
    intro M fair p live
    exact thyLive_liveSeq fair.1 (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _) live
  fair_observes := by
    intro M fair p live w hw A label liveW
    have knowledge := thyLive_knowledgeDiamond fair.1 [] (.ofEvent A) (.event A)
      (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _)
    have known : ⟪finalWorld M p⟫ ⊨[M]
        ⤒ᶠ (♢ᶠ↓[[]] ((symbols 0).toBase.live ∧ᶠ .ofEvent A)) := by
      apply (Sat.atEnd ..).mpr
      exact observedAt_iff.mp ⟨w,hw,Sat.and_intro M w liveW (ofEvent_iff.mpr ⟨label,hw⟩)⟩
    obtain ⟨e,he,author,seen⟩ := (Sat.sometime ..).mp (knowledge known live)
    exact ⟨e,he,author,observedAt_iff.mpr seen⟩
  local_closure := by
    intro M all w hw A label
    obtain ⟨N,run,_,_,mem⟩ := all w hw A label
    exact run w mem A label
  propose_free := by
    intro M N run _ _ w v label added t ht A lab
    rcases (added t).mp ht with old | rfl
    · exact run t old A lab
    · exact .proposal v label
  fair_completion := by
    intro M rules valid Live sequential
    let values := learners ++ arguments M.history
    have names : ∀ a ∈ learners, a ∈ values := fun _ h => List.mem_append.mpr (Or.inl h)
    have oldArgs : ArgumentsIn M.history values :=
      (arguments_cover M.history).mono (fun _ h => List.mem_append.mpr (Or.inr h))
    obtain ⟨N,run,fair,env,top,corr,marks,sub,control,_⟩ :=
      ValuePool.complete F T κ B participants allP values learners anchor exposure stable total
        (checks values) clean seedInput M rules valid names oldArgs Live sequential
    exact ⟨N,run,fair,env,top,corr,marks,sub,control⟩

theorem protocol_correct
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ∀ values : List V, ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : Clean F)
    (seedInput : SeedInput F) (early : SeedAgreement F T κ B) :
    HBB4.Local.CorrectOn
      (protocol F T κ B participants allP learners anchor exposure stable total checks clean seedInput)
      (fun a => a ∈ learners) := by
  refine ⟨?_,?_,?_⟩
  · intro M run env _ _ _ _ _ left right
    exact agreement (freshTag_spec clean) early exposure stable participants allP total run env left right
  · intro M _ _ fair b v member quorum unique seen
    exact fair.2.1 b member v ⟨quorum,unique,seen⟩
  · intro M _ _ fair a b v member edge quorum delivery
    exact fair.2.2.1 a b v member edge quorum delivery

theorem protocol_hiding
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ∀ values : List V, ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : Clean F)
    (seedInput : SeedInput F) :
    (protocol F T κ B participants allP learners anchor exposure stable total checks clean seedInput).HidingCompletion :=
by
  intro M run valid Live Vis sequential down visible
  let values := learners ++ arguments M.history
  have names : ∀ a ∈ learners, a ∈ values := fun _ h => List.mem_append.mpr (Or.inl h)
  have oldArgs : ArgumentsIn M.history values :=
    (arguments_cover M.history).mono (fun _ h => List.mem_append.mpr (Or.inr h))
  obtain ⟨N,rules,fair,env,top,corr,marks,sub,control,_⟩ :=
    ValuePool.complete_hidden F T κ B participants allP values learners anchor exposure stable total
      (checks values) clean seedInput M run valid names oldArgs Live Vis sequential down visible
  exact ⟨N,rules,fair,env,top,corr,marks,sub,control⟩

theorem protocol_preserves_seed
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ∀ values : List V, ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : Clean F)
    (seedInput : SeedInput F) :
    SeedPermissions
      (protocol F T κ B participants allP learners anchor exposure stable total checks clean seedInput)
      T κ F := by
  intro w hw A _
  exact ⟨PaddedEcho.run T κ ∅ F,fun _ ht _ _ => .seed ht,rfl,PaddedEcho.run_corr ..,hw⟩

/-- info: 'ModalDistribution.LowerBound.SeedReady.Fast.ValuePool.protocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms protocol_correct

theorem protocol_fastGuarantees
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ∀ values : List V, ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : Clean F) (seedInput : SeedInput F) :
    HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (r := 0)
      (protocol F T κ B participants allP learners anchor exposure stable total checks clean seedInput)
      (fun a => a ∈ learners) := by
  constructor
  · intro M rules w hw a v hv
    obtain ⟨label,member⟩ := ofEvent_iff.mp hv
    exact (HubFast.fast_permission_iff hw v).mp (fast_rule clean rules member label).2
  · intro M rules valid a b v u _ _ left right
    exact fast_agreement clean (freshTag_spec clean) exposure stable participants allP total rules valid left right
  · intro M _ _ fair a b v member _ _ quorum delivery p live
    exact fair.2.2.2.1 a b v member quorum delivery p live
  · intro M fair p live t ht author a member v guard
    exact fair.2.2.2.2.1 p live t ht author a member v guard
  · intro M _ fair allLive unique a member v proposed p
    exact fair.2.2.2.2.2 allLive unique a member v proposed p

/-- info: 'ModalDistribution.LowerBound.SeedReady.Fast.ValuePool.protocol_fastGuarantees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms protocol_fastGuarantees

end ModalDistribution.LowerBound.SeedReady.Fast.ValuePool
