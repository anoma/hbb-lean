import ModalDistribution.LowerBound.SeedClassScopedFastTerminal
import ModalDistribution.LowerBound.SeedClassFastInitial

/-! # A concrete fast extension for finite seeds and fixed protected and active classes

The rule set is the explicit private/public layer from `SeedClassFastRules`. Its
environment is the original heterogeneous-budget environment. Finite exposure
checks, early/early agreement, and seed input provenance imply ordinary and
hiding completion, the original restricted `ThyLive`, `Local.CorrectOn`, and
the original pooled `FastGuarantees`. The separate witness module proves
actual all-live fast delivery at depth three.
-/

namespace ModalDistribution.LowerBound.SeedClass.Scoped.Fast

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureSeedProjection
open SeedClass.Fast.Completion
open Completion
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]
variable [DecidableEq P] [DecidableEq (World P (signature V).EventType)]

theorem complete
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (code : Code V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (rows : FixedRowsOn T κ B (fun a => a ∈ learners) code)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : SeedClass.Fast.Clean F)
    (seedInput : SeedInput F (fun a => a ∈ learners) code)
    (M : Model (signature V) P)
    (rules : SeedClass.Fast.Rules F T κ B (fun a => a ∈ learners) code (SeedReady.freshTag F) M.history)
    (valid : Environment B T κ 0 M)
    (Live : Set P) (sequential : ∀ p ∈ Live, isSequential p M.history.val) :
    ∃ N : Model (signature V) P,
      SeedClass.Fast.Rules F T κ B (fun a => a ∈ learners) code (SeedReady.freshTag F) N.history ∧
      Fair learners N ∧ Environment B T κ 0 N ∧
      N.learner = M.learner ∧ corrOf (symbols 0).toBase N = corrOf (symbols 0).toBase M ∧
      (∀ p h, IsLive (symbols 0).toBase N p h ↔ p ∈ Live) ∧
      M.history.val ⊆ N.history.val ∧
      ∀ w ∈ N.history.val, w ∉ M.history.val → w.place ∈ Live ∧
        ∀ v : V, w.event ≠ .some ⟨.propose,[v]⟩ := by
  obtain ⟨Start,good,visible,newLive,noProposal,seedSeen⟩ := ordinary_initial F M.history T κ B
    (fun a => a ∈ learners) code (SeedReady.freshTag F) participants allP values allV rules seedInput Live
  have oldValid : Environment B T κ 0 (PaddedEcho.run T κ ∅ M.history) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid
      rfl (PaddedEcho.run_corr ..) (fun _ => id)
  obtain ⟨N,run,fair,env,topology,correlation,marks,sub,_,control,proposals⟩ :=
    terminal_from_sealed F M.history Start T κ B participants allP values allV learners
      code (SeedReady.freshTag F) clean (freshTag_spec F) exposure stable rows checks rules oldValid Live
      sequential good visible newLive seedSeen
  refine ⟨N,run,fair,env,topology.trans valid.2.1.symm,
    correlation.trans valid.2.2.symm,marks,sub,?_⟩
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
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (code : Code V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (rows : FixedRowsOn T κ B (fun a => a ∈ learners) code)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : SeedClass.Fast.Clean F)
    (M : Model (signature V) P)
    (rules : SeedClass.Fast.Rules F T κ B (fun a => a ∈ learners) code (SeedReady.freshTag F) M.history)
    (valid : Environment B T κ 0 M)
    (Live : Set P) (Vis : Set (World P (signature V).EventType))
    (sequential : ∀ p ∈ Live, isSequential p M.history.val)
    (down : ∀ w ∈ M.history.val, w ∈ Vis → ∀ u, u ≪ w → u ∈ Vis)
    (visible : ∀ w ∈ M.history.val, w.place ∈ Live → w ∈ Vis) :
    ∃ N : Model (signature V) P,
      SeedClass.Fast.Rules F T κ B (fun a => a ∈ learners) code (SeedReady.freshTag F) N.history ∧
      Fair learners N ∧ Environment B T κ 0 N ∧
      N.learner = M.learner ∧ corrOf (symbols 0).toBase N = corrOf (symbols 0).toBase M ∧
      (∀ p h, IsLive (symbols 0).toBase N p h ↔ p ∈ Live) ∧
      M.history.val ⊆ N.history.val ∧
      ∀ w ∈ N.history.val, w ∉ M.history.val → w.place ∈ Live ∧
        ∀ u, u ≪ w → u ∈ M.history.val → u ∈ Vis := by
  obtain ⟨Start,good,own,newLive,oldVisible,seedSeen⟩ := hidden_initial F M.history T κ B
    (fun a => a ∈ learners) code (SeedReady.freshTag F) participants allP values allV rules Live Vis down visible
  have oldValid : Environment B T κ 0 (PaddedEcho.run T κ ∅ M.history) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid
      rfl (PaddedEcho.run_corr ..) (fun _ => id)
  obtain ⟨N,run,fair,env,topology,correlation,marks,sub,_,control,_⟩ :=
    terminal_from_sealed F M.history Start T κ B participants allP values allV learners
      code (SeedReady.freshTag F) clean (freshTag_spec F) exposure stable rows checks rules oldValid Live
      sequential good own newLive seedSeen
  refine ⟨N,run,fair,env,topology.trans valid.2.1.symm,
    correlation.trans valid.2.2.symm,marks,sub,?_⟩
  intro w hw fresh
  exact ⟨(control w hw fresh).1,
    fun u hu old => oldVisible u ((control w hw fresh).2 u hu old) old⟩

def protocol
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (code : Code V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (rows : FixedRowsOn T κ B (fun a => a ∈ learners) code)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : SeedClass.Fast.Clean F)
    (seedInput : SeedInput F (fun a => a ∈ learners) code) : Protocol (signature V) P (symbols 0).toBase where
  executions := fun M => SeedClass.Fast.Rules F T κ B (fun a => a ∈ learners) code (SeedReady.freshTag F) M.history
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
  fair_completion := complete F T κ B participants allP values allV learners code
    exposure stable rows checks clean seedInput

theorem protocol_correct
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (code : Code V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (rows : FixedRowsOn T κ B (fun a => a ∈ learners) code)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : SeedClass.Fast.Clean F)
    (seedInput : SeedInput F (fun a => a ∈ learners) code) (early : OriginalSeedAgreement F T κ B) :
    HBB4.Local.CorrectOn
      (protocol F T κ B participants allP values allV learners code exposure stable rows checks clean seedInput)
      (fun a => a ∈ learners) := by
  refine ⟨?_,?_,?_⟩
  · intro M run env _ _ _ _ edge left right
    exact agreement (freshTag_spec F) early exposure stable participants allP rows run env edge left right
  · intro M _ _ fair b v member quorum unique seen
    exact fair.2.1 b member v ⟨quorum,unique,seen⟩
  · intro M _ _ fair a b v member edge quorum delivery
    exact fair.2.2.1 a b v member edge quorum delivery

theorem protocol_hiding
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (code : Code V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (rows : FixedRowsOn T κ B (fun a => a ∈ learners) code)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : SeedClass.Fast.Clean F)
    (seedInput : SeedInput F (fun a => a ∈ learners) code) :
    (protocol F T κ B participants allP values allV learners code exposure stable rows checks clean seedInput).HidingCompletion :=
  complete_hidden F T κ B participants allP values allV learners code exposure stable rows checks clean

theorem protocol_preserves_seed
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (code : Code V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (rows : FixedRowsOn T κ B (fun a => a ∈ learners) code)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : SeedClass.Fast.Clean F)
    (seedInput : SeedInput F (fun a => a ∈ learners) code) :
    SeedPermissions
      (protocol F T κ B participants allP values allV learners code exposure stable rows checks clean seedInput)
      T κ F := by
  intro w hw A _
  exact ⟨PaddedEcho.run T κ ∅ F,fun _ ht _ _ => .seed ht,rfl,PaddedEcho.run_corr ..,hw⟩

/-- info: 'ModalDistribution.LowerBound.SeedClass.Scoped.Fast.protocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms protocol_correct

theorem protocol_fastGuarantees
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (code : Code V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (rows : FixedRowsOn T κ B (fun a => a ∈ learners) code)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : SeedClass.Fast.Clean F) (seedInput : SeedInput F (fun a => a ∈ learners) code) :
    HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (r := 0)
      (protocol F T κ B participants allP values allV learners code exposure stable rows checks clean seedInput)
      (fun a => a ∈ learners) := by
  constructor
  · intro M rules w hw a v hv
    obtain ⟨label,member⟩ := ofEvent_iff.mp hv
    exact (HubFast.fast_permission_iff hw v).mp (SeedClass.Fast.fast_rule clean rules member label).2
  · intro M rules valid a b v u edge _ left right
    exact fast_agreement clean (freshTag_spec F) exposure stable participants allP rows rules valid edge left right
  · intro M _ _ fair a b v member _ _ quorum delivery p live
    exact fair.2.2.2.1 a b v member quorum delivery p live
  · intro M fair p live t ht author a member v guard
    exact fair.2.2.2.2.1 p live t ht author a member v guard
  · intro M _ fair allLive unique a member v proposed p
    exact fair.2.2.2.2.2 allLive unique a member v proposed p

/-- info: 'ModalDistribution.LowerBound.SeedClass.Scoped.Fast.protocol_fastGuarantees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms protocol_fastGuarantees

end ModalDistribution.LowerBound.SeedClass.Scoped.Fast
