import ModalDistribution.LowerBound.SeedReadyTerminal
import ModalDistribution.LowerBound.SeedReadyParameters

/-! # A concrete extension protocol for finite seeds and total correlation

The rule set is the explicit echo/ready layer from `SeedReadyRules`. Its
environment is the original heterogeneous-budget environment. Finite exposure
checks, early/early agreement, and seed input provenance imply ordinary and
hiding completion, the original restricted `ThyLive`, and `Local.CorrectOn`.
-/

namespace ModalDistribution.LowerBound.SeedReady

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureSeedProjection
open Completion
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]
variable [DecidableEq P] [DecidableEq (World P (signature V).EventType)]

theorem complete
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (seedInput : SeedInput F)
    (M : Model (signature V) P)
    (rules : Rules F T κ B (fun a => a ∈ learners) anchor (freshTag F) M.history)
    (valid : Environment B T κ 0 M)
    (Live : Set P) (sequential : ∀ p ∈ Live, isSequential p M.history.val) :
    ∃ N : Model (signature V) P,
      Rules F T κ B (fun a => a ∈ learners) anchor (freshTag F) N.history ∧
      Fair learners N ∧ Environment B T κ 0 N ∧
      N.learner = M.learner ∧ corrOf (symbols 0).toBase N = corrOf (symbols 0).toBase M ∧
      (∀ p h, IsLive (symbols 0).toBase N p h ↔ p ∈ Live) ∧
      M.history.val ⊆ N.history.val ∧
      ∀ w ∈ N.history.val, w ∉ M.history.val → w.place ∈ Live ∧
        ∀ v : V, w.event ≠ .some ⟨.propose,[v]⟩ := by
  obtain ⟨Start,good,visible,new,sub⟩ := SeedClass.Completion.ordinary_initial
    (Step F T κ B (fun a => a ∈ learners) anchor (freshTag F)) F M.history participants allP
    values (fun _ _ v _ => allV v) rules Live
  have oldValid : Environment B T κ 0 (PaddedEcho.run T κ ∅ M.history) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid
      rfl (PaddedEcho.run_corr ..) (fun _ => id)
  obtain ⟨H,ps,frame,fair⟩ :=
    terminal_from_sealed F M.history Start T κ B participants allP values allV learners
      anchor (freshTag F) (freshTag_spec F) exposure stable total checks rules oldValid Live
      sequential good visible (fun w hw old => (new w hw old).1) (by
        intro d hd df a v label _
        obtain ⟨s,hs,proposal⟩ := seedInput d df a v label
        exact ⟨s,sub s (M.history.time_subset hd s hs),proposal⟩)
  refine ⟨_,frame.rules,fair,frame.valid,valid.2.1.symm,frame.valid.2.2.trans valid.2.2.symm,
    frame.marks,frame.old,?_⟩
  intro w hw fresh
  refine ⟨(frame.control w hw fresh).1,?_⟩
  intro v label
  rcases frame.proposals w hw v label with old | start
  · exact fresh old
  · cases (new w start fresh).2.symm.trans label

theorem complete_hidden
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (M : Model (signature V) P)
    (rules : Rules F T κ B (fun a => a ∈ learners) anchor (freshTag F) M.history)
    (valid : Environment B T κ 0 M)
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
      ∀ w ∈ N.history.val, w ∉ M.history.val → w.place ∈ Live ∧
        ∀ u, u ≪ w → u ∈ M.history.val → u ∈ Vis := by
  obtain ⟨Start,good,own,new,oldVisible,proposed⟩ := SeedClass.Completion.hidden_initial
    (Step F T κ B (fun a => a ∈ learners) anchor (freshTag F)) (fun _ v label => .proposal v label)
    F M.history participants allP values (fun _ _ v _ => allV v) rules Live Vis down visible
  have oldValid : Environment B T κ 0 (PaddedEcho.run T κ ∅ M.history) :=
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid
      rfl (PaddedEcho.run_corr ..) (fun _ => id)
  obtain ⟨H,ps,frame,fair⟩ :=
    terminal_from_sealed F M.history Start T κ B participants allP values allV learners
      anchor (freshTag F) (freshTag_spec F) exposure stable total checks rules oldValid Live
      sequential good own (fun w hw old => (new w hw old).1)
      (fun _ _ _ _ v _ live => proposed live v (allV v))
  refine ⟨_,frame.rules,fair,frame.valid,valid.2.1.symm,frame.valid.2.2.trans valid.2.2.symm,
    frame.marks,frame.old,?_⟩
  intro w hw fresh
  exact ⟨(frame.control w hw fresh).1,
    fun u hu old => oldVisible u ((frame.control w hw fresh).2 u hu old) old⟩

def protocol
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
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
  fair_completion := complete F T κ B participants allP values allV learners anchor
    exposure stable total checks seedInput

theorem protocol_correct
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (seedInput : SeedInput F) (early : SeedAgreement F T κ B) :
    HBB4.Local.CorrectOn
      (protocol F T κ B participants allP values allV learners anchor exposure stable total checks seedInput)
      (fun a => a ∈ learners) := by
  refine ⟨?_,?_,?_⟩
  · intro M run env _ _ _ _ _ left right
    exact agreement (freshTag_spec F) early exposure stable participants allP total run env left right
  · intro M _ _ fair b v member quorum unique seen
    exact fair.2.1 b member v ⟨quorum,unique,seen⟩
  · intro M _ _ fair a b v member edge quorum delivery
    exact fair.2.2 a b v member edge quorum delivery

theorem protocol_hiding
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (seedInput : SeedInput F) :
    (protocol F T κ B participants allP values allV learners anchor exposure stable total checks seedInput).HidingCompletion :=
  complete_hidden F T κ B participants allP values allV learners anchor exposure stable total checks

theorem protocol_preserves_seed
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (seedInput : SeedInput F) :
    SeedPermissions
      (protocol F T κ B participants allP values allV learners anchor exposure stable total checks seedInput)
      T κ F := by
  intro w hw A _
  exact ⟨PaddedEcho.run T κ ∅ F,fun _ ht _ _ => .seed ht,rfl,PaddedEcho.run_corr ..,hw⟩

/-- info: 'ModalDistribution.LowerBound.SeedReady.protocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms protocol_correct

end ModalDistribution.LowerBound.SeedReady
