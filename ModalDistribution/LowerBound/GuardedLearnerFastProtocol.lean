import ModalDistribution.LowerBound.GuardedLearnerProtocol
import ModalDistribution.LowerBound.HeterogeneousPooledFastContracts
import ModalDistribution.LowerBound.SeedTargetAttainment

/-! # The explicit guarded recovery protocol with public fast delivery

The finite continuation guard is used by the concrete local rules. The
proof bundle below records their checked finite-input hypotheses. Ordinary
and hiding completion retain the original heterogeneous environment and
restricted live theory, and the original fast contracts hold.
-/

namespace ModalDistribution.LowerBound.GuardedLearnerFast

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open TopologyDepth.Synthesis (Target Within)
open ExposureSeedProjection
open GuardedLearner (GuardLaws NoFastSeed)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P]

structure Assumptions (cfg : Config P V) (A : Hist P V)
    (participants : List P) (values learners : List V) : Prop where
  allP : ∀ p, p ∈ participants
  learnerEq : ∀ b, b ∈ cfg.learners ↔ b ∈ learners
  fresh : Fresh cfg
  clean : NoFastSeed (cfg.core true)
  bound : ∀ b ∈ cfg.learners, (cfg.core true).rank b ≤ cfg.ceiling
  exposure : ExposureBased cfg.correlation
  stable : LocalEnvStable cfg.topology cfg.correlation cfg.budget
  anchors : GuardedLearner.Completion.Anchors (cfg.core true) A
  laws : ∀ live ∈ ExposureSeedFiniteTest.liveLists participants, GuardLaws (cfg.core true) A live
  seedInput : HonestExposureProvenance.SeedInput cfg.correlation cfg.seed cfg.learners

variable {cfg : Config P V} {A : Hist P V} {participants : List P} {values learners : List V}

theorem Assumptions.core (h : Assumptions cfg A participants values learners) :
    GuardedLearner.Completion.Assumptions (cfg.core true) A participants learners :=
  ⟨h.allP,h.learnerEq,(fresh_iff cfg).mp h.fresh,fun _ => trivial,h.bound,h.exposure,
    h.stable,h.anchors,h.laws,h.seedInput⟩

def protocol (h : Assumptions cfg A participants values learners) :
    Protocol (signature V) P (symbols 0).toBase where
  executions := fun M => Rules cfg M.history
  env := Environment cfg.budget cfg.topology cfg.correlation 0
  fair := SeedClass.Fast.Completion.Fair learners
  fair_sequential := by
    intro M fair p live
    exact thyLive_liveSeq fair.1 (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _) live
  fair_observes := by
    intro M fair p live w hw E label liveW
    have knowledge := thyLive_knowledgeDiamond fair.1 [] (.ofEvent E) (.event E)
      (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _)
    have known : ⟪finalWorld M p⟫ ⊨[M]
        ⤒ᶠ (♢ᶠ↓[[]] ((symbols 0).toBase.live ∧ᶠ .ofEvent E)) := by
      apply (Sat.atEnd ..).mpr
      exact observedAt_iff.mp ⟨w,hw,Sat.and_intro M w liveW (ofEvent_iff.mpr ⟨label,hw⟩)⟩
    obtain ⟨e,he,author,seen⟩ := (Sat.sometime ..).mp (knowledge known live)
    exact ⟨e,he,author,observedAt_iff.mpr seen⟩
  local_closure := by
    intro M all w hw E label
    obtain ⟨N,run,_,_,member⟩ := all w hw E label
    exact run w member E label
  propose_free := by
    intro M N run _ _ w v label added t ht E lab
    rcases (added t).mp ht with old | rfl
    · exact run t old E lab
    · exact .proposal v label
  fair_completion := by
    intro M rules valid Live sequential
    obtain ⟨N,run,_,fair,rest⟩ := GuardedLearner.Completion.complete h.core M ((rules_iff cfg _).mp rules) valid Live
      sequential
    exact ⟨N,(rules_iff cfg _).mpr run,fair rfl h.clean,rest⟩

theorem protocol_correct (h : Assumptions cfg A participants values learners)
    (early : SeedClass.OriginalSeedAgreement cfg.seed cfg.topology cfg.correlation cfg.budget) :
    HBB4.Local.CorrectOn (protocol h) cfg.learners := by
  refine ⟨?_,?_,?_⟩
  · intro M run valid _ _ _ _ edge left right
    exact GuardedLearner.agreement h.core.fresh
      ((GuardedLearner.seedAgreement_ofHistory_iff ..).mpr early) h.exposure h.stable participants
      h.allP ((rules_iff cfg _).mp run) valid edge left right
  · intro M _ _ fair b v member quorum unique seen
    exact fair.2.1 b ((h.learnerEq b).mp member) v ⟨quorum,unique,seen⟩
  · intro M _ _ fair a b v member edge quorum delivery
    exact fair.2.2.1 a b v ((h.learnerEq b).mp member) edge quorum delivery

theorem protocol_hiding (h : Assumptions cfg A participants values learners) :
    (protocol h).HidingCompletion := by
  intro M rules valid Live Vis sequential down visible
  obtain ⟨N,run,_,fair,rest⟩ := GuardedLearner.Completion.complete_hidden h.core M
    ((rules_iff cfg _).mp rules) valid Live Vis sequential down visible
  exact ⟨N,(rules_iff cfg _).mpr run,fair rfl h.clean,rest⟩

theorem protocol_preserves_seed (h : Assumptions cfg A participants values learners) :
    SeedPermissions (protocol h) cfg.topology cfg.correlation cfg.seed := by
  intro w member E _
  exact ⟨PaddedEcho.run cfg.topology cfg.correlation ∅ cfg.seed,
    fun _ inside _ _ => .seed inside,rfl,PaddedEcho.run_corr ..,member⟩

theorem protocol_fastGuarantees (h : Assumptions cfg A participants values learners) :
    HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (protocol h) cfg.learners := by
  have guardSafe (H : Hist P V) (a v : V) (guarded : cfg.guarded H a v) :
      SeedFamilySafety.Safe (cfg.core true).seed H cfg.topology cfg.correlation cfg.budget a v := by
    obtain ⟨live,listed,_⟩ :=
      ExposureSeedFiniteTest.liveLists_complete participants h.allP (∅ : Set P)
    exact (h.laws live listed).safe H a v guarded
  constructor
  · intro M rules w possible a v delivery
    exact GuardedLearner.fast_backward h.clean ((rules_iff cfg _).mp rules) possible delivery
  · intro M rules valid a b v u edge safe left right
    exact GuardedLearner.agreementFast h.core.fresh h.clean guardSafe h.exposure h.stable participants
      h.allP ((rules_iff cfg _).mp rules) valid edge safe left right
  · intro M _ _ fair a b v member _ _ quorum delivery p pLive
    exact fair.2.2.2.1 a b v ((h.learnerEq b).mp member) quorum delivery p pLive
  · intro M fair p pLive t member author a target v echoes
    exact fair.2.2.2.2.1 p pLive t member author a ((h.learnerEq a).mp target) v echoes
  · intro M _ fair allLive unique a target v proposed p
    exact fair.2.2.2.2.2 allLive unique a ((h.learnerEq a).mp target) v proposed p

theorem seed_target_attained (h : Assumptions cfg A participants values learners)
    (nonempty : ∃ M, Environment cfg.budget cfg.topology cfg.correlation 0 M)
    {cap : Nat} {target : Target cfg.topology} (witness : SeedReady.SeedTarget cfg.seed cap target) :
    ∃ M ∈ (protocol h).executions, (protocol h).env M ∧ (protocol h).fair M ∧ Within cap target M :=
  SeedTargetAttainment.attained (protocol h) cfg.seed cfg.topology cfg.correlation cfg.budget
    h.exposure h.stable rfl (protocol_preserves_seed h) nonempty witness

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerFast.protocol_fastGuarantees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms protocol_fastGuarantees

end ModalDistribution.LowerBound.GuardedLearnerFast
