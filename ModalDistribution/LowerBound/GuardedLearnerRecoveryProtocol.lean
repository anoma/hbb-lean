import ModalDistribution.LowerBound.GuardedLearnerProtocol
import ModalDistribution.LowerBound.GuardedLearnerRecoveryRules
import ModalDistribution.LowerBound.SeedTargetAttainment

/-! # The explicit guarded recovery protocol

The finite continuation guard is used by the concrete local rules. The
proof bundle below records their checked finite-input hypotheses. Ordinary
and hiding completion retain the original heterogeneous environment and
restricted live theory.
-/

namespace ModalDistribution.LowerBound.GuardedLearnerRecovery

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open TopologyDepth.Synthesis (Target Within)
open ExposureSeedProjection
open GuardedLearner (GuardLaws)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P]

structure Assumptions (cfg : Config P V) (A : Hist P V)
    (participants : List P) (values learners : List V) : Prop where
  allP : ∀ p, p ∈ participants
  learnerEq : ∀ b, b ∈ cfg.learners ↔ b ∈ learners
  fresh : Fresh cfg
  bound : ∀ b ∈ cfg.learners, cfg.core.rank b ≤ cfg.ceiling
  exposure : ExposureBased cfg.correlation
  stable : LocalEnvStable cfg.topology cfg.correlation cfg.budget
  anchors : GuardedLearner.Completion.Anchors cfg.core A
  laws : ∀ live ∈ ExposureSeedFiniteTest.liveLists participants, GuardLaws cfg.core A live
  seedInput : HonestExposureProvenance.SeedInput cfg.correlation cfg.seed cfg.learners

variable {cfg : Config P V} {A : Hist P V} {participants : List P} {values learners : List V}

theorem Assumptions.core (h : Assumptions cfg A participants values learners) :
    GuardedLearner.Completion.Assumptions cfg.core A participants learners :=
  ⟨h.allP,h.learnerEq,(fresh_iff cfg).mp h.fresh,fun _ => trivial,h.bound,h.exposure,
    h.stable,h.anchors,h.laws,h.seedInput⟩

def protocol (h : Assumptions cfg A participants values learners) :
    Protocol (signature V) P (symbols 0).toBase where
  executions := fun M => Rules cfg M.history
  env := Environment cfg.budget cfg.topology cfg.correlation 0
  fair := SeedClass.Completion.Fair learners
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
    obtain ⟨N,run,fair,_,rest⟩ := GuardedLearner.Completion.complete h.core M
      ((rules_iff cfg _).mp rules) valid Live sequential
    exact ⟨N,(rules_iff cfg _).mpr run,fair,rest⟩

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
    exact fair.2.2 a b v ((h.learnerEq b).mp member) edge quorum delivery

theorem protocol_hiding (h : Assumptions cfg A participants values learners) :
    (protocol h).HidingCompletion := by
  intro M rules valid Live Vis sequential down visible
  obtain ⟨N,run,fair,_,rest⟩ := GuardedLearner.Completion.complete_hidden h.core M
    ((rules_iff cfg _).mp rules) valid Live Vis sequential down visible
  exact ⟨N,(rules_iff cfg _).mpr run,fair,rest⟩

theorem protocol_preserves_seed (h : Assumptions cfg A participants values learners) :
    SeedPermissions (protocol h) cfg.topology cfg.correlation cfg.seed := by
  intro w member E _
  exact ⟨PaddedEcho.run cfg.topology cfg.correlation ∅ cfg.seed,
    fun _ inside _ _ => .seed inside,rfl,PaddedEcho.run_corr ..,member⟩

theorem seed_target_attained (h : Assumptions cfg A participants values learners)
    (nonempty : ∃ M, Environment cfg.budget cfg.topology cfg.correlation 0 M)
    {cap : Nat} {target : Target cfg.topology} (witness : SeedReady.SeedTarget cfg.seed cap target) :
    ∃ M ∈ (protocol h).executions, (protocol h).env M ∧ (protocol h).fair M ∧ Within cap target M :=
  SeedTargetAttainment.attained (protocol h) cfg.seed cfg.topology cfg.correlation cfg.budget
    h.exposure h.stable rfl (protocol_preserves_seed h) nonempty witness

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerRecovery.protocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms protocol_correct

end ModalDistribution.LowerBound.GuardedLearnerRecovery
