import ModalDistribution.LowerBound.GuardedLearnerFastValueInitial
import ModalDistribution.LowerBound.GuardedLearnerFastEmpty

/-! # Guarded recovery with per-history finite payload completion

The local rules and guard laws are unchanged. Scheduling uses finite argument
lists extracted from each history, with no `allV` premise. Ordinary and hiding
completion retain the original heterogeneous environment and `ThyLive`.

This is not yet an infinite-value compiler: `Config.classCode` is the original
global code, `Config.seed` is a finite history, and `Anchors` still requires
all initial proposals in one finite history. Those interfaces are not relaxed
by this module.
-/

namespace ModalDistribution.LowerBound.GuardedLearnerFast.ValuePool

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureSeedProjection
open GuardedLearnerFast.Completion
open ValuePool.Completion
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P]

structure Assumptions (cfg : Config P V) (A : Hist P V)
    (participants : List P) (learners : List V) : Prop where
  allP : ∀ p, p ∈ participants
  learnerEq : ∀ b, b ∈ cfg.learners ↔ b ∈ learners
  fresh : Fresh cfg
  clean : NoFastSeed cfg
  bound : ∀ b ∈ cfg.learners, cfg.rank b ≤ cfg.ceiling
  exposure : ExposureBased cfg.correlation
  stable : LocalEnvStable cfg.topology cfg.correlation cfg.budget
  anchors : Completion.Anchors cfg A
  laws : ∀ live ∈ ExposureSeedFiniteTest.liveLists participants, GuardLaws cfg A live
  seedInput : HonestExposureProvenance.SeedInput cfg.correlation cfg.seed cfg.learners

variable {cfg : Config P V} {A : Hist P V} {participants : List P} {learners : List V}

theorem complete (h : Assumptions cfg A participants learners)
    (M : Model (signature V) P) (rules : Rules cfg M.history)
    (valid : Environment cfg.budget cfg.topology cfg.correlation 0 M)
    (Live : Set P) (sequential : ∀ p ∈ Live, isSequential p M.history.val) :
    ∃ N : Model (signature V) P,
      Rules cfg N.history ∧ SeedClass.Fast.Completion.Fair learners N ∧
      Environment cfg.budget cfg.topology cfg.correlation 0 N ∧
      N.learner = M.learner ∧ corrOf (symbols 0).toBase N = corrOf (symbols 0).toBase M ∧
      (∀ p h, IsLive (symbols 0).toBase N p h ↔ p ∈ Live) ∧
      M.history.val ⊆ N.history.val ∧
      ∀ w ∈ N.history.val, w ∉ M.history.val → w.place ∈ Live ∧
        ∀ v : V, w.event ≠ .some ⟨.propose,[v]⟩ := by
  classical
  obtain ⟨live,listed,spec⟩ := ExposureSeedFiniteTest.liveLists_complete participants h.allP Live
  have oldValid : Environment cfg.budget cfg.topology cfg.correlation 0
      (PaddedEcho.run cfg.topology cfg.correlation ∅ M.history) :=
    ExposureProfileEnvironment.environment_of_sequential_mono h.exposure h.stable valid
      rfl (PaddedEcho.run_corr ..) (fun _ => id)
  by_cases inhabited : ∃ p, p ∈ live
  · obtain ⟨Start,initial,subStart,startNew,noProposal,nonempty⟩ :=
      ordinary_initial cfg A M.history h.anchors rules live
    have seedSeen : ∀ d ∈ M.history.val, d ∈ cfg.seed.val → ∀ a v,
        d.event = .some ⟨.deliverSlow,[a,v]⟩ →
        (∃ b ∈ cfg.learners, HonestExposureProvenance.EmptyRelated cfg.correlation a b) →
        (∃ p, p ∈ live) → PaddedEcho.Proposed Start.val v := by
      intro d member seed a v label relevant _
      obtain ⟨s,before,proposal⟩ := h.seedInput d seed a v label relevant
      exact ⟨s,subStart s (M.history.time_subset member s before),proposal⟩
    obtain ⟨N,run,fair,env,topology,correlation,marks,sub,_,control,proposals,_⟩ :=
      ValuePool.Completion.terminal cfg A M.history Start participants h.allP learners h.learnerEq
        h.fresh h.clean h.bound h.exposure h.stable h.anchors live (h.laws live listed) rules oldValid
        (fun p hp => sequential p ((spec p).mp hp)) initial (nonempty inhabited)
        (fun w hw _ => subStart w hw) startNew seedSeen
    refine ⟨N,run,fair,env,topology.trans valid.2.1.symm,
      correlation.trans valid.2.2.symm,fun p past => (marks p past).trans (spec p),sub,?_⟩
    intro w member fresh
    refine ⟨(spec w.place).mp (control w member fresh).1,?_⟩
    intro v label
    rcases proposals w member v label with old | start
    · exact fresh old
    · exact noProposal w start fresh v label
  · let N := PaddedEcho.run cfg.topology cfg.correlation (∅ : Set P) M.history
    refine ⟨N,rules,fair_empty cfg.topology cfg.correlation learners M.history,oldValid,
      valid.2.1.symm,(PaddedEcho.run_corr ..).trans valid.2.2.symm,?_,fun _ hw => hw,?_⟩
    · intro p past
      refine (PaddedEcho.run_live cfg.topology cfg.correlation ∅ M.history (p,†,past)).trans ?_
      exact ⟨fun impossible => impossible.elim,fun member => (inhabited ⟨p,(spec p).mpr member⟩).elim⟩
    · exact fun _ hw fresh => (fresh hw).elim

theorem complete_hidden (h : Assumptions cfg A participants learners)
    (M : Model (signature V) P) (rules : Rules cfg M.history)
    (valid : Environment cfg.budget cfg.topology cfg.correlation 0 M)
    (Live : Set P) (Vis : Set (World P (signature V).EventType))
    (sequential : ∀ p ∈ Live, isSequential p M.history.val)
    (down : ∀ w ∈ M.history.val, w ∈ Vis → ∀ u, u ≪ w → u ∈ Vis)
    (visible : ∀ w ∈ M.history.val, w.place ∈ Live → w ∈ Vis) :
    ∃ N : Model (signature V) P,
      Rules cfg N.history ∧ SeedClass.Fast.Completion.Fair learners N ∧
      Environment cfg.budget cfg.topology cfg.correlation 0 N ∧
      N.learner = M.learner ∧ corrOf (symbols 0).toBase N = corrOf (symbols 0).toBase M ∧
      (∀ p h, IsLive (symbols 0).toBase N p h ↔ p ∈ Live) ∧
      M.history.val ⊆ N.history.val ∧
      ∀ w ∈ N.history.val, w ∉ M.history.val → w.place ∈ Live ∧
        ∀ u, u ≪ w → u ∈ M.history.val → u ∈ Vis := by
  classical
  obtain ⟨live,listed,spec⟩ := ExposureSeedFiniteTest.liveLists_complete participants h.allP Live
  have oldValid : Environment cfg.budget cfg.topology cfg.correlation 0
      (PaddedEcho.run cfg.topology cfg.correlation ∅ M.history) :=
    ExposureProfileEnvironment.environment_of_sequential_mono h.exposure h.stable valid
      rfl (PaddedEcho.run_corr ..) (fun _ => id)
  by_cases inhabited : ∃ p, p ∈ live
  · obtain ⟨Start,initial,own,startNew,oldVisible,nonempty,proposed⟩ :=
      ValuePool.Completion.hidden_initial cfg A M.history h.anchors rules live (arguments M.history) Vis down
        (fun w hw hp => visible w hw ((spec w.place).mp hp))
    have seedSeen : ∀ d ∈ M.history.val, d ∈ cfg.seed.val → ∀ a v,
        d.event = .some ⟨.deliverSlow,[a,v]⟩ →
        (∃ b ∈ cfg.learners, HonestExposureProvenance.EmptyRelated cfg.correlation a b) →
        (∃ p, p ∈ live) → PaddedEcho.Proposed Start.val v :=
      fun d member _ a v label _ existsLive =>
        proposed v (arguments_cover M.history d member _ label v (by simp)) existsLive
    obtain ⟨N,run,fair,env,topology,correlation,marks,sub,_,control,_,_⟩ :=
      ValuePool.Completion.terminal cfg A M.history Start participants h.allP learners h.learnerEq
        h.fresh h.clean h.bound h.exposure h.stable h.anchors live (h.laws live listed) rules oldValid
        (fun p hp => sequential p ((spec p).mp hp)) initial (nonempty inhabited) own startNew seedSeen
    refine ⟨N,run,fair,env,topology.trans valid.2.1.symm,
      correlation.trans valid.2.2.symm,fun p past => (marks p past).trans (spec p),sub,?_⟩
    intro w member fresh
    exact ⟨(spec w.place).mp (control w member fresh).1,
      fun u before old => oldVisible u ((control w member fresh).2 u before old) old⟩
  · let N := PaddedEcho.run cfg.topology cfg.correlation (∅ : Set P) M.history
    refine ⟨N,rules,fair_empty cfg.topology cfg.correlation learners M.history,oldValid,
      valid.2.1.symm,(PaddedEcho.run_corr ..).trans valid.2.2.symm,?_,fun _ hw => hw,?_⟩
    · intro p past
      refine (PaddedEcho.run_live cfg.topology cfg.correlation ∅ M.history (p,†,past)).trans ?_
      exact ⟨fun impossible => impossible.elim,fun member => (inhabited ⟨p,(spec p).mpr member⟩).elim⟩
    · exact fun _ hw fresh => (fresh hw).elim

def protocol (h : Assumptions cfg A participants learners) :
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
  fair_completion := complete h

theorem protocol_correct (h : Assumptions cfg A participants learners)
    (early : SeedClass.OriginalSeedAgreement cfg.seed cfg.topology cfg.correlation cfg.budget) :
    HBB4.Local.CorrectOn (protocol h) cfg.learners := by
  refine ⟨?_,?_,?_⟩
  · intro M run valid _ _ _ _ edge left right
    exact agreement h.fresh early h.exposure h.stable participants h.allP run valid edge left right
  · intro M _ _ fair b v member quorum unique seen
    exact fair.2.1 b ((h.learnerEq b).mp member) v ⟨quorum,unique,seen⟩
  · intro M _ _ fair a b v member edge quorum delivery
    exact fair.2.2.1 a b v ((h.learnerEq b).mp member) edge quorum delivery

theorem protocol_hiding (h : Assumptions cfg A participants learners) :
    (protocol h).HidingCompletion := complete_hidden h

theorem protocol_preserves_seed (h : Assumptions cfg A participants learners) :
    SeedPermissions (protocol h) cfg.topology cfg.correlation cfg.seed := by
  intro w member E _
  exact ⟨PaddedEcho.run cfg.topology cfg.correlation ∅ cfg.seed,
    fun _ inside _ _ => .seed inside,rfl,PaddedEcho.run_corr ..,member⟩

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerFast.ValuePool.protocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms protocol_correct

end ModalDistribution.LowerBound.GuardedLearnerFast.ValuePool
