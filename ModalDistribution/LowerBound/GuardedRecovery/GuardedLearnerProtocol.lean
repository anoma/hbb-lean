import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerTerminal

/-! # Ordinary and hiding completion of the guarded recovery rules

`Assumptions` records the checked finite-input hypotheses used by both
completions. Scheduling uses finite argument lists extracted from each
history, so no list of every payload is needed. Both completions retain the
original heterogeneous environment and restricted live theory. With public echoes and fast deliveries present and no
fast delivery in the seed, the completion also meets the fast obligations.
-/

namespace ModalDistribution.LowerBound.GuardedLearner.Completion

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open GuardedLearnerFast.ValuePool (arguments arguments_cover)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

theorem fair_empty (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (learners : List V) (H : History P (signature V).EventType) :
    SeedClass.Fast.Completion.Fair learners (PaddedEcho.run T κ ∅ H) := by
  let M := PaddedEcho.run T κ (∅ : Set P) H
  have absent (w : World P (signature V).EventType) : ¬ ⟪w⟫ ⊨[M] (symbols 0).toBase.live := by
    intro live
    exact (PaddedEcho.run_live T κ ∅ H w).mp live
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro ax member w _
    rcases member with rfl | rfl | ⟨ls,φ,_,rfl⟩ | ⟨ls,φ,_,rfl⟩
    · exact Sat.and_intro M w (fun live => (absent w live).elim)
        (fun live => (absent (finalWorld M w.place) live).elim)
    · exact fun live => (absent w live).elim
    · exact fun _ live => (absent w live).elim
    · exact fun _ live => (absent w live).elim
  · intro _ _ _ _ p live
    exact (absent (finalWorld M p) live).elim
  · intro _ _ _ _ _ _ _ p live
    exact (absent (finalWorld M p) live).elim
  · intro _ _ _ _ _ _ p live
    exact (absent (finalWorld M p) live).elim
  · intro p live
    exact (absent (finalWorld M p) live).elim
  · intro allLive
    obtain ⟨p⟩ : Nonempty P := inferInstance
    exact (absent (finalWorld M p) (allLive p)).elim

variable [DecidableEq P]

structure Assumptions (cfg : Config P V) (A : Hist P V)
    (participants : List P) (learners : List V) : Prop where
  allP : ∀ p, p ∈ participants
  learnerEq : ∀ b, b ∈ cfg.learners ↔ b ∈ learners
  fresh : Fresh cfg
  full : ∀ C, C ∈ cfg.rows
  bound : ∀ b ∈ cfg.learners, cfg.rank b ≤ cfg.ceiling
  exposure : ExposureBased cfg.correlation
  stable : LocalEnvStable cfg.topology cfg.correlation cfg.budget
  anchors : Anchors cfg A
  laws : ∀ live ∈ ExposureSeedFiniteTest.liveLists participants, GuardLaws cfg A live
  seedInput : ∀ d, cfg.seed.member d → ∀ a v, d.event = .some ⟨.deliverSlow,[a,v]⟩ →
    (∃ b ∈ cfg.learners, HonestExposureProvenance.EmptyRelated cfg.correlation a b) →
    PaddedEcho.Proposed d.time v

variable {cfg : Config P V} {A : Hist P V} {participants : List P} {learners : List V}

theorem complete (h : Assumptions cfg A participants learners)
    (M : Model (signature V) P) (rules : Rules cfg M.history)
    (valid : Environment cfg.budget cfg.topology cfg.correlation 0 M)
    (Live : Set P) (sequential : ∀ p ∈ Live, isSequential p M.history.val) :
    ∃ N : Model (signature V) P,
      Rules cfg N.history ∧ SeedClass.Completion.Fair learners N ∧
      (cfg.fast = true → NoFastSeed cfg → SeedClass.Fast.Completion.Fair learners N) ∧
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
    have seedSeen : ∀ d ∈ M.history.val, cfg.seed.member d → ∀ a v,
        d.event = .some ⟨.deliverSlow,[a,v]⟩ →
        (∃ b ∈ cfg.learners, HonestExposureProvenance.EmptyRelated cfg.correlation a b) →
        (∃ p, p ∈ live) → PaddedEcho.Proposed Start.val v := by
      intro d member seed a v label relevant _
      obtain ⟨s,before,proposal⟩ := h.seedInput d seed a v label relevant
      exact ⟨s,subStart s (M.history.time_subset member s before),proposal⟩
    obtain ⟨N,run,fair,fastFair,env,topology,correlation,marks,sub,_,control,proposals,_⟩ :=
      terminal cfg A M.history Start participants h.allP learners h.learnerEq
        h.fresh h.full h.bound h.exposure h.stable h.anchors live (h.laws live listed) rules oldValid
        (fun p hp => sequential p ((spec p).mp hp)) initial (nonempty inhabited)
        (fun w hw _ => subStart w hw) startNew seedSeen
    refine ⟨N,run,fair,fastFair,env,topology.trans valid.2.1.symm,
      correlation.trans valid.2.2.symm,fun p past => (marks p past).trans (spec p),sub,?_⟩
    intro w member fresh
    refine ⟨(spec w.place).mp (control w member fresh).1,?_⟩
    intro v label
    rcases proposals w member v label with old | start
    · exact fresh old
    · exact noProposal w start fresh v label
  · let N := PaddedEcho.run cfg.topology cfg.correlation (∅ : Set P) M.history
    have fair := fair_empty cfg.topology cfg.correlation learners M.history
    refine ⟨N,rules,⟨fair.1,fair.2.1,fair.2.2.1⟩,fun _ _ => fair,oldValid,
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
      Rules cfg N.history ∧ SeedClass.Completion.Fair learners N ∧
      (cfg.fast = true → NoFastSeed cfg → SeedClass.Fast.Completion.Fair learners N) ∧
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
      hidden_initial cfg A M.history h.anchors rules live (arguments M.history) Vis down
        (fun w hw hp => visible w hw ((spec w.place).mp hp))
    have seedSeen : ∀ d ∈ M.history.val, cfg.seed.member d → ∀ a v,
        d.event = .some ⟨.deliverSlow,[a,v]⟩ →
        (∃ b ∈ cfg.learners, HonestExposureProvenance.EmptyRelated cfg.correlation a b) →
        (∃ p, p ∈ live) → PaddedEcho.Proposed Start.val v :=
      fun d member _ a v label _ existsLive =>
        proposed v (arguments_cover M.history d member _ label v (by simp)) existsLive
    obtain ⟨N,run,fair,fastFair,env,topology,correlation,marks,sub,_,control,_,_⟩ :=
      terminal cfg A M.history Start participants h.allP learners h.learnerEq
        h.fresh h.full h.bound h.exposure h.stable h.anchors live (h.laws live listed) rules oldValid
        (fun p hp => sequential p ((spec p).mp hp)) initial (nonempty inhabited) own startNew seedSeen
    refine ⟨N,run,fair,fastFair,env,topology.trans valid.2.1.symm,
      correlation.trans valid.2.2.symm,fun p past => (marks p past).trans (spec p),sub,?_⟩
    intro w member fresh
    exact ⟨(spec w.place).mp (control w member fresh).1,
      fun u before old => oldVisible u ((control w member fresh).2 u before old) old⟩
  · let N := PaddedEcho.run cfg.topology cfg.correlation (∅ : Set P) M.history
    have fair := fair_empty cfg.topology cfg.correlation learners M.history
    refine ⟨N,rules,⟨fair.1,fair.2.1,fair.2.2.1⟩,fun _ _ => fair,oldValid,
      valid.2.1.symm,(PaddedEcho.run_corr ..).trans valid.2.2.symm,?_,fun _ hw => hw,?_⟩
    · intro p past
      refine (PaddedEcho.run_live cfg.topology cfg.correlation ∅ M.history (p,†,past)).trans ?_
      exact ⟨fun impossible => impossible.elim,fun member => (inhabited ⟨p,(spec p).mpr member⟩).elim⟩
    · exact fun _ hw fresh => (fresh hw).elim

/-- info: 'ModalDistribution.LowerBound.GuardedLearner.Completion.complete_hidden'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms complete_hidden

end ModalDistribution.LowerBound.GuardedLearner.Completion
