import ModalDistribution.LowerBound.GuardedLearnerFastProtocol
import ModalDistribution.LowerBound.HeterogeneousPooledFastContracts

/-! # All original fast contracts for the finite changing-row compiler -/

namespace ModalDistribution.LowerBound.GuardedLearnerFast

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open ExposureSeedSafety
open Completion
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P]
variable {cfg : Config P V} {A : Hist P V} {participants : List P} {values learners : List V}

theorem Assumptions.guard_safe (h : Assumptions cfg A participants values learners)
    (H : Hist P V) (a v : V) (guarded : cfg.guarded H a v) :
    Safe cfg.seed H cfg.topology cfg.correlation cfg.budget a v := by
  obtain ⟨live,listed,_⟩ :=
    ExposureSeedFiniteTest.liveLists_complete participants h.allP (∅ : Set P)
  exact (h.laws live listed).safe H a v guarded

theorem protocol_fastGuarantees (h : Assumptions cfg A participants values learners) :
    HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (protocol h) cfg.learners := by
  constructor
  · intro M rules w possible a v delivery
    exact fast_backward h.clean rules possible delivery
  · intro M rules valid a b v u edge safe left right
    exact agreementFast h.fresh h.clean h.guard_safe h.exposure h.stable participants h.allP
      rules valid edge safe left right
  · intro M _ _ fair a b v member _ _ quorum delivery p pLive
    exact fair.2.2.2.1 a b v ((h.learnerEq b).mp member) quorum delivery p pLive
  · intro M fair p pLive t member author a target v echoes
    exact fair.2.2.2.2.1 p pLive t member author a ((h.learnerEq a).mp target) v echoes
  · intro M _ fair allLive unique a target v proposed p
    exact fair.2.2.2.2.2 allLive unique a ((h.learnerEq a).mp target) v proposed p

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerFast.protocol_fastGuarantees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms protocol_fastGuarantees

end ModalDistribution.LowerBound.GuardedLearnerFast
