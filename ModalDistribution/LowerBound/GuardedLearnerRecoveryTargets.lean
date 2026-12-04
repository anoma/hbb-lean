import ModalDistribution.LowerBound.GuardedLearnerRecoveryProtocol
import ModalDistribution.LowerBound.SeedTargetAttainment

/-! # Exact seed-target latency for dynamic guarded recovery -/

namespace ModalDistribution.LowerBound.GuardedLearnerRecovery

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment)
open TopologyDepth.Synthesis (Target Within)

variable {P V : Type} [Nonempty P] [DecidableEq P]
variable {cfg : Config P V} {A : Hist P V} {participants : List P} {values learners : List V}

theorem seed_target_attained (h : Assumptions cfg A participants values learners)
    (nonempty : ∃ M, Environment cfg.budget cfg.topology cfg.correlation 0 M)
    {cap : Nat} {target : Target cfg.topology} (witness : SeedReady.SeedTarget cfg.seed cap target) :
    ∃ M ∈ (protocol h).executions, (protocol h).env M ∧ (protocol h).fair M ∧ Within cap target M :=
  SeedTargetAttainment.attained (protocol h) cfg.seed cfg.topology cfg.correlation cfg.budget
    h.exposure h.stable rfl (protocol_preserves_seed h) nonempty witness

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerRecovery.seed_target_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seed_target_attained

end ModalDistribution.LowerBound.GuardedLearnerRecovery
