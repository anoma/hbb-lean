import ModalDistribution.LowerBound.HBB4Analysis.LocalCompletion
import ModalDistribution.LowerBound.Recovery.OwnVoteWitness

/-!
# On fuse topologies the last-tuple rules are one level slower than necessary

`LocalThreeAcceptors.lean` shows that the depth of the last-tuple rules is
optimal when no correlation row changes. This file records that the same is not
true once rows can change. On the finite fuse topology with budget `B ≥ 1`:

* every slow delivery of the last-tuple rules has depth at least `B + 4`
  (`BudgetDepth.slow_delivery_depth`; it follows from the backward rules);
* the own-vote recovery protocol of `OwnVoteRecovery.lean`, on the same topology,
  is correct, has hiding completion, uses the same communication assumptions
  (`ThyLive`), and delivers at depth `B + 3` in a fair execution with a single
  proposal and exactly the main quorum live (`OwnVoteRecovery.finite_depth_tight`).

`B + 3` is also the lower bound for every protocol on this topology
(`fuse_depth_lower_bound_proposal`), so the gap is exactly one level.
-/

namespace ModalDistribution.LowerBound.HBB4.Local

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth ModalDistribution.LowerBound.BudgetDepth.Rounds
open scoped Formula PreHistory

/-- **The gap on fuse topologies.** With budget `B ≥ 1` the last-tuple rules never
deliver slowly below depth `B + 4`, while another correct protocol with hiding
completion on the same topology delivers at depth `B + 3`. -/
theorem fuse_gap (B : Nat) (hB : 1 ≤ B) :
    (∀ M ∈ (finiteProtocol B).executions, ∀ d ∈ M.history.val, ∀ l v : Fin (B + 3),
      (⟪d⟫ ⊨[M] (symbols B).deliverSlow l v) → B + 4 ≤ worldDepth d) ∧
    (OwnVoteRecovery.finiteProtocol B hB).Correct ∧
    (OwnVoteRecovery.finiteProtocol B hB).HidingCompletion ∧
    ∃ M ∈ (OwnVoteRecovery.finiteProtocol B hB).executions,
      (OwnVoteRecovery.finiteProtocol B hB).env M ∧
      (OwnVoteRecovery.finiteProtocol B hB).fair M ∧
      UniqueOccurrence M (symbols (B - 1)).propose ∧
      ∃ d ∈ M.history.val,
        (⟪d⟫ ⊨[M] (symbols (B - 1)).deliverSlow
          ((finiteParams B).g 0) ((finiteParams B).g 0)) ∧
        UsesOnly (finiteParams B).Q d ∧ HonestCone d ∧ worldDepth d = B + 3 := by
  refine ⟨?_, OwnVoteRecovery.finiteProtocol_correct B hB,
    OwnVoteRecovery.finiteProtocol_hidingCompletion B hB, ?_⟩
  · intro M hM d hd l v hdel
    exact slow_delivery_depth (σ := symbols B) hM (M.time_le_of_mem hd) hdel
  · obtain ⟨M, hM, he, hf, _, hU, _, d, hd, hdel, hQ, hhon, _, hdepth⟩ :=
      OwnVoteRecovery.finite_depth_tight B hB
    exact ⟨M, hM, he, hf, hU, d, hd, hdel, hQ, hhon, hdepth⟩

end ModalDistribution.LowerBound.HBB4.Local
