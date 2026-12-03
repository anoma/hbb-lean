## The question

`docs/depth-gap.md` (the handoff in `d680477`) asked how deep a slow delivery must be on the fuse topology. HBB4 needs depth `B + 4`, where `B` bounds how often a learner's correlation row changes. The general lower bound gave only `B + 3`. It also rested on an unproved assumption: that every HBB4 run extends to a fair one ("fair completion").

## The answers (all kernel-checked in Lean)

- **On the fuse topology the optimum is `B + 3`, not `B + 4`.** Two protocols reach it:
  - one using the abstract `Protocol` interface (`HBB4.Early.finite_depth_tight`);
  - one that keeps the original `ThyLive` communication rules and hiding completion (`HBB4.OwnVoteRecovery.finite_depth_tight`).

  HBB4's explicit slow-delivery event costs exactly one extra level.
- **HBB4's fair-completion assumption is false.** A 10-world counterexample with two fuses refutes it for every budget `B ≥ 1` (`CompletionAnalysis.lean`). A separately named, repaired fairness theory has a correct finite protocol, so the lower bound is not vacuous (`StableSaturation.lean`). Under that theory, a fair run with exactly a quorum live reaches `B + 4` (`StableWitness.lean`).
- **Does some topology force `B + 4`? It depends on the definition.**
  - Original abstract interface, globally causal correlation: **no.** Every such topology has a correct protocol with an exact `B + 3` witness (`EncodedCausal.Witness.exists_protocol`). Exposure-based topologies get a stronger version in which the environment stays within budget (`Exposure.exact_witness`).
  - Adding hiding completion: **yes, for any chosen depth `N`.** Four participants and two learners suffice. The lower bound is `HidingClockExclusion.Finite.delivery_depth`, and a padded protocol reaches exactly `N` (`PaddedEcho.Clock`). So a "yes" here does not show HBB4 is optimal. Original HBB4 reaches `N = B + 4` on this topology with no completion assumption left open (`HBB4.Clock`).
  - Dropping global causal monotonicity also forces any depth (`EnvironmentFilter`, `PaddedEcho.Filter`).
- **Zero budget (`B = 0`):**
  - Original HBB4 has ordinary and hiding completion on any finite topology with constant total correlation (`ZeroBudgetCompletion`, instance `triProtocol`).
  - A protocol that treats one value specially still delivers at depth 3 (`Asymmetric.fair_depth_three`).
  - The one-fuse witness is impossible at any depth, because its quorum is a single participant.
- **Proposed shortcuts are refuted:**
  - Isaac's "hub follows + drivers" candidate cannot satisfy fair completion (`HBB4.DriverCandidate.no_protocol`).
  - Plain hub-follows and "preferred fast0" break Cascade Termination. Fixed finite certificates with Python checkers show this.

## What is in this PR

- 54 new Lean modules under `ModalDistribution/LowerBound/`, all reachable from the root import. They contain concrete `Protocol` records with completion and correctness proofs for every construction above. `AxiomAudit.lean` checks the headline results with 185 `#guard_msgs` blocks, which allow only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no custom axiom.
- `docs/depth-gap.md` is rewritten from a handoff into the resolution record. `docs/verification.md` maps each result to its Lean names. Six proof notes are in `docs/`.
- Finite certificates in `audits/{hub_follows,preferred_fast0,own_compatible}/`, with checkers in `scripts/`.
- A merge of Isaac's concurrent commit `8340653`. Its `tools/fuse_check` SAT checker is kept. Its hand-argued caveats are replaced by the Lean results. Its README now points to the Lean refutation of the driver candidate.

## Verification

- `lake build`: exit 0, 164 jobs.
- The four certificate checkers listed in `docs/depth-gap.md` §12 exit 0.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

