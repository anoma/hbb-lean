# Finite exposure optimum: continued investigation

## Goal and fixed conventions

Resolve the remaining questions in `docs/delivery-invariant-depth.md`: exact
computability of the original slow minimax on finite exposure tables, effective
construction of an optimal protocol with the requested fast contracts, and
binary-payload sufficiency for that class. Keep the exact original environment,
individual budgets, hiding completion, original ThyLive, one protocol for all
targets, and existential one-proposal target latency. An environment evaluator
or another example alone does not resolve these questions.

## Current approaches

1. Derive the order of correlation relations induced by admissible sequential
   profiles, including observer independence. Use this to control projections.
2. Prove the exact effect of deep null observations on compatibility with a
   finite family of early decision cones. Use the resulting finite constraints
   to analyze possible completion rules.
3. Derive complete depth-two and depth-three classifications at zero budget,
   then determine which parts extend to changing correlation profiles.
4. Construct a value-generic protocol transformation preserving the exact
   target cap, or produce an exposure-only payload separation.
5. Prove a complete effective rule-construction theorem or an impossibility
   reduction inside this class. Do not substitute current-correlation checks
   for checks against hidden histories that can expose participants.

## Completion criteria

- [ ] An exact terminating algorithm and complexity bound, or a valid
  exposure-preserving undecidability reduction.
- [ ] Runnable optimum rules with all requested contracts, or a separate
  effective-compiler obstruction.
- [ ] An exact binary-payload transfer theorem or an exposure-only separation.
- [ ] Independent review and full integrated Lean build of every new claim.
- [ ] Updated documentation accurately distinguishes completed endpoints from
  intermediate lemmas.
- [ ] A new archive named update 04; update 03 remains unchanged.

## Verified intermediate results

The working modules `ExposureProfileOrder.lean`, `ExposureSeedExtension.lean`
and `DepthTwoQuorumObstruction.lean` provide correlation-profile order,
compatibility invariance after deep null observations, and a necessary
proposer/deliverer intersection condition. These are intermediate results;
none is marked as resolving the completion criteria above.

## Checked endpoint for the constant-total subclass

The finite witness normalization, full protocol conjugation, finite seed
tests, explicit seed-ready completion, exact finite optimizer and protected
list extension are complete. `FiniteExposureSynthesis.constant_total` attains
the original optimum with an executable compiler, original individual-budget
environment, hiding completion, `ThyLive`, `FastGuarantees`, and a separate
all-live one-proposal honest fast witness at depth three. The fast witness
uses initial startup announcements; the scored slow witness still has the
original `AfterProposal` condition. The exact recursive search-size formula
and the uniform-quorum depth-two classification are checked.

The whole requested exposure class is not marked complete: changing rows,
exposure-only binary sufficiency and extension of the optimum compiler to
infinitely many values remain open. The new zero-budget row theorem reduces
admitted correlations to a fixed partial equivalence relation; the
class-specific compiler and its completeness proof are the next work.


## Update 05 checkpoint

The fixed-admitted-row optimizer is complete and integrated. The finite
scope check, exact cap decision, successful bound-four search, actual compiled
fast protocol, and specified-author fast-depth-three witness are kernel checked.
The entire original correlation program and budget environment are retained.
All-zero budgets pass the check. Remaining research: changing admitted rows,
exposure-only binary sufficiency, and an exact infinite-payload optimizer.
See [the new result](../../static-exposure-depth.md).

## Update 06 checkpoint

- Completed exact finite synthesis for fixed protected and coded rows; unrelated unprotected rows may change.
- Completed automatic entry point with zero budgets only on protected learners.
- Completed actual-output fast compiler and specified-author honest depth-three fast witnesses.
- Checked a two-participant example satisfying the original stability/environment assumptions that passes the scoped check and fails the all-row check.
- Added cut-transfer finite summaries and pair-locality of seed completion tests as supporting results.
- Still open: exact general changing-protected-row synthesis and exposure-only binary/infinite-payload sufficiency.


## Update 07: changing exposure rows

- Checked exact finite continuation records and arbitrary finite extension simulation.
- Checked representative exploration and finite greatest-fixed-point guard.
- Checked original-protocol necessity and full finite normalization completeness.
- Checked guarded ranked recovery, ordinary and hiding completion, all target attainment.
- Checked combined public fast rules and all five original fast contracts.
- Checked finite optimizer, matching universal lower bound and original-score equality.
- Checked actual output execution/action evaluators and representative raw-size bounds. Full root build succeeded: 472 jobs, no warnings; source/link/archive audits accompany the release.
- Open: exposure-only binary/infinite-value sufficiency; general one-proposal fast depth three.


## Update 08

- [x] Project causal histories while fixing retained seed tuples and preserving sequential participants.
- [x] Simulate arbitrary extensions and canonical normalizations between different anchor graphs.
- [x] Preserve continuation checks when adding seed tuples without new slow deliveries.
- [x] Prune unused target cones and prove unary provenance for relevant seed decisions.
- [x] Add fresh initial announcements and prove the full continuation guard before public echoes.
- [x] Retain the original exact slow optimum and original contracts in the same executable protocol with a one-proposal honest depth-three fast witness.
- [x] Extend pairwise completion locality to changing rows for one fixed witness family.
- [ ] Prove exposure-only binary sufficiency or construct an exposure counterexample.
- [ ] Settle exact optimal compilation for infinitely many proposable values.


## Update 09

- [x] Normalize selected witnesses to protected unary payload histories, without assuming unselected targets.
- [x] Encode actual authors, labels, causal membership, raw-list equality and ordered roots by a finite diagram.
- [x] Extract a same-diagram coherent triple with an explicit arithmetic bound.
- [x] Construct actual finite unary copies and transfer pair acceptance to their own continuation graphs.
- [x] Prove a cutoff on scored payload targets while preserving full ambient correctness and proposal freedom.
- [x] Implement exact reduced depth search and recover the original executable optimal slow/fast protocol.
- [x] Generalize completion scheduling to per-history finite value pools and local safety to arbitrary hereditary seed families with finite actual-row codes.
- [ ] Prove two-payload sufficiency or an exposure-only separation.
- [ ] Assemble effective countable clone generation, a finite infinite-family guard evaluator, and exact infinite-payload completion/compiler.
