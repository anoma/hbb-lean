# Delivery-invariant depth computation plan

**Goal:** Answer the four follow-up questions about finite exposure inputs,
delivery-invariant programs, effective optimal protocols, and binary payloads.

**Architecture:** Keep the existing protocol, good-case, completion, and
environment definitions. Investigate finite exposure synthesis separately from
program-based reductions. Add only complete proofs and executable definitions;
do not identify a finite environment test with a finite protocol test.

**Tech stack:** Lean 4.24.0-rc1 and the existing project, without new axioms.

## Constraints

- Preserve one protocol for every target, existential single-proposal latency,
  protected-learner correctness, original ThyLive, and hiding completion.
- Retain the exact original budget function and environment.
- Distinguish the original slow optimum from the stronger fast-preserving
  optimization until a same-depth transfer is proved.
- Hold learner names and topology fixed when discussing payload restriction.
- Every delivered update gets a distinct archive filename.

## Work and checks

- [x] Check why the earlier clock reduction fails delivery invariance.
- [x] Dispatch separate investigations of finite exposure synthesis,
  delivery-invariant reductions, and binary payloads.
- [x] Prove the finite sequential-profile characterization of the exposure
  environment, including arbitrary per-learner budgets.
- [ ] Determine whether the remaining completion obligations admit a finite
  abstraction, or prove an exposure-preserving impossibility result.
- [x] Construct and verify the delivery-invariant program reduction on both branches,
  checking invariance, stability, coherence, bounds, and exact latency.
- [x] Establish a delivery-invariant effective compiler obstruction separately from numerical
  computability; an undecidable optimum alone does not exclude a compiler.
- [x] Prove a delivery-invariant payload counterexample; failure of naive
  noninjective relabeling alone is not a counterexample to equality of optima.
- [ ] Resolve binary-payload sufficiency within the exposure-only class.
- [x] Independently review new claims and run the full Lean build and axiom
  audit after integration.
- [x] Update the question-by-question report and package update 03 with the
  current sources and verification record.

## Review focus

The principal risks are an unproved completion cutoff, a reduction leaving the
stated correlation class, changing learners when restricting payloads,
confusing all-target minimax with one witness, and claiming fast-path equality
from a slow-only optimum. Each claimed result must state its precise scope.

## Verified results and open endpoint

- The integrated build passes with 267 jobs and nineteen new root axiom guards.
- The invariant family has original optimum three exactly for nonhalting and
  four exactly for halting; every generated rule satisfies all promised
  invariances. The c.e. optimal-compiler exclusion is proved separately.
- Every binary payload restriction of a second invariant program admits three,
  while the unrestricted original instance has optimum four. Learner names
  and quorums are retained; the binary environment restriction is explicit.
- Exposure environment validity has an executable finite sequential-profile
  table under original stability and arbitrary individual budgets.
- A sufficient finite abstraction for protocol completion compatibility, or an
  exposure-only undecidability reduction, is still missing. The exact exposure
  optimum, its executable optimal compiler and binary sufficiency are not
  marked resolved. See [the detailed report](../../delivery-invariant-depth.md).

- Review found and closed an old pointwise/all-target fuse citation gap:
  `TopologyDepth.Fuse.finite_optimum` proves the exact original all-target
  optimum B+3 at every positive budget.
