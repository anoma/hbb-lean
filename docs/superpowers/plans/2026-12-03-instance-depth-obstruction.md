# Instance depth and effective optimality

## Goal and fixed interface

Answer the four follow-up questions in the existing target/minimax interface.
Keep the original standard environment, protected-learner correctness, hiding
completion and restricted `ThyLive`. Do not identify an unbounded semantic
synthesis criterion with an algorithm. For computational claims distinguish a
finite truth table for an exposure rule from a finite program evaluating a
history-dependent rule.

## Work and verification

1. Construct a uniform, total computable history-dependent correlation family.
   Test whether bounded simulation in the hiding clock separates depth at most
   four from depth five while preserving the old generic stability hypotheses.
   Check the reduction in Lean before claiming undecidability.
2. Prove the original local protocol's all-target depth `B+4` upper bound at an
   arbitrary constant budget. Use it to attain the reduction's lower branch.
3. Derive the consequences for a computable depth formula, an effective optimal
   protocol compiler and a decidable strict-speedup condition. State exactly
   which computational model the consequences address.
4. Prove an instance lower bound for the repaired crossed-fuse topology if the
   three-quorum hiding argument applies. Compare it with its existing upper
   bound; do not extrapolate an unproved exposure-class formula.
5. Construct a fast-enabled compulsory-signer protocol with finite protected
   learners and arbitrary application values, retaining exact depth two.
6. Independently review the reduction and the operational interpretation of the
   compiler argument. Run all new Lean modules and the full project, add guarded
   axiom audits, update the depth documents and archive the verified project.

## File ownership

- Root: `TopologyDepthLegacyUpper.lean`, computational consequences, documentation,
  integration and final checks.
- History agent: new generalized clock/reduction modules only.
- Exposure agent: new crossed-topology lower-bound modules only.
- Fast-path agent: new `HubFast` modules only.

## Failure conditions

A bounded simulation in each finite history must terminate independently of the
machine's eventual behavior. Every reduced instance must satisfy the promised
environment and completion conditions. A nonhalting branch must supply one
protocol for all targets. A halting branch must exclude the selected target for
every competing protocol. An impossibility result for history-dependent rules
must not be reported as an impossibility theorem for finite exposure tables.

## Verified outcome

The full project build passed in 245 jobs, including the axiom audit. The
generalized computation clock has exact optimum three on nonhalting inputs and
five on halting inputs, with a total executable evaluator and a finite binary
machine interpreter. The compiler obstruction uses a separately checked early
prefix equivalence and the explicit uniformly-enumerable-permissions assumption.
The crossed topology now has exact optimum four, a principal-quorum topology
has exact optimum three, and the executable hub protocol attains two while
preserving the requested fast contracts and individual-budget environment.
Independent reviews found no proof defects. The finite exposure-table problem
remains outside the proved impossibility theorem's scope; no general formula
for that narrower class is asserted. Full conclusions are recorded in
`docs/effective-topology-depth.md`.
