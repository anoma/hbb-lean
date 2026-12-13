# Exact finite optimum with a depth-three fast witness

The exact finite-exposure optimizer of
[changing-exposure-depth.md](changing-exposure-depth.md) returns a protocol
that also has an actual all-live, honest fast delivery at depth three with
exactly one proposal. The returned depth, the slow targets and all original
guarantees are unchanged.

The same protocol keeps the five original fast contracts, hiding completion,
`Local.CorrectOn`, `ThyLive`, the correlation table and individual learner
budgets. The input scope is that of the optimizer: finite participants, a
finite value/learner type, an arbitrary protected learner list, original
environment stability and a nonempty original environment. The questions
are stated in [exposure-depth-questions.md](exposure-depth-questions.md).

The headline theorem is
`ChangingExposureStartupOptimum.synthesize_optimal_protocol` in
[ChangingExposureStartupOptimum.lean](../ModalDistribution/LowerBound/ExposureOptimum/ChangingExposureStartupOptimum.lean).
All declaration names in this note have prefix
`ModalDistribution.LowerBound.`.
[payload-target-cutoff.md](payload-target-cutoff.md) computes the same depth
with fewer scored payloads and returns literally the same protocol.

## Exact outcome and conventions

The computed depth is the least cap accepted by the finite search of
[changing-exposure-depth.md](changing-exposure-depth.md). This note's
`synthesize` applies an executable transformation to the returned seed
history and keeps the returned number literally unchanged. The universal
lower bound quantifies over every original correct protocol with hiding
completion; competitors need not provide a fast path.
[Depth-preserving transformation](../ModalDistribution/LowerBound/ExposureOptimum/ChangingExposureStartupOptimum.lean)

One protocol serves every original slow target. Each target specifies the
protected learner, payload, whole quorum (including every eligible superset)
and designated deliverer. Its fair witness has exactly that quorum live, one
actual proposal, an honest quorum-only slow cone, the original
`AfterProposal`, and depth at most the computed optimum.

Separately, for every protected learner `a`, payload `v`, proposer `p` and
fast-delivery author `q`, the same protocol has a fair run satisfying:

- every participant is live and the original `ThyLive` holds;
- exactly one world is a proposal, authored by `p`, with payload `v`;
- `q` authors the original `DeliverFast(a,v)` event;
- that fast-delivery cone is honest and has depth exactly three.

The startup actions are permitted before the proposal is observed, so this
fast run does not satisfy the slow-target `AfterProposal` condition; the slow
target score still uses it. The predicate is
`ChangingExposureStartupOptimum.FastWithin`, and the run is proved by
`ChangingExposureStartupOptimum.fast_three`.

## The executable transformation

First, `SeedWitnessPruning.prune` selects one checked witness per target and
keeps the union of those exact causal cones. A raw accepted search assignment
can have unused cones, so pruning is needed. If a slow decision in the pruned
history is correlated at the empty exposure profile with a protected learner,
every proposal in its cone has its delivered value.
`ChangingExposureWitnessPruning.conditions` proves this provenance property,
preserves every target certificate, and re-establishes all compiler
conditions.
[Pruning and provenance](../ModalDistribution/LowerBound/ExposureOptimum/ChangingExposureWitnessPruning.lean)

Second, `ChangingExposureStartup.enrich` adds one initial announcement at
each participant. Its label is a fresh zero-argument vote label carrying no
payload. The announcements add no slow-delivery tuples. Existing target
deliveries and their predecessor lists are identical before and after
enrichment. The compiler chooses its recovery tags beyond the enlarged seed's
vote labels, so announcement labels are distinct from recovery labels.
[Enrichment and parameters](../ModalDistribution/LowerBound/ExposureOptimum/ChangingExposureStartup.lean) ·
[Fresh-label compiler proof](../ModalDistribution/LowerBound/GuardedRecovery/GuardedLearnerFastCompiler.lean)

The runtime functions are `ChangingExposureStartupOptimum.synthesize`,
`rulesCheck` and `perform`. The first returns the exact depth and the finite
enriched history. The second decides whether a finite history is permitted by
the generated protocol. The third checks and appends a supplied proper
action. `rulesCheck_spec` and `perform_spec` connect these computations to
the protocol used by the optimality and fast-witness theorems. They do not
query an unknown protocol or a fairness oracle.

## Why the startup actions preserve completion

The original and enriched histories have different finite anchor sets, so
comparing safety tests on one state graph would not establish completion for
the enriched protocol.

The proof instead constructs a causal projection fixing the retained seed
tuples. It erases other proper labels to null observations while preserving
authors and the image of each predecessor-membership relation. Distinct
source tuples may acquire the same image. This can enlarge the set of
sequential participants but never removes one. Exposure stability therefore
transfers the original environment and every correlation edge used in the
proof.
[Causal projections](../ModalDistribution/LowerBound/ContinuationKernel/SeedCausalProjection.lean) ·
[Environment transfer](../ModalDistribution/LowerBound/ContinuationKernel/SeedCausalEnvironment.lean)

The projection extends over arbitrary added tuples and over the canonical
two-layer live normalization; source and target normalizations may use
different literal list padding. `FiniteContinuationProjection.Tracking.path`
tracks the smaller-anchor guard through every path of the larger graph.
A rejected guard has a bounded path to an opposing seed delivery, so the
tracked guard rules out rejection when that delivery was retained.
[Path simulation](../ModalDistribution/LowerBound/ContinuationKernel/FiniteContinuationProjection.lean) ·
[Finite failure witness](../ModalDistribution/LowerBound/ContinuationKernel/FiniteContinuationCounterexample.lean)

`FiniteContinuationEnrichment.enrich` consequently proves that adding seed
tuples without adding any proper slow-delivery tuple preserves all
continuation checks. It keeps the whole budget function, quorum system,
correlation table and protected learner list. This theorem discharges the
startup conditions; they are not an extra acceptance test of the optimizer.
[Enrichment theorem](../ModalDistribution/LowerBound/ContinuationKernel/FiniteContinuationEnrichment.lean)

## Why the fast run has depth three

The designated proposer emits the unique proposal in the initial layer;
every other participant emits its startup announcement. All participants
then emit a public echo. The chosen receiver delivers fast after the echo
layer. These are depths one, two and three.

Before each echo, every opposing relevant seed cone omits an initial tuple
at every participant. A sequential participant in a graft with that cone
therefore cannot author a tuple of the opposing cone. The original Happy
completion checks then establish safety for every protected learner.
Preserving these exact initial anchor tuples is a successor-closed invariant
of the finite graph, so the proof establishes the full continuation guard,
not just its pointwise safety test.
[Initial-layer guard](../ModalDistribution/LowerBound/ContinuationKernel/FiniteContinuationStartup.lean)

The literal three-layer history satisfies the generated local rules.
Ordinary completion supplies the fair all-live run, keeps the designated
delivery world and its depth, and adds no proposals.
[Literal run and completion](../ModalDistribution/LowerBound/GuardedRecovery/GuardedLearnerFastWitness.lean)

## Pairwise locality of the continuation checks

The projection proof also gives pairwise locality for changing exposure
rows. Fix a finite family of hereditary seed histories covering all slow
decisions of `F`, each a subset of `F`. If the union of every pair passes the
continuation checks with its own anchors, the full history passes them. A
Happy-test failure needs one opposing history; a Cascade-test failure needs a
source history and one opposing history. The theorem is
`FiniteContinuationPairChecks.checks_of_pairs`.
[Pair theorem](../ModalDistribution/LowerBound/ContinuationKernel/FiniteContinuationPairChecks.lean)

This does not show that two payloads determine the optimum. The pair theorem
uses one fixed family of witnesses, while binary feasibility may choose
different witnesses for the same payload in different pairs. Selecting one
common family meeting all pairs at the same depth is the missing step. That
question, and exact compilation for infinitely many payloads, are open for
general exposure tables and settled for constant total correlation with one
shared quorum system; see the open questions in
[payload-target-cutoff.md](payload-target-cutoff.md).

## Verification

```sh
lake build
lake exe axiom-audit
```

`lake exe axiom-audit` checks that every declaration in the library depends
only on `propext`, `Classical.choice` and `Quot.sound`, so it rejects `sorry`
and custom axioms.
