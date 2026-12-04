# Update 08: exact finite optimum with a depth-three fast witness

**Update 09:** a payload-target cutoff reduces the depth tests and returns
the same final protocol described here.
[New cutoff and remaining payload questions](payload-target-cutoff.md)

The questions are stated in
[`exposure-depth-questions.md`](exposure-depth-questions.md).

The finite-exposure compiler now attains the original optimum and has an
actual all-live, honest fast delivery at depth three with exactly one
proposal world. This closes the fast-witness issue left by update 07.
The same protocol retains the original five fast contracts, hiding
completion, `Local.CorrectOn`, `ThyLive`, correlation table and individual
learner budgets. The input scope is unchanged: finite participants, a finite
value/learner type, an arbitrary protected learner list, original environment
stability and a nonempty original environment.

The headline theorem is
`ChangingExposureStartupOptimum.synthesize_optimal_protocol` in
[ChangingExposureStartupOptimum.lean](../ModalDistribution/LowerBound/ChangingExposureStartupOptimum.lean).
All declaration names in this note have prefix
`ModalDistribution.LowerBound.`.

## Exact outcome and conventions

The computed depth is still the least cap accepted by the update-07 finite
search. The new `synthesize` applies an executable transformation to its
returned seed history and keeps the returned number literally unchanged.
The universal lower bound still quantifies over every original correct
protocol with hiding completion. It does not require competitors to provide
a fast path. [Exact search and lower bound](changing-exposure-depth.md) ·
[Depth-preserving transformation](../ModalDistribution/LowerBound/ChangingExposureStartupOptimum.lean)

One resulting protocol serves every original slow target. Each target still
specifies the protected learner, payload, whole quorum (including every
eligible superset), and designated deliverer. Its fair witness has exactly
that quorum live, one actual proposal, an honest quorum-only slow cone,
the original `AfterProposal`, and depth at most the computed optimum.
No slow target or scoring convention changes.
[Compiled target theorem](../ModalDistribution/LowerBound/ChangingExposureStartupOptimum.lean)

Separately, for every protected learner `a`, payload `v`, proposed author `p`
and fast-delivery author `q`, the same protocol has a fair run satisfying:

- every participant is live and the original `ThyLive` holds;
- exactly one world is a proposal, authored by `p`, with payload `v`;
- `q` authors the original `DeliverFast(a,v)` event;
- that fast-delivery cone is honest and has depth exactly three.

The startup actions are permitted before the proposal is observed. As in
the fast witnesses of updates 04–06, this separate fast witness does not
impose the slow-target `AfterProposal` condition. The slow target score
continues to use it. The precise predicate is `FastWithin`, and the run is
proved by `fast_three`.
[Exact fast predicate and witness](../ModalDistribution/LowerBound/ChangingExposureStartupOptimum.lean)

## The executable transformation

First, `SeedWitnessPruning.prune` selects one checked witness per target and
keeps the union of those exact causal cones. A raw accepted search assignment
can have unused cones, so this pruning step is needed. If a slow decision
in the pruned history is correlated at the empty exposure profile with a
protected learner, every proposal in its cone has its delivered value.
`ChangingExposureWitnessPruning.conditions` proves this provenance property,
preserves every target certificate, and re-establishes all compiler
conditions using the already checked explicit protocol.
[Pruning and provenance](../ModalDistribution/LowerBound/ChangingExposureWitnessPruning.lean)

Second, `ChangingExposureStartup.enrich` adds one initial announcement at
each participant. Its label is a fresh zero-argument vote label; it carries
no proposed payload. The announcements add no slow-delivery tuples. Existing
target deliveries and their predecessor lists are identical before and
after enrichment. The actual compiler then chooses its recovery tags beyond
the enlarged seed's vote labels, so the announcement labels are distinct
from its recovery labels.
[Enrichment and parameters](../ModalDistribution/LowerBound/ChangingExposureStartup.lean) ·
[Fresh-label compiler proof](../ModalDistribution/LowerBound/GuardedLearnerFastCompiler.lean)

The runtime APIs are `synthesize`, `rulesCheck` and `perform` in
`ChangingExposureStartupOptimum`. The first returns the exact depth and the
finite enriched history. The second decides the actual generated protocol's
finite-history execution predicate. The third checks and appends a supplied
proper action. `rulesCheck_spec` and `perform_spec` connect these computations
to the protocol used by the optimality and fast-witness theorems. They do
not query an unknown protocol or a fairness oracle.
[Executable APIs and exact specifications](../ModalDistribution/LowerBound/ChangingExposureStartupOptimum.lean)

## Why the new startup actions preserve completion

The old and enlarged histories have different finite anchor sets. Merely
comparing safety tests on one unchanged state graph would not establish
completion for the enriched protocol.

The proof instead constructs a causal projection fixing the retained seed
tuples. It erases other proper labels to null observations while preserving
authors and the image of each predecessor-membership relation. Distinct
source tuples may acquire the same image. This can increase the set of
sequential participants, but cannot remove a previously sequential
participant. Exposure stability therefore transfers the original environment
and every correlation edge used in the proof.
[Causal projections](../ModalDistribution/LowerBound/SeedCausalProjection.lean) ·
[Environment transfer](../ModalDistribution/LowerBound/SeedCausalEnvironment.lean)

The projection extends over arbitrary added tuples and over the canonical
two-layer live normalization. The source and target normalizations may use
different literal list padding. `FiniteContinuationProjection.Tracking.path`
tracks the smaller-anchor guard through every path of the larger graph.
A rejected guard has a bounded path to an opposing seed delivery, so the
tracked guard rules out rejection when that delivery was retained.
[Path simulation](../ModalDistribution/LowerBound/FiniteContinuationProjection.lean) ·
[Finite failure witness](../ModalDistribution/LowerBound/FiniteContinuationCounterexample.lean)

`FiniteContinuationEnrichment.enrich` consequently proves that adding seed
tuples without adding any proper slow-delivery tuple preserves all
continuation checks. It retains the entire original budget function,
quorum system, correlation table and protected learner list. This theorem
discharges the new startup conditions; they are not an extra acceptance
test imposed on the optimizer.
[Checked enrichment theorem](../ModalDistribution/LowerBound/FiniteContinuationEnrichment.lean)

## Why the fast run has depth three

The designated proposer emits the unique proposal in the initial layer;
every other participant emits its startup announcement. All participants
then emit a public echo after that layer. The chosen receiver delivers fast
after the echo layer. These are depths one, two and three.

Before each echo, every opposing relevant seed cone omits an initial tuple
at every participant. A sequential participant in a graft with that cone
therefore cannot author a tuple of the opposing cone. The original Happy
completion checks then establish safety for every protected learner.
Preserving these exact initial anchor tuples is a successor-closed invariant
of the finite graph, so the proof establishes the full continuation guard,
not just its pointwise safety test.
[Initial-layer guard](../ModalDistribution/LowerBound/FiniteContinuationStartup.lean)

The literal three-layer history satisfies the generated local rules.
Ordinary completion supplies the fair all-live model, preserves the
designated delivery world and its depth, and adds no proposals.
[Literal run and completion](../ModalDistribution/LowerBound/GuardedLearnerFastWitness.lean)

## Progress on the two-value question

The new projection proof also establishes pairwise completion locality for
changing exposure rows. Fix a finite family of hereditary seed histories
covering all slow decisions of `F`, each a subset of `F`. If every pair's
union passes the continuation checks with its own anchors, then the full
history passes them. A Happy-test failure needs one opposing history; a
Cascade-test failure needs a source history and one opposing history.
The exact theorem is `FiniteContinuationPairChecks.checks_of_pairs`.
[Pair theorem](../ModalDistribution/LowerBound/FiniteContinuationPairChecks.lean)

This does **not** settle whether two payloads determine the optimum.
The pair theorem uses one fixed family of witnesses. Binary feasibility may
choose different witnesses for the same payload in different pairwise
comparisons. The missing implication is selection of one common family
meeting all those comparisons at the same depth. Neither binary sufficiency
nor an exposure-based counterexample is proved here.

The exact optimizer therefore still requires a finite list covering the
value/learner type. Its extension to infinitely many proposable values at
the exact instance optimum remains open. The earlier pooled recovery bound
already applies to arbitrary value types, but that bound need not equal the
instance optimum. [Arbitrary-value bound](combined-recovery.md)

## Verification

```sh
lake build
lake build ModalDistribution.LowerBound.ChangingExposureStartupOptimum
python3 scripts/check-update-08.py
```

The audit checks the headline, runtime specifications, projection/enrichment,
finite rejection witness and pair theorem against the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`. No new axiom or proof hole is
introduced. [Axiom audit](../ModalDistribution/AxiomAudit.lean) ·
[Build record](verification-run-update-08.txt) ·
[Source and documentation checks](verification-source-update-08.json)
