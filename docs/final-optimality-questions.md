# Remaining questions: unbounded payloads and a usable optimum

Answers are in [`remaining-questions-results.md`](remaining-questions-results.md). Both questions are answered for constant total correlation with one shared quorum system. They remain open for correlation that changes with exposure, for constant correlation that is not total, and for learners with different quorum systems.

For every finite exposure table, the best delivery depth can now be computed, and one optimal runnable protocol can be built. Two gaps keep this from being a usable answer for a real deployment.

- **Payloads.** The exact optimizer needs a finite value type. In this formalization learners and payloads share one type, so a deployment with arbitrary payloads is not covered.
- **Cost.** The optimizer is an exhaustive search whose size grows as a tower of exponentials. The only closed-form criterion decides whether the best depth is 2, and only for constant correlation.

These questions ask for both gaps to be closed. Either a positive answer or a proof that none exists would settle each one.

## What is already proved

Conventions are those of [`topology-depth.md`](topology-depth.md). One protocol serves every target, where a target is a protected learner, a payload, a quorum and a designated deliverer. The best depth `D*` is the best worst-target depth over all correct protocols with hiding completion.

- **Exact optimizer for finite types.** For finite participants and a finite value type, take any exposure table satisfying HBB4CLocal's stability assumption with a nonempty environment. A terminating search returns `D*`, which is 2 or more when a target exists. It also returns one runnable protocol that reaches `D*` on every target, with `Local.CorrectOn`, hiding completion, the original `ThyLive`, all five `FastGuarantees`, and an all-live fast delivery at depth 3.
  - `ChangingExposureOptimum.synthesize_optimum` ([`changing-exposure-depth.md`](changing-exposure-depth.md))
  - `ChangingExposureStartupOptimum.synthesize_optimal_protocol` ([`optimal-fast-witness.md`](optimal-fast-witness.md))
- **Payload cutoff.** At a candidate depth `d`, scoring targets for `C(n, ℓ, d)` distinct payloads decides the same question as scoring all of them (`SelectedPayloadCutoff.iff_full`, [`payload-target-cutoff.md`](payload-target-cutoff.md)).
  - `n` is the number of participants and `ℓ` the number of protected learners.
  - The cutoff does not depend on how many values exist.
  - The proof still assumes the value type is finite.
- **Steps toward infinite payloads.** `payload-target-cutoff.md` lists them: finite-pool completion scheduling, a finite code for actual exposure rows, and safety for infinite hereditary seed families. They have not been assembled into a compiler.
- **Upper bound for infinite payloads.** The pooled recovery protocol works for arbitrary value types and gives `max(1, B(a)) + 3` (`HeterogeneousRecovery.Pooled.Run.exists_protocol_of_deliveryInvariant`). This need not equal `D*`.
- **Cost of the search.** The search bound and the cutoff `C(n, ℓ, d)` are towers of exponentials in `n`, `ℓ` and `d` (`ChangingExposureSearchSize`, `FiniteUnaryExtractionSize`).
- **Depth-2 criterion.** With constant correlation, one quorum system shared by every learner and at least two values, `D* = 2` holds exactly when one of the following does (`DepthTwoClassification.Executable.boundaryCheck_iff_optimum_two`):
  - some participant is in every quorum and two quorums meet only there;
  - there are exactly two participants and every quorum is both of them.
- **Exact values known:**

| Topology | `D*` |
|---|---|
| Star | 2 |
| Three participants with principal quorum `{0, 1}` | 3 |
| Three acceptors, any two a quorum | 4 |
| Repaired crossed fuses | 4 |
| Fuse with `B + 1` fuses | `B + 3` |

## Questions

### 1. The optimum and an optimal protocol for infinitely many payloads

Fix finite participants, a finite list of protected learners, a quorum system, budgets, and an exposure-based correlation rule. Payloads come from an infinite type. State the finite description of the correlation rule that the answer needs, for example the rows of the protected learners and the rows related to them.

1. Is `D*` for the infinite type equal to `D*` computed with `C(n, ℓ, d)` payloads, or with any finite number of payloads at least that large? If not, give an instance where they differ.
2. Give a procedure that, from the finite description, outputs runnable rules that reach `D*` on every target for every payload. The rules must have all the guarantees of the finite-type compiler, including the fast path. "Runnable" has the meaning used in [`effective-topology-depth.md`](effective-topology-depth.md): the histories the rules permit can be computably enumerated.

Proving that two payloads suffice is one route to the first part, but it is not required. A cutoff that depends only on `n`, `ℓ` and `d` suffices.

### 2. A characterization that can be used, or a proof that none exists

Answer one of the following.

1. **Positive.** Characterize `D*` in terms of the quorum system, the correlation table and the budgets, and decide it in time that is at most exponential in `n` and `ℓ`. The characterization must reproduce every value in the table above. It is acceptable to begin with constant correlation and a single shared quorum system, where the question is to separate depth 3 from depth 4, as the depth-2 criterion already separates 2 from the rest.
2. **Negative.** Prove a lower bound on the complexity of deciding `D* ≤ d` from a finite exposure table, such as NP-hardness, PSPACE-hardness, or a non-elementary lower bound. The bound must hold already for instances that satisfy HBB4CLocal's stability assumption.

A partial answer is useful if it covers constant correlation: either the full characterization there, or hardness already there.

## Scope

Keep the conventions of the earlier results:

- latency is the depth of an existential good-case run with one proposal, and slow targets require `AfterProposal`;
- the guarantees are `Local.CorrectOn` for the protected learners;
- the network assumption is hiding completion with the original `ThyLive`.

If an answer needs a different convention, state the change and why it is needed.
