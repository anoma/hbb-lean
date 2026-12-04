# Questions on the best delivery depth of each topology

These questions are answered in [`effective-topology-depth.md`](effective-topology-depth.md). For correlation rules that may depend on the history, no computable formula, effective optimal protocol or decidable speed-up test exists. For correlation given by a finite exposure table the optimum is computable; see [`changing-exposure-depth.md`](changing-exposure-depth.md) and [`depth-gap.md`, Section 1.4](depth-gap.md#14-finite-exposure-tables-exact-computation).

The current results give a protocol that reaches `B + 3` on every topology whose correlation ignores deliveries. That is the worst case within that group, since the fuse topologies need `B + 3`, but it is not the best depth on each topology. They also prove that a best protocol exists for each single topology, but only by a test over all finite runs, so it cannot be run and its depth cannot be read off. The next step is a formula for the best depth of a given topology, and one explicit protocol that reaches that depth on every topology. With both, the answer reads "this protocol is optimal on every topology, and its latency is this formula."

## What is already known

`docs/topology-depth.md` fixes how a single topology is scored. Fix a topology `T`, a correlation rule `κ` and budgets `B`. A *target* is a learner `a`, a value `v`, a quorum `Q` of `a`, and a deliverer `q ∈ Q` such that `Q` has another member. Each target is scored by the shallowest depth of a slow delivery in an honest good-case run that uses only `Q`, with exactly `Q` live and one proposal. A protocol is scored by its worst target. The instance optimum `D*(T, κ, B)` is the best such score over all correct protocols that have hiding completion. One protocol must serve every target at once.

These results are proved:

| Topology | `D*` | Lean |
|---|---|---|
| Star: participant `0` is in every quorum (minimal quorums `{0,1}` and `{0,2}`), budget 0 or 1 | 2 | `TopologyDepth.Star.exact`; `TopologyDepth.Star.Exposure.optimum_two` |
| Three acceptors, any two form a quorum, correlation never changes (`B = 0`), two values | 4 | `TopologyDepth.Synthesis.Zero.tri_optimum_four` |
| Fuse topology with `B + 1` fuses, `B ≥ 1` | `B + 3` | `fuse_depth_lower_bound_proposal` with `Local.fuse_gap` |
| Any exposure-based instance with `B ≥ 1` | Between 2 and `B + 3` | `TopologyDepth.Synthesis.optimum_of_exposure` |
| Any stable instance with `B = 0` | 2, 3 or 4 | `TopologyDepth.Synthesis.Zero.optimum` |

The seven-learner crossed-fuse topology is a further data point with only an upper bound. Frozen-row recovery delivers there at depth 4 with one realized correlation change (`FrozenRecovery.Concrete.Crossed.exact_one_change`). No lower bound on that topology is proved.

The budget `B` alone does not determine `D*`. The star has `B = 1` and `D* = 2`, while the fuse topology with `B = 1` has `D* = 4`. The difference comes from the quorum system: on the star, the adversary can never avoid participant `0`.

## Questions

### 1. A formula for the best depth

Give `D*(T, κ, B)` as an explicit function of the quorum system, the correlation rule and the budgets, computable for finite instances. It must reproduce every value in the table above.

The test in `TopologyDepth.Synthesis.iff_protocol` decides feasibility at each depth, but it ranges over unbounded finite histories. The question asks for a quantity that can be read off the instance, for example from the intersection structure of quorums and how correlation changes when participants are exposed.

If no such formula exists, prove that instead. Examples would be that `D*` is uncomputable on the exposure-based class, or that computing it is hard. In that case, give the best computable upper and lower bounds and the instances where they differ.

### 2. One protocol that reaches the formula everywhere

Give one explicit protocol, built from `(T, κ, B)`, that delivers at `D*(T, κ, B)` for every target on every topology where HBB4CLocal works. It must keep everything the current combined protocol has:

- `Local.CorrectOn`, hiding completion and the original `ThyLive`;
- the original environment, with per-learner budgets;
- infinitely many values, and HBB4CLocal's fast path.

The current recovery protocol does not meet this: it delivers at `B + 3` on the star, where 2 is possible. A protocol obtained only from the existence proof in `Synthesis.iff_protocol` does not count either. The point is a rule set that can be read and run.

### 3. A matching lower bound on each topology

For each instance, prove that no correct protocol with hiding completion has a worst target below the formula of question 1. Today the lower bound holds only on the fuse topologies and on three acceptors. Questions 1 and 3 together say that the formula equals `D*`.

### 4. Exactly where the speed-up fails

The combined protocol saves a step whenever the correlation rule is unchanged by rewriting delivery labels (`FrozenRecovery.Concrete.DeliveryInvariant.Invariant`). On the matching clock, which reads delivery depth, the step cannot be saved. This invariance is shown to be sufficient, not necessary.

Give a condition on the correlation rule that is both necessary and sufficient for `D*` to fall below HBB4CLocal's depth. Alternatively, extend the formula of question 1 to correlation rules that read deliveries, so that the matching clock's `B + 4` comes out of it.

## Scope

Keep the conventions of the current results:

- latency is the depth of an existential good-case run, as defined above;
- the guarantees are `Local.CorrectOn` for a finite list of protected learners;
- the network assumption is hiding completion with the original `ThyLive`.

If an answer needs a different convention, state the change and why it is needed.
