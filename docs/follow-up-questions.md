# Follow-up questions after frozen-row recovery

All six questions are answered in [`depth-gap.md`, Section 1](depth-gap.md#1-what-is-proved) (questions 1–4 in Section 1.1, questions 5–6 in Sections 1.1 and 1.3), with details in [`combined-recovery.md`](combined-recovery.md) and [`topology-depth.md`](topology-depth.md).

Frozen-row recovery shows that a protocol faster than HBB4CLocal exists, so the handoff's outcome 1 is ruled out. It does not yet meet outcome 2, which asks for a protocol that works on every topology HBB4CLocal works on. The new protocol covers only exposure-based correlations, one budget shared by all learners, and finitely many values. Questions 1–3 ask for those three gaps to be closed. Questions 4–6 ask whether the result answers the right question.

The headline theorem these questions refer to is `HBB4.FrozenRecovery.Concrete.exists_protocol_of_exposure` (`LowerBound/Recovery/FrozenRecoveryOptimality.lean`).

## Gaps between frozen-row recovery and HBB4CLocal

### 1. Correlations that are stable but not exposure-based

HBB4CLocal is correct with hiding completion on every topology whose environment survives rule-respecting extensions (`Local.Hiding.EnvStable`) and whose correlation ignores null observations (`Local.Hiding.TickInvariant`). Frozen-row recovery needs a stronger stability condition, `Concrete.EnvStable`. That condition is derived from HBB4CLocal's in only two cases:

- the correlation at an observer depends only on which participants are sequential in its past (`EnvironmentTransfer.ExposureBased`);
- the correlation is unchanged by one fixed relabeling of event labels (`EnvironmentTransfer.Invariant`, via `of_local`).

Between these and the matching threshold clock (`Local.MatchingClock`) lie the stable correlations that depend on other features of the history, such as which non-delivery events have been seen. The matching clock reads delivery labels and their depth, and forces `B + 4`.

**Question.** On stable, tick-invariant topologies whose correlation does not read delivery events, does some protocol reach `B + 3`? If not, give such a topology on which every protocol with hiding completion needs `B + 4`. In either case, say what property of the correlation separates the two answers.

### 2. A separate budget for each learner

HBB4CLocal allows each learner `l` its own budget `B(l)` (`σ.depthBound l`) and delivers for `l` at depth `B(l) + 4`. Frozen-row recovery fixes one budget `B = r + 1` for every learner.

**Question.** With per-learner budgets, does a correct protocol with hiding completion deliver for each learner `l` at `B(l) + 3`? In particular, can a learner with a small budget deliver early while it is correlated with learners that have larger budgets? If not, what is the right depth for `l`, and which topology forces it?

### 3. Infinitely many values

HBB4CLocal's correctness and hiding completion hold for a finite pool of learners and any number of proposable values. Frozen-row recovery takes a finite list of values as a parameter (`values`, `allV`). The response says itself that its result does not extend automatically.

**Question.** Does frozen-row recovery, or a variant of it, keep correctness, hiding completion and the `B + 3` witness when the value type is infinite?

## Whether the result answers the intended question

### 4. Fast path

Frozen-row recovery never uses the fast-delivery event (`Concrete.no_fast`). HBB4CLocal keeps its fast path. The handoff measures latency only when the fast path is unavailable, so the `B + 3` comparison is fair as stated. Adopting frozen-row recovery would still give up fast deliveries.

**Question.** Can HBB4CLocal's fast path be added to frozen-row recovery without losing correctness, hiding completion or the `B + 3` slow path?

### 5. Best on every topology, or only in the worst case

`B + 3` is shown to be best possible only on fuse topologies (`Local.fuse_gap`), which are the worst case in the exposure-based class. On another topology in the class, a protocol might deliver earlier than `B + 3`. For example, rows might change rarely enough that fewer ranks are needed.

**Question.** For a given topology and correlation in the class, is frozen-row recovery's `B + 3` the best possible depth on that topology? If not, what is the best possible depth on a single topology, expressed in terms of that topology? This matters only if "optimal" in the goal means best on each topology rather than best in the worst case. Please also say which reading you take.

### 6. Zero budget

When no correlation row changes, HBB4CLocal's depth 4 is proved best possible only on the three-acceptor class and for two values (`Local.ThreeAcceptors.tight`). A protocol that favours one value can deliver that value at depth 3 (`Asymmetric.fair_depth_three`). Frozen-row recovery needs `B ≥ 1` and adds nothing here.

**Question.** At zero budget, is 4 best possible for two values on every topology where HBB4CLocal works, or only on the three-acceptor class? Is there a protocol that treats all values alike and delivers at depth 3 on some topology?
