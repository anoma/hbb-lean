# Questions on computing the best depth when correlation ignores deliveries

Answers are in [`delivery-invariant-depth.md`](delivery-invariant-depth.md) and, for exposure tables, [`changing-exposure-depth.md`](changing-exposure-depth.md), [`optimal-fast-witness.md`](optimal-fast-witness.md) and [`payload-target-cutoff.md`](payload-target-cutoff.md), which supersede the earlier partial results in [`finite-exposure-depth.md`](finite-exposure-depth.md), [`static-exposure-depth.md`](static-exposure-depth.md) and [`protected-exposure-depth.md`](protected-exposure-depth.md). Questions 1 and 2 are answered positively for every finite exposure table with finitely many values that satisfies HBB4CLocal's stability assumption and has a nonempty environment. Question 3 is answered negatively for delivery-invariant programs. Question 4 is answered negatively for delivery-invariant programs and remains open for exposure tables, together with exposure tables with infinitely many values.

The halting-problem reduction in [`effective-topology-depth.md`](effective-topology-depth.md) shows that the best delivery depth of a topology cannot be computed in general. It does not reach the class where the faster protocol works. The next question is whether, inside that class, the best depth can be computed, and whether an optimal protocol can be built mechanically. The most concrete case is correlation that depends only on who has been exposed, because such a rule is a finite table.

## Why the reduction stops at this class

The reduction's correlation rule runs a Turing machine for as many steps as an event's depth. It activates when it sees a learner-zero slow delivery below depth 5. Its best depth is 3 if the machine never halts and 5 if it halts (`HistoryOptimalityObstruction.Machines.optimum_three_iff_not_halts`, `optimum_five_iff_halts`).

That rule is delivery-invariant only when the machine never halts (`HistoryOptimalityObstruction.Finite.invariant_of_none`). Delivery-invariant means the rule gives the same answer after delivery labels `[a, v]` are rewritten to `[a, v, v]` (`FrozenRecovery.Concrete.DeliveryInvariant.Invariant`). So every halting instance, the half of the family that forces depth 5, lies outside the delivery-invariant class. The reduction therefore says nothing about computing the best depth inside that class. The researchers' note says this itself in its last paragraph.

## The two classes

**Exposure-based correlation.** The relation at observer `p` depends only on which participants are sequential in `p`'s past (`FrozenRecovery.Concrete.EnvironmentTransfer.ExposureBased`). With finitely many participants and learners, such a rule is a finite table. It maps each observer and each set of sequential participants to a relation on learners. The input to a computation is then finite: the participants, the quorum system, the table and the budgets.

**Delivery-invariant correlation.** This class is larger, and it contains the exposure-based class. A rule may read non-delivery events, their authors, their order and their causal structure. It is still given as a program, so a halting reduction might still be possible here by some route other than reading deliveries.

## What is already known

Fix a topology `T`, a correlation rule `κ` and budgets `B`. As in [`topology-depth.md`](topology-depth.md), `D*(T, κ, B)` is the best worst-target depth over all correct protocols with hiding completion, with one protocol serving every target.

- **Exposure-based, `B ≥ 1`.** `D*` is the least depth from 0 to `B + 3` that passes the finite-history test. It is at least 2 whenever a target exists (`TopologyDepth.Synthesis.optimum_of_exposure`). The test ranges over unbounded finite histories, so it is not an algorithm.
- **Any stable instance with `B = 0`.** `D*` is 2, 3 or 4 (`TopologyDepth.Synthesis.Zero.optimum`).
- **Delivery-invariant.** The combined recovery protocol gives `D* ≤ B + 3` (`HeterogeneousRecovery.Pooled.Run.exists_protocol_of_deliveryInvariant`).

Exact values proved so far:

| Topology | `D*` | Lean |
|---|---|---|
| Star: participant `0` in every quorum | 2 | `TopologyDepth.Star.exact`, `TopologyDepth.Star.Exposure.optimum_two` |
| Three participants, every learner's minimal quorum is `{0,1}`, total correlation, `B = 0` | 3 | `TopologyDepth.Principal.optimum_three` |
| Three acceptors, any two a quorum, total correlation, `B = 0` | 4 | `TopologyDepth.Synthesis.Zero.tri_optimum_four` |
| Repaired seven-learner crossed fuses, `B = 1` | 4 | `TopologyDepth.Crossed.optimum_four` |
| Fuse topology with `B + 1` fuses | `B + 3` | `fuse_depth_lower_bound_proposal`, `Local.fuse_gap` |

## Questions

### 1. Is the best depth computable on finite exposure tables?

Given finite participants, a finite list of protected learners, a quorum system, an exposure table and budgets, is `D*` computable? Only finitely many answers are possible, since `2 ≤ D* ≤ B + 3`, so the question is whether each candidate depth can be decided.

- **If it is computable:** give the algorithm and its complexity, and prove it correct against `optimum_of_exposure`. A closed-form invariant of the quorum system and the table would be best. It must reproduce every value in the table above.
- **If it is not:** give the reduction. Every instance in it must stay inside the exposure-based class and satisfy HBB4CLocal's stability and null-observation assumptions.

### 2. An optimal protocol built mechanically

On the same finite inputs, give a procedure that outputs runnable local rules reaching `D*` on every target, with the guarantees the combined protocol already has:

- `Local.CorrectOn`, hiding completion and the original `ThyLive`;
- the original environment, and HBB4CLocal's fast path.

"Runnable" means what the effective-compiler argument in `effective-topology-depth.md` uses: the finite histories the rules permit can be computably enumerated. The star protocol (`HubFast.Star.combined_budget`) is an example of such a protocol for one topology.

If question 1 has a positive answer but this one does not, explain why knowing the number is not enough to build the protocol.

### 3. The delivery-invariant class

Answer questions 1 and 2 for delivery-invariant correlation programs.

- **If there is an undecidability result:** build it so that every instance, halting and non-halting alike, satisfies `DeliveryInvariant.Invariant`.
- **Otherwise:** find the largest class beyond exposure tables on which `D*` is computable.

### 4. How many values matter

`optimum_of_exposure` assumes a finite list of values. The combined protocol allows infinitely many. Is `D*` determined by the instance with two values? If so, the finite answer to question 1 also covers infinitely many values.

## Scope

Keep the conventions of the earlier results:

- latency is the depth of an existential good-case run with one proposal;
- the guarantees are `Local.CorrectOn` for a finite list of protected learners;
- the network assumption is hiding completion with the original `ThyLive`.

If an answer needs a different convention, state the change and why it is needed.
