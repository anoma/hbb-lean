# How deep must a delivery be? Good-case delivery depth for heterogeneous broadcast

HBB4CLocal, the local form of the HBB4 broadcast protocol, delivers in the
good case at causal depth `B + 4`, where `B` bounds how often a learner's set
of correlated learners may change. When correlation does not read delivery
events, that is one level more than necessary: another protocol with the same
communication assumptions reaches `B + 3`, and some topologies force `B + 3`.
When correlation may read delivery events, `B + 4` is forced and HBB4CLocal is
optimal.

The best depth on one fixed topology can be much smaller, for example 2 on a
star. It is computable for every finite exposure table, has a closed quorum
formula under constant total correlation, and is not computable once
correlation may inspect the event history.

Section 1 states every result with its Lean declaration and the note that
proves it. Sections 2 to 6 explain the model and the precise question.
Sections 7 to 13 give the arguments and constructions behind the fuse-topology
and zero-budget results. Section 14 explains how to check everything.
Section 15 records the EA and BR rules, an earlier and independent route
to `B + 3` from the `impossibility` branch.
[`verification.md`](verification.md) maps each claim to its Lean declaration.

## 1. What is proved

All results are kernel-checked Lean theorems, except where a note names a
finite executable certificate. Declaration names are relative to
`ModalDistribution.LowerBound`. The terms used here are defined in the
sections cited:

- The **depth** of an event is the length of the longest causal chain ending
  at it; an event that has seen nothing has depth one (Section 4.2).
- A **good-case delivery** for a learner `L` is a delivery whose causal past
  is honest, uses only one quorum `Q` of `L`, and contains a proposal before
  every event of the deliverer (Section 6.1).
- A learner's **row** is the set of learners correlated with it. Its
  **budget** `B(l)` bounds how many times its row may change along a causal
  chain (Section 5.3).
- Correlation is **exposure-based** when it depends only on which participants
  the observer has seen equivocate. An **exposure table** gives such a
  correlation as a finite table.
- A protocol has **hiding completion** when every run can be completed fairly
  by any set of sequential participants kept alive, even if the adversary
  hides chosen old events from them (Section 12.1).
- **HBB4CLocal** is HBB4 with its voting obligations checked at each
  participant's last event (Section 5.7).
- The **fuse topology** has a hub and `B + 1` fuses whose exposure
  disconnects one learner each (Section 9.3).

### 1.1 HBB4CLocal against the best possible depth

**For every positive budget and every correlation that does not read
delivery events, the best worst-topology depth is `B + 3`, and HBB4CLocal
needs `B + 4`.** The lower bound comes from the fuse topology. One protocol
reaches it on every topology that meets HBB4CLocal's stability hypotheses,
with the original communication rules and hiding completion.

| Claim | Lean declaration | Explanation |
|---|---|---|
| Every HBB4 slow delivery has depth at least `B(l) + 4`; HBB4CLocal attains it on the fuse topology | `BudgetDepth.slow_delivery_depth`; `HBB4.Local.finite_live_exact_witness` | Sections 5.7, 7 |
| Every correct protocol needs depth `B + 3` on the fuse topology with `B + 1` fuses, `B ≥ 1` | `fuse_depth_lower_bound_proposal` | Section 9 |
| The all-target optimum of the fuse topology is exactly `B + 3` | `TopologyDepth.Fuse.finite_optimum` | [topology-depth.md](topology-depth.md) |
| A protocol using only the original `ThyLive` communication rules and hiding completion attains `B + 3` on the fuse topology, where HBB4CLocal needs `B + 4` | `HBB4.OwnVoteRecovery.finite_depth_tight`; `HBB4.Local.fuse_gap` | Section 10.2, [own-vote-recovery.md](own-vote-recovery.md) |
| Frozen-row recovery attains `B + 3` on every finite stable exposure-based topology | `HBB4.FrozenRecovery.Concrete.exists_protocol_of_exposure`; `Concrete.goodCase` | Section 10.4, [frozen-row-recovery.md](frozen-row-recovery.md) |
| One protocol gives each protected learner depth `max(1, B(a)) + 3`, with separate budgets, any value type, the original fast path and hiding completion, for every correlation unchanged when slow-delivery labels are recoded | `HBB4.HeterogeneousRecovery.Pooled.Run.exists_protocol_of_deliveryInvariant`; `FrozenRecovery.Concrete.DeliveryInvariant.invariant_of_mask` | [combined-recovery.md](combined-recovery.md), [heterogeneous-recovery.md](heterogeneous-recovery.md) |
| A learner with budget 1 correlated with a learner of any larger budget still gets depth 4 | `HBB4.HeterogeneousRecovery.Concrete.Crossed.paired_witnesses` | [heterogeneous-recovery.md](heterogeneous-recovery.md) |
| One protocol family works wherever HBB4CLocal works and improves its depth on the class above | `HBB4.UniversalRecovery.exists_protocol_everywhere`; `exists_protocol_constant` | Section 1.2 |
| Under the literal abstract protocol interface, which allows full observation of silent participants, `B + 3` is attained for every globally causal correlation | `HBB4.Early.finite_depth_tight`; `EncodedCausal.Witness.exists_protocol` | Sections 10.1, 10.5, [global-causal-early-delivery.md](global-causal-early-delivery.md) |

The correlation condition in the combined theorem is invariance under one
recoding: replace each slow-delivery label `[a,v]` by `[a,v,v]` throughout
the history. Every correlation that ignores slow-delivery arguments passes,
including correlations that read other events, their authors, order and
causal relations (`invariant_of_mask`). The condition is sufficient; no claim
is made that it is necessary. The theorem also assumes HBB4CLocal's
environment-stability and null-invariance hypotheses and a nonempty
environment, and needs finitely many participants and protected learners.

**At budget zero the worst-topology depth is 4.** On three acceptors with all
two-member quorums, no protocol delivers two different values through the two
crossing quorums both below depth 4 (`HBB4.Local.ThreeAcceptors.tight`), and
HBB4CLocal delivers at 4. This is a two-value statement: a protocol that
favours one value delivers it at depth 3 (`Asymmetric.fair_depth_three`).
Section 12 gives the details and [b0-analysis.md](b0-analysis.md) the
constructions.

### 1.2 Correlation that reads deliveries: `B + 4` is forced

**If correlation may read delivery events, some topology forces `B + 4`, and
HBB4CLocal attains it.** The matching clock is a four-participant topology
whose correlation reads delivery depth: one learner stays self-correlated
while a watched participant is sequential, or once a delivery below depth
`B + 4` and an event at a second participant are both present (Section 11.2).
Every protocol
with hiding completion that covers its standard environment needs depth
`B + 4` for an honest quorum-only delivery after a proposal
(`HBB4.Local.MatchingClock.lower_bound`, `no_goodCase`). HBB4CLocal is correct
there, has hiding completion, and attains `B + 4` (`protocol_goodCase`). The
clock satisfies HBB4CLocal's stability and null-invariance hypotheses
(`genericEnvStable`, `tickInvariant`) and fails the recoding test of Section
1.1 (`not_deliveryInvariant`). So a protocol that improves on HBB4CLocal on
**every** topology does not exist; `HBB4.UniversalRecovery.exists_protocol_everywhere`
gives the best available alternative, choosing the faster rules exactly when
the correlation passes the recoding test.

Without a fixed threshold the same idea forces any depth:

| Setting | Result | Lean declaration | Note |
|---|---|---|---|
| Globally causal, coherent correlation of row depth at most one, with hiding completion | Any chosen depth `N ≥ 3` is forced and attained; original HBB4 attains `N = B + 4` | `HidingClockExclusion.Finite.delivery_depth`; `PaddedEcho.Clock.attainable`; `HBB4.Clock.fair_exact` | [hiding-clock-bound.md](hiding-clock-bound.md) |
| HBB4CLocal on that clock with `N > B + 4` | No hiding completion | `HBB4.Local.Hiding.Clock.not_hidingCompletion` | Section 5.7 |
| Correlation coherent on admissible runs only, not globally causal | Any chosen depth `N ≥ 3` is forced and attained | `EnvironmentFilter.protocol_delivery_depth`; `PaddedEcho.Filter.fair_exact` | [environment-filter.md](environment-filter.md) |
| Globally causal correlation, no hiding completion, full observation of silent participants | `B + 3` for every quorum and value | `EncodedCausal.Witness.exists_protocol` | [global-causal-early-delivery.md](global-causal-early-delivery.md) |

Section 11 explains why hiding completion makes the difference.

### 1.3 The best depth of one topology, and why it cannot be computed in general

**The best depth of a fixed topology is a well-defined number that can be far
below the worst case, but no algorithm computes it for correlation that
inspects the history.** The objective fixes a topology, its correlation and
budgets, and asks for one protocol that serves every target (learner, value,
quorum and deliverer) within a common depth; the best depth is the least such
common bound over all correct protocols with hiding completion.
[topology-depth.md](topology-depth.md) defines it precisely.

| Claim | Lean declaration | Note |
|---|---|---|
| The optimum equals the least depth at which a finite-history reply table passes; no protocol is quantified in the test | `TopologyDepth.Synthesis.iff_protocol`; `optimum_of_exposure` | [topology-depth.md](topology-depth.md) |
| At budget zero the optimum is 2, 3 or 4 for a nonempty target family | `TopologyDepth.Synthesis.Zero.optimum` | [topology-depth.md](topology-depth.md) |
| Star with quorums `{0,1}` and `{0,2}`: optimum 2, value-symmetric, also with one actual row change | `TopologyDepth.Star.exact`; `TopologyDepth.Star.Exposure.optimum_two`; `HubFast.Star.combined_budget` | [topology-depth.md](topology-depth.md) |
| Principal quorum on three participants: 3; two-out-of-three: 4; repaired crossed fuses: 4 | `TopologyDepth.Principal.optimum_three`; `TopologyDepth.Synthesis.Zero.tri_optimum_four`; `TopologyDepth.Crossed.optimum_four` | [topology-depth.md](topology-depth.md) |
| A fixed five-participant family with a terminating correlation program has optimum 3 if an encoded machine does not halt and 5 if it halts | `HistoryOptimalityObstruction.Machines.optimum_three_iff_not_halts`; `optimum_five_iff_halts` | [effective-topology-depth.md](effective-topology-depth.md) |
| A four-participant family that passes the recoding test on every input has optimum 3 or 4 by the same halting dichotomy | `InvariantHistoryOptimality.Computable.Machines.optimum_three_iff_not_halts`; `optimum_four_iff_halts` | [delivery-invariant-depth.md](delivery-invariant-depth.md) |
| No optimal compiler whose permitted histories are computably enumerable exists for either family | `HistoryOptimalityObstruction.Finite.earlyPrefix_iff_none`; `InvariantHistoryOptimality.Computable.Machines.earlyPair_iff_not_halts` | same notes |
| Two payload values do not determine the optimum of a delivery-invariant instance: every two-value restriction admits 3, the full instance needs 4 | `PayloadHistoryClock.Values.binary_restrictions_do_not_determine_optimum` | [delivery-invariant-depth.md](delivery-invariant-depth.md) |

The halting reductions show that no computable function gives the optimum
and that no decidable test detects a strict improvement over HBB4CLocal. The
final step uses the classical undecidability of halting as an external
premise; the Lean development checks the reduction to it.

### 1.4 Finite exposure tables: exact computation

**For every finite exposure table, a terminating search computes the exact
optimum and returns runnable rules that attain it.** The inputs are finite
participants and values, quorum bases, the Boolean exposure table, individual
budgets and a finite list of protected learners; the instance must satisfy
HBB4CLocal's stability hypothesis and have a nonempty environment.

| Claim | Lean declaration | Note |
|---|---|---|
| A finite acceptance test at each depth is equivalent to feasibility over all protocols | `ChangingExposureOptimum.select_iff_realizableOn` | [changing-exposure-depth.md](changing-exposure-depth.md) |
| The search returns the optimum, with a lower bound against every correct protocol with hiding completion | `ChangingExposureOptimum.synthesize_optimum` | [changing-exposure-depth.md](changing-exposure-depth.md) |
| The returned protocol keeps the original environment, correctness, hiding completion, `ThyLive`, all five fast-path guarantees, and also has an honest all-live fast delivery at depth 3 with one proposal | `ChangingExposureStartupOptimum.synthesize_optimal_protocol`; `fast_three` | [optimal-fast-witness.md](optimal-fast-witness.md) |
| Its permission checker is exact and executable | `ChangingExposureStartupOptimum.rulesCheck_spec`; `perform_spec` | [optimal-fast-witness.md](optimal-fast-witness.md) |
| At each candidate depth, a computable number of distinct payloads decides feasibility, and the reduced search returns the same protocol | `SelectedPayloadCutoff.iff_full`; `PayloadCutoffSearch.synthesize_eq` | [payload-target-cutoff.md](payload-target-cutoff.md) |

### 1.5 Constant total correlation with one quorum system: a quorum formula

**When every learner uses the same quorum system and every pair of learners is
always correlated, the optimum is 2, 3 or 4 by a direct quorum test.** With at
least two payload values and a nonempty target family:

- the optimum is 2 when some participant is in every quorum and two quorums
  meet only there, or when there are exactly two participants and every
  quorum is both of them;
- otherwise it is 3 when every three quorums share at least two participants;
- otherwise it is 4.

The test takes `O(b³ n)` bit operations for a basis of `b` quorums on `n`
participants. The answer is the same for `Nat` payloads and for every finite
payload type with at least two values, and one executable selector returns
optimal rules with all original guarantees and a depth-three fast run.

| Claim | Lean declaration | Note |
|---|---|---|
| The formula equals the optimum for finite payloads and any individual budgets | `DepthThreeClassification.depthCheck_optimum_budget` | [constant-total-classification.md](constant-total-classification.md) |
| Depth 3 requires a hub or two common participants in every three quorums | `TripleQuorumLower.cap_three_boundary` | [triple-quorum-lower.md](triple-quorum-lower.md) |
| The same optimum for `Nat` and for every finite payload type with two or more values | `InfinitePayloadDepthClassification.nat_optimum`; `finite_payload_equality` | [infinite-payload-results.md](infinite-payload-results.md) |
| One optimal runnable protocol for effectively encoded payloads | `ConstantTotalOptimalProtocol.synthesize_optimal_protocol`; `ConstantTotalRuleCompiler.compile_spec` | [countable-constant-total-compiler.md](countable-constant-total-compiler.md) |
| Restricting the joint learner/payload type can change the optimum from 2 to 3 | `PayloadDomainRestriction.restriction_exact` | [infinite-payload-results.md](infinite-payload-results.md) |
| For an arbitrary infinite payload type, no protocol has computably enumerable permitted histories | `PayloadEnumerationObstruction.no_enumerable_protocol` | [infinite-payload-results.md](infinite-payload-results.md) |

[remaining-questions-results.md](remaining-questions-results.md) summarizes
these results, and [constant-depth-review.md](constant-depth-review.md)
reviews their proofs.

### 1.6 What remains open

- **Two payloads for exposure tables.** Whether two payload values determine
  the optimum of a general finite exposure table. A larger computable cutoff
  is proved; no counterexample is known.
- **Infinite payloads for general exposure tables.** An exact optimal compiler
  for infinitely many payloads, and a payload-only cutoff that keeps the
  learner set, when correlation changes with exposure.
- **Other constant correlations.** A closed formula for constant correlation
  that is not total, or for learners with different quorum systems. The
  finite search of Section 1.4 still computes these optima for finite
  payloads.
- **Which correlations admit `B + 3`.** Recoding invariance is sufficient;
  no exact characterization is claimed.
- **Complexity.** No hardness lower bound is claimed for computing the
  optimum.

### 1.7 Where each set of questions is answered

| Questions | Answered in |
|---|---|
| Question A and Question B of the original problem (Section 6.4) | Sections 1.1, 1.2, 10, 11 |
| [follow-up-questions.md](follow-up-questions.md): stable correlations, separate budgets, infinite values, the fast path, per-topology optimality, zero budget | Section 1.1, Section 1.3, [combined-recovery.md](combined-recovery.md), [topology-depth.md](topology-depth.md) |
| [instance-optimality-questions.md](instance-optimality-questions.md): a formula and an optimal compiler for each topology | Section 1.3, [effective-topology-depth.md](effective-topology-depth.md) |
| [exposure-depth-questions.md](exposure-depth-questions.md): computation when correlation ignores deliveries | Sections 1.3 and 1.4 |
| [final-optimality-questions.md](final-optimality-questions.md): unbounded payloads and a usable optimum | Section 1.5, [remaining-questions-results.md](remaining-questions-results.md) |
| The EA and BR rules of the `impossibility` branch: ballot-style recovery, exposures that change no row, several quorums per learner | Section 15 |

## 2. The problem in brief

HBB4 delivers along a causal chain: a proposal, an echo, a vote at each rank
`0,…,B`, and a slow delivery. The parameter `B` bounds changes in a learner's
correlation row. An event with empty strict causal past has depth one, so the
chain puts a slow delivery at depth `B + 4`.

The question is whether a correct protocol can deliver earlier in the good
case, and on which topologies. On the fuse topology with `B + 1` fuses and
`B ≥ 1`:

| Protocol class or rules | Honest `Q`-only delivery after a proposal |
|---|---|
| Every correct abstract `Protocol` covering the fuse environment | Depth at least `B + 3` |
| `HBB4.Early.finiteProtocol B`, with observation of every actual non-null tuple | Exact depth `B + 3` is attained |
| The own-vote recovery protocol, with `ThyLive` and hiding completion | Exact depth `B + 3` is attained |
| Original budgeted HBB4 slow-delivery backward rules | Depth at least `B + 4`, attained |
| `HBB4.Stable.finiteProtocol B`, with retrospective voting guards | A fair execution with `Q` live attains `B + 4` |
| `HBB4.Local.finiteProtocol B` (HBB4CLocal), voting guards at the participant's last tuple | Slow-delivery depth at least `B + 4`; a fair execution with `Q` live attains `B + 4` |

The early protocol reads a rank-`B` vote as its abstract delivery. Such votes
already agree by the rank-conflict theorem. Its additional dissemination
requirement supplies the observation needed for Cascade Termination even when
the voter is silent. This is permitted by `Protocol`, whose fairness fields
specify minimum requirements without excluding stronger ones. The own-vote
recovery protocol needs no such requirement: it delivers from rank `B−1`
certificates, uses exact compatibility with the participant's own votes, and
permits one additional recovery rank.

## 3. Background: reliable broadcast with heterogeneous trust

### 3.1 Reliable broadcast and Bracha's protocol

In reliable broadcast a designated proposer wants to get a value to everyone,
over an asynchronous network, while some participants are faulty. Participants
*deliver* values. Informally one wants three things: participants that follow
the protocol never deliver different values; if the proposer behaves, everyone
honest delivers its value; and if an honest participant delivers, all honest
participants do, even when the proposer misbehaved. The repository's stronger
Cascade premise is distinguished in Sections 3.5 and 13.6.

Bracha's protocol is the classic solution. It has four kinds of message:
*propose*, *echo*, *vote* and *deliver*. A participant echoes the first proposal
it sees. It votes for a value when it has seen a quorum of echoes for that
value, or enough votes for it from others. It delivers when it has seen a quorum
of votes. In Bracha's setting there are `n = 3f + 1` participants of which at
most `f` are faulty, and a quorum is any set of `2f + 1`.

The two rounds do different jobs. The echo round gives uniqueness: two quorums
of echoes for different values would share a participant that echoed twice. The
vote round gives the third property: once somebody has delivered, enough
participants have voted that everybody else is pulled along, even if the
proposer sent different values to different people and the echoes are split.

### 3.2 The fault model: the only fault is equivocation

The fault model here differs from Bracha's and it matters for everything that
follows. Messages are assumed to be signed and to carry the sender's entire
state, that is, everything the sender had seen when it sent the message,
together with a proof that this state is well-formed. A participant therefore
cannot forge another's message and cannot invent a past.

What a faulty participant *can* do is **equivocate**: act twice from two pasts
neither of which includes the other action, and show each to a different
audience. A double spend is the standard example. In the framework this is
called being *nonsequential*, and it is the only Byzantine behaviour there is.
Every single action of every participant, faulty or not, is well-formed with
respect to the past that it carries.

Apart from that, a participant may simply stop. This gives three kinds of
participant. A *live* participant never equivocates, keeps taking part, and
does what the protocol obliges it to do. A participant that is *sequential but
not live* never equivocates, but may fall silent at any point, and nobody is
guaranteed to hear what it did. A *nonsequential* participant has equivocated.

### 3.3 Heterogeneous trust: learners

In Bracha's protocol everyone agrees on what a quorum is. In a heterogeneous
setting they do not: think of two banks, or two blockchains, each with its own
servers and its own idea of which sets of servers can be trusted, that need to
agree that a payment happened.

This is modelled with **learners**. A learner is a quorum system: a nonempty,
upward-closed family of sets of participants, any two of which intersect. (The
paper calls this a *semifilter*.) A learner is not a participant. It is better
thought of as an observer, or a community, with its own trust assumptions.
Deliveries are made *for* a learner: the event `Deliver(l, v)`, performed by
some participant `p`, says that `p` has seen enough to conclude `v` by the
standards of `l`. Any participant can deliver for any learner.

Quorums of two different learners need not intersect, and when they do, the
intersection may consist entirely of equivocators. So one cannot ask that all
learners agree.

### 3.4 Correlation: which learners have to agree

The relation `l ⋈ l'`, read "`l` correlates with `l'`" or "`l` and `l'` might
need to agree", records which pairs of learners the protocol is answerable for.
Four things about it are needed later.

It is a *view*. It is evaluated at a participant and a time, so each
participant has its own opinion and that opinion changes as the participant
learns more.

It is constrained by what the participant can see. The key requirement, called
`⋈seq`, is: if `p` holds `l ⋈ l'`, then every quorum of `l` and every quorum of
`l'` share a participant that is sequential as far as `p` can see. So when `p`
sees that some intersection consists entirely of equivocators, it must give up
`l ⋈ l'`.

It is a partial equivalence relation (symmetric and transitive, not necessarily
reflexive). Because of transitivity, giving up one pair can force giving up
others, and there may be a choice about which.

Along a causal chain, correlation only shrinks: correlation at a world also
holds at every actual predecessor. Learners cannot reconnect along that chain.

In the formal development `⋈` is not computed by the protocol. It is part of
the environment, constrained by axioms, and the protocol reads it. The fuse
construction uses a fixed function of the participants the observer has seen
equivocate. The general result and hiding-clock construction in Sections 10.5 and 11.2
also allow dependence on the observer and the literal event history. Global
causal monotonicity constrains actual predecessor histories; it does not
require monotonicity under every inclusion of finite histories.

### 3.5 The three correctness properties

These are the heterogeneous analogues of Bracha's three properties, in the form
used for HBB4. "At the end of time" means in the completed run.

**Agreement.** If every participant holds `a ⋈ b` at the end of time, and `v`
is delivered for `a` and `u` is delivered for `b`, then `v = u`.

**Happy Termination** (also called Liveness 1). If some quorum of `l` consists
of live participants, exactly one value `v` is ever proposed, and some live
participant sees the proposal, then every live participant delivers `v` for
`l`.

**Cascade Termination** (also called Liveness 2). If every participant holds
`a ⋈ b` at the end of time, some quorum of `b` consists of live participants,
and `v` is delivered for `a`, then every live participant delivers `v` for `b`.

Two details are easy to miss and both matter for lower bounds. The deliveries
mentioned in Agreement and in the premise of Cascade Termination may be made by
*any* participant, including one that fell silent immediately afterwards, or one
that has equivocated elsewhere. And the conclusion of each termination property
is about live participants only.

### 3.6 The HBB family

The paper ("Heterogeneous trust in reliable broadcast via modal logic and
history structures") presents three heterogeneous versions of Bracha's
protocol, HBB1 to HBB3. HBB3 is the one that uses `⋈`. It is safe only under an
extra assumption on quorums (`3twined`: any three quorums, of any three
learners, have a common member).

HBB4 is developed in this repository and is the protocol studied here. It drops
`3twined`. In its place, votes carry a *rank* `0, 1, 2, …`, and a learner
delivers from a quorum of votes at a *decision rank*. The decision rank has to
be at least the number of times the set of learners correlated with it can
change along a causal chain. Section 5 gives the rules.

## 4. The framework: how executions and protocols are represented

The framework comes from the paper and is formalised in `Core/` and `Logic/`.
It has no messages, no channels, no global clock and no transition system. An
execution is a single finite object, and a protocol is a set of axioms about
such objects. This section explains both, because the shape of the lower-bound
argument is dictated by them.

### 4.1 Histories: the time of an event is its causal past

Fix a set `P` of participants and a set of events. A **prehistory** is a finite
set of triples `(p, e, H')`, where `p` is a participant, `e` is an event or the
non-event `†`, and `H'` is again a prehistory. The definition is inductive, so
the empty set is a prehistory, a set of triples whose third components are
empty is a prehistory, and so on.

A triple `w = (p, e, H')` is an *event tuple*. Its components are its *place*
`p`, its *event* `e`, and its *time* `H'`. The time of an event is the set of
event tuples that the acting participant had seen when it acted. There are no
timestamps. Time is the causal past, what has been received, and what is known,
all at once.

A prehistory `H` is *transitive* when `(p, e, H') ∈ H` implies `H' ⊆ H`. A
**history** is a prehistory that is transitive and all of whose times are
histories. Transitivity is the full-information assumption of Section 3.2: if
you have seen an event, you have seen everything that event had seen.

Write `u ≪ w` when `u ∈ time(w)`. This relation is transitive and irreflexive.
It is the only notion of "before".

For example, a proposal made from nothing is `a = (p, Propose(v), ∅)`. An echo
by `q` that has seen it is `b = (q, Echo(v), {a})`. A vote by `r` that has seen
the echo is `c = (r, Vote(…), {a, b})`; its time must contain `a` as well as
`b`, by transitivity. Here `a ≪ b ≪ c`.

An execution, then, is one history `H`: the set of all event tuples that ever
occur. A "message from `q` to `r`" is nothing more than an event of `q` being a
member of the time of an event of `r`. Asynchrony is built in, because nothing
forces any event to be in the time of any other.

In Lean, `PreHistory P E` is an inductive type over lists and `History P E` is
the subtype of hereditarily transitive prehistories (`Core/Prehistory.lean`,
`Core/History.lean`). An event tuple is a `World P E`, with projections
`.place`, `.event`, `.time`. Statements are made through membership, never
through equality of prehistories.

### 4.2 Depth and sequentiality

The **height** of a prehistory is `1` plus the largest height of the times of
its members, and `1` if it is empty. The **depth** of an event tuple is the
height of its time (`worldDepth`, `LowerBound/FuseLowerBound/Basic.lean`). So an event with
empty past has depth `1`, and in general an event is one deeper than the
deepest event it has seen. In the example above the depths are `1`, `2`, `3`.
Depth counts events along a causal chain. A "round" in which each member of a
quorum acts after seeing the whole previous round adds exactly `1`.

A participant `p` is **sequential** in a prehistory `H` when any two event
tuples of `p` in `H` are equal or related by `≪` (`isSequential`,
`Core/History.lean`). Two events of `p` neither of which has seen the other are
an equivocation.

Sequentiality is relative to `H`. A participant can be nonsequential in the
whole execution and still be sequential in the time of some event, namely when
that event has seen only one of its branches. We say an observer has seen `p`
*exposed* when `p` is nonsequential in the observer's time. Being exposed is
monotone: if `p` is nonsequential in `H` it is nonsequential in every larger
prehistory.

### 4.3 Models

A *signature* provides event symbols, predicate symbols and a set of values.
Events are symbols applied to values, such as `Echo(v)`, and so are atomic
predicates, such as `live` or `l ⋈ l'`. Learners are named by values, so the
same set serves for both; this is a convenience and nothing depends on it.

A **model** (`Core/Model.lean`) consists of a history `H`, called the end of
time; a *predicate interpretation* `ϱ`, which says for each participant `p` and
each time `H'` which atomic predicates hold for `p` at `H'`; and a *learner
interpretation* `ς`, which assigns a quorum system on `P` to each value.

A model is therefore one complete execution, together with the topology (who
the learners are) and the facts that are not events (who is live, who holds
which correlations when).

The *possible worlds* of a model are the triples `(p, e, H')` in which `H'` is
either the time of some event in `H` or `H` itself. This includes worlds at
which nothing happens: `(p, †, H')` is "participant `p`, looking at what is
known at time `H'`". The *final world* of `p` is `(p, †, H)`.

### 4.4 The logic

Formulas are built from events, atomic predicates, equality of values, the
usual connectives and quantification over values, the constant `seq`, and three
primitive modalities (`↓`, `⤒` and `♢[…]`); the others are abbreviations. The
table gives the notation used in the Lean sources and in this document, the
paper's macro for it, and what it means at a world `(p, e, H')` of a model with
end of time `H`. "Event of `p`" means an event tuple whose place is `p`.

| Formula | Paper | Holds at `(p, e, H')` when |
|---|---|---|
| `E(v…)` | event | `e` is this event and `(p, e, H') ∈ H` |
| `R(v…)` | atomic predicate | `ϱ(p, H')` contains it |
| `seq` | `seq` | `p` is sequential in `H'` |
| `↓φ` | `\itp` | `φ` holds at some event of `p` in `H'` |
| `⇓φ` | `\allitp` | `φ` holds at every event of `p` in `H'` |
| `⤒φ` | `\EOT` | `φ` holds at the final world `(p, †, H)` |
| `↕φ` | `\sometime` | `φ` holds at some event of `p` in `H` |
| `⇕φ` | `\everytime` | `φ` holds at every event of `p` in `H` |
| `♢[l₁…lₙ]φ` | `\ate` | for every choice of a quorum of each `lᵢ`, some `p'` in their intersection has `φ` at `(p', †, H')` |
| `□[l₁…lₙ]φ` | `\atd` | for some choice of a quorum of each `lᵢ`, every `p'` in their intersection has `φ` at `(p', †, H')` |
| `♢↓[…]φ` | `\atedot` | `♢[…]↓φ` |
| `□↓[…]φ` | `\atddot` | `□[…]↓φ` |

With an empty list of learners the intersection is all of `P`, so `♢[]φ` means
"someone" and `□[]φ` means "everyone". Four combinations do most of the work.
`♢↓[] E` says that an `E` has been observed: some participant has an `E` event
in my past. `□↓[l] E` says that I have seen an `l`-quorum of `E`s; this is what
"a certificate" means below. `♢[l l'] seq` says that every `l`-quorum and every
`l'`-quorum share a participant I have not seen equivocate. `□[] (seq ⇒ ↓E)`
says that everyone I have not seen equivocate has done `E`.

In the Lean sources the connectives carry a superscript, as in `♢ᶠ↓[[l]] φ`,
`φ ⇒ᶠ ψ`, `⤒ᶠ φ`, and satisfaction at a world is written `⟪w⟫ ⊨[M] φ`
(`Logic/Syntax.lean`, `Logic/Semantics.lean`). Several semantic shorthands are
used throughout: `ObservedAt M w φ` (some `e ≪ w` satisfies `φ`), `Occurs M φ`
(some event of the history satisfies `φ`), `OccursAt M p φ` (some event of `p`
does), `Correlated M sym w a b` (`a ⋈ b` holds at `w`), and `finalWorld M p`.

### 4.5 A protocol is a theory, and a run is a model

An *axiom* is a closed formula, and a *theory* is a set of axioms. A model
satisfies a theory when every axiom holds at **every possible world** of the
model. The slogan of the paper is:

> an algorithm is an axiomatic theory, and a run of the algorithm is a model of
> that theory.

There is no step relation. A protocol does not "produce" a history; the theory
says which completed histories are consistent with the protocol having been
followed. A correctness property is a statement true in every model of the
theory.

The axioms of a protocol come in recognisable kinds, and the distinction
between them turns out to be exactly what the lower bound needs.

A **backward rule** has the shape `E ⇒ (something about the past)`. It says
that if an event occurs then its justification is in its own time. For example
`Echo(v) ⇒ ♢↓[] Propose(v)`: whoever echoes `v` has seen a proposal of `v`.
Backward rules hold of *every* event, including those of equivocators. This is
the "every action is well-formed" half of the fault model.

A **non-equivocation rule** has the shape `E ⇒ ↓E' ⇒ …`. It restricts what a
participant may do given its own earlier events, for example
`Echo(v) ⇒ ↓Echo(v') ⇒ v = v'`. It is also about a single event and its own
past, so it too holds of every event. An equivocator gets round it by
branching: two echoes of different values, neither in the other's past, break
no rule. What they break is sequentiality.

A **forward rule** has the shape `↕(live ∧ φ) ⇒ ↕ψ`: if at some event the
participant is live and `φ` holds, then at some event `ψ` holds. These are
obligations, and they bind live participants only. For example
`↕(live ∧ □↓[l] Vote(l, v)) ⇒ ↕ Deliver(l, v)`: a live participant that sees an
`l`-quorum of votes for `v` delivers `v` for `l`.

The remaining axioms do not concern actions at all. They constrain the
predicates and the quorums, for example `l ⋈ l' ⇒ ♢[l l'] seq`. These are
assumptions about the **environment**.

### 4.6 Liveness

What it means to be live is itself given by a small theory, `ThyLive`
(`Examples/ThyLive.lean`), which every protocol theory includes. It has four
axioms.

`LiveAlways`, `live ⇔ ⤒live`, says that being live is a property of a
participant and not of a moment. `LiveSeq`, `live ⇒ seq`, says that live
participants never equivocate.

The two *Knowledge* axioms are the framework's replacement for "messages
between correct participants are eventually delivered".
`Knowledge♢↓` is `(⤒♢↓[](live ∧ E)) ⇒ live ⇒ ↕♢↓[] E`: if some live participant
does `E`, then every live participant has an event at which it has observed an
`E`. `Knowledge□↓` is `(⤒□↓[l](live ∧ E)) ⇒ live ⇒ ↕□↓[l] E`: if every member
of some `l`-quorum is live and does `E`, then every live participant has an
event at which it has seen an `l`-quorum of `E`s.

Notice what is not promised. No one is guaranteed to observe an event of a
participant that is not live. And a live participant is guaranteed to see *an*
`E`, not any particular one.

(On this branch the Lean `ThyLive` restricts the body `E` of a Knowledge axiom
to an event atom, or `♢↓[] E`, or `□↓[l] E`; see `KnowledgeBody` and the
repository README. It allows any list of learners in the outer modality.)

### 4.7 Points that tend to surprise

A model is a completed execution, so "eventually" means "at some event of this
finite history". Liveness properties are statements about a finished run, and
fairness is whatever the Knowledge axioms and forward rules say about it.

The adversary is implicit. Whatever is not excluded by an axiom may happen. In
effect the adversary chooses which participants equivocate, what each event has
seen, who is live, and, within the environment axioms, what each participant
believes about `⋈`.

Every event satisfies the backward and non-equivocation rules, even an event of
a participant that equivocates. A delivery event carries its entire
justification in its own time, whoever made it.

Predicates such as `⋈` belong to a participant at a time. Correctness
properties are conditional on what every participant holds at the end of time.

Learners are not participants, and delivering for a learner is an event that
any participant may perform.

## 5. HBB4

The reference version is the theory `ThyHBB4C` (`Examples/ThyHBB4C/Axioms.lean`;
presented in the style of the paper in `docs/hbb4c.tex`). Section 5.5 says how
the other versions in the repository relate to it.

### 5.1 Vocabulary and the idea

The events are `Propose(v)`, `Echo(v)`, `Vote_n(l, v)` for each rank `n`,
`DeliverSlow(l, v)` and `DeliverFast(l, v)`. The predicates are `live` and
`l ⋈ l'`. There is one parameter, the **budget** `B(l)` of each learner, a
natural number fixed in advance (`depthBound` in Lean). When all learners have
the same budget we write `B`.

Read operationally, with events as broadcast messages, the protocol is this.
A proposer broadcasts `Propose(v)`. A participant echoes exactly one proposed
value. On seeing an `l`-quorum of `Echo(v)` it casts `Vote_0(l, v)`. On seeing
a decision-rank vote `Vote_{B(l')}(l', v)` for a learner `l'` that it has always
held correlated with `l`, it also casts `Vote_0(l, v)`; this is a *transfer*,
and it is what makes deliveries cascade from one learner to another. On seeing
an `l`-quorum of `Vote_n(l, v)` with `n < B(l)` it casts `Vote_{n+1}(l, v)`. On
seeing an `l`-quorum of `Vote_{B(l)}(l, v)` it performs `DeliverSlow(l, v)`.
Separately, if it has an `Echo(v)` from every participant it has not seen
equivocate, it performs `DeliverFast(l, v)` for every `l`.

A participant may change its vote at a given rank, between correlated learners,
only when it has seen a higher-ranked vote for the new value.

### 5.2 The rules

The axioms are in three groups, which are three Lean structures. In the tables,
`l' ⋈ l` is judged at the world where the rule is applied.

**Backward rules** (`BackwardRules`): what an event presupposes about its own
past.

| Rule | Statement |
|---|---|
| `Echo?` | `Echo(v) ⇒ ♢↓[] Propose(v)` |
| `Vote0?` | `Vote_0(l, v) ⇒ □↓[l] Echo(v) ∨ ∃ l' ⋈ l, ∃ m, ♢↓[] Vote_m(l', v)` |
| `VoteN?` | `Vote_{n+1}(l, v) ⇒ □↓[l] Vote_n(l, v)` |
| `DeliverSlow?` | `DeliverSlow(l, v) ⇒ □↓[l] Vote_{B(l)}(l, v)` |
| `DeliverFast?` | `DeliverFast(l, v) ⇒ □[] (seq ⇒ ↓Echo(v))` |
| `EchoNE` | `Echo(v) ⇒ ↓Echo(v') ⇒ v = v'` |
| `VoteNE` | `Vote_n(l, v) ⇒ ↓Vote_n(l', v') ⇒ l ⋈ l' ⇒ v ≠ v' ⇒ ∃ l'' ⋈ l, ∃ m > n, ♢↓[] Vote_m(l'', v)` |

**Environment rules** (`EnvRules`): assumptions that constrain no action.

| Rule | Statement |
|---|---|
| `Depth` | `maxDepth(l) ≤ B(l)` (Section 5.3) |
| `⋈seq` | `l ⋈ l' ⇒ ♢[l l'] seq` |
| `⋈symm` | `l ⋈ l' ⇒ l' ⋈ l` |
| `⋈tran` | `l ⋈ l' ⇒ l' ⋈ l'' ⇒ l ⋈ l''` |
| `⋈⇓` | `l ⋈ l' ⇒ ⇓(l ⋈ l')` |

To these one adds a monotonicity assumption on `⋈`. The strong form is causal
monotonicity (`CausalMonotonicity`): correlation at a world holds at every
world in its causal past. The correctness proofs use only a weaker form about
vote events (`VoteMonotonicity`). The lower-bound work uses the strong form
throughout.

**Forward rules** (`ForwardRules`): what a live participant must do. The theory
also includes `ThyLive`.

| Rule | Statement |
|---|---|
| `Echo!` | `↕(live ∧ ♢↓[] Propose(v)) ⇒ ∃ v', ↕Echo(v')` |
| `Vote0E!` | `↕(live ∧ UoO(l, v) ∧ □↓[l] Echo(v)) ⇒ ↕Vote_0(l, v)` |
| `Vote0V!` | `↕(live ∧ UoO(l, v) ∧ ⇕(l ⋈ l') ∧ ♢↓[] Vote_{B(l')}(l', v)) ⇒ ↕Vote_0(l, v)` |
| `VoteN!` | for `n < B(l)`: `↕(live ∧ UoO(l, v) ∧ □↓[l] Vote_n(l, v)) ⇒ ↕Vote_{n+1}(l, v)` |
| `DeliverSlow!` | `↕(live ∧ □↓[l] Vote_{B(l)}(l, v)) ⇒ ↕DeliverSlow(l, v)` |
| `DeliverFast!` | `↕(live ∧ □[] (seq ⇒ ↓Echo(v))) ⇒ ↕DeliverFast(l, v)` |

`UoO(l, v)`, "uncontested or outranked" (`UncontestedOrOutranked`), is the side
condition under which a participant is obliged to vote for `v`. It holds at a
world when every vote observed there for a value other than `v`, for a learner
correlated with `l`, is outranked by an observed vote for `v`, for a learner
correlated with `l`. This is a sufficient condition for a compatible vote in
the view where it is tested. It does **not** establish that every historical
obligation can be discharged later: a later observation may introduce a
conflicting vote and make `UoO` false, while the forward rule still remembers
the earlier trigger. `CompletionCounterexample.not_completion` proves that
this mismatch can make fair completion impossible. Section 5.6 gives the
ten-world prefix and the contradiction.

Two asymmetries are deliberate. `Vote0?` *permits* a transfer from a vote at
any rank, while `Vote0V!` *obliges* one only from a decision-rank vote.
And the ranks `n`, `m` are natural numbers outside the logic's value sort, so
in Lean the rules are stated as semantic schemata over worlds, not as members of
a set of formulas.

### 5.3 Rows, `maxDepth`, and why there are ranks

The **row** of a learner `l` at a world is the set of learners correlated with
it there. A *depth chain* for `l` of length `n` is a causal chain of worlds
`w₀ ≪ w₁ ≪ ⋯ ≪ wₙ` at which the rows of `l` are pairwise different.
`maxDepth(l)` is the largest `n` for which the model has such a chain
(`Examples/ThyHBB4C/Depth.lean`). It counts how many times the row of `l`
changes along a causal chain, and it can be `0`. Under monotonicity each change
is a loss of learners from the row.

The rule `Depth` says the budget covers this: `maxDepth(l) ≤ B(l)`. This is the
only place where the budget meets the environment, and it is why `B` is called a
budget: a protocol with budget `B` promises correctness only in runs where no
row changes more than `B` times along a chain.

The ranks exist because of one lemma
(`conflict_yields_strict_depth_chain`, `Examples/ThyHBB4C/VM.lean`):

> If an observer has seen votes for two different values, both at rank at least
> `r`, for learners both correlated with `a` in the observer's view, then there
> is a causal chain ending at the observer along which the row of `a` changes
> `r + 1` times.

Roughly, at rank `0` this is the observation that two quorums of echoes, for
correlated learners, share a sequential participant, who echoed only once; so,
tracing the two votes back, one of them rests on a transfer from a learner that
was in the row when that vote was cast and has left it since. Each further rank
costs one more such loss. Consequently votes at rank `B(a)` or higher, for
learners correlated with `a`, cannot conflict, since that would need `B(a) + 1`
changes. A slow delivery contains a decision-rank vote, and Agreement for slow
deliveries follows.

The chain below a slow delivery is forced by the backward rules. An echo has a
proposal below it, so it has depth at least `2`. A rank-`0` vote has an echo or
another vote below it, so it has depth at least `3`. A rank-`n` vote has depth
at least `n + 3`. A slow delivery for `l` has depth at least `B(l) + 4`. Section
6 says which of these statements are formalised.

### 5.4 What is proved about HBB4

All of the following are in `Examples/ThyHBB4C/VM.lean` and hold in every model
of the theory with vote monotonicity (`ProtocolVM`).

Slow deliveries satisfy Agreement (`agreementSlow`), Happy Termination
(`livenessOne`) and Cascade Termination (`livenessTwoSlow`) outright.

Fast deliveries agree with each other and with slow ones for learners `l`
satisfying `l ⋈ l ⇒ □[l] seq` at the end of time, that is, learners that, if
correlated with themselves at the end, have a quorum that never equivocates
(`agreementFast`, `agreement`). A fast delivery cascades into slow ones
(`livenessTwoFast`), and if everybody is live and one value is proposed then
everybody delivers fast, under a stated knowledge assumption (`livenessFast`,
`Examples/ThyHBB4C/Liveness.lean`).

The theory has a finite model containing a live participant, a slow delivery
and a fast delivery (`Examples/ThyHBB4C/FiniteModel.lean`), so it is not
vacuous.

### 5.5 The versions in the repository

| Theory | What it is |
|---|---|
| `ThyHBB1`, `ThyHBB2`, `ThyHBB3` | The paper's three protocols. Not used here. |
| `ThyHBB4` | The *specification* variant. The decision rank is `maxDepth(l)` itself, a property of the completed run that no participant can know. There is one delivery event, and the fast path is a disjunct of its backward rule. The exact-depth results of Section 7 are about this theory. |
| `ThyHBB4B` | An ungrouped budgeted copy of `ThyHBB4`. Nothing uses it. |
| `ThyHBB4C` | The reference version described above: static budget, grouped rules, two delivery events. |
| `ThyAgreement` | No event rules at all; the three correctness properties are taken as axioms. Used only in Section 8. |

In `ThyHBB4C` the three groups of rules were made separate structures on
purpose. Section 9 defines an abstract notion of protocol with three
components, and the three groups are those components.

### 5.6 Fair completion fails for the original forward rules

The original forward rules remember an obligation from the moment its trigger
was observed, even after a later observation makes the vote it demands
illegal. On a finite two-fuse topology this makes fair completion
impossible.

#### The ten-world counterexample

Use participants `c,q₁,q₂`, four values/learners, the two-fuse topology, and
uniform budget one. In this table, braces specify the complete strict past,
not just immediate parents:

| World | Participant | Event | Strict past |
|---|---|---|---|
| `a₀` | `c` | `Propose(0)` | empty |
| `a₁` | `c` | `Echo(0)` | `{a₀}` |
| `a₂` | `q₁` | `Echo(0)` | `{a₀,a₁}` |
| `a₃` | `q₁` | `Vote₀(L₁,0)` | `{a₀,a₁,a₂}` |
| `a₄` | `q₁` | `Vote₀(L,0)` | `{a₀,a₁,a₂,a₃}` |
| `b₀` | `q₂` | `Propose(1)` | empty |
| `b₁` | `q₁` | `Echo(1)` | `{b₀}` |
| `b₂` | `q₂` | `Echo(1)` | `{b₀,b₁}` |
| `t` | `q₂` | `†` | `{b₀,b₁,b₂}` |
| `w` | `q₂` | `Vote₀(L,0)` | all preceding nine worlds |

The hub and `q₂` are sequential, `q₁` is exposed, all backward rules hold,
and the environment has maximum row depth at most one. Choose the completion's
live set to be `{q₂}`.

At `t`, `q₂` observes a main-quorum echo certificate for value one and no vote.
Hence the original historical `Vote0E!` requires `q₂` eventually to perform
`Vote₀(L,1)`. The old rank-zero vote at `w` already has value zero. Any new
value-one vote by the live sequential `q₂` must follow it; `VoteNE` then
requires a strictly positive-rank vote for value one.

No such higher vote can be added. Every learner quorum includes either the
frozen hub or the frozen fuse `q₁`, and neither has a value-one vote in this
prefix. A positive-rank vote needs a quorum of predecessor-rank votes, so every
such attempted justification fails. This contradicts the surviving historical
obligation.

`CompletionCounterexample.no_fair_extension` proves the contradiction even
without asking the extension to preserve the environment or to refrain from
new proposals. `not_completion` packages the original budget-one failure.
`not_completion_of_budget` proves the same failure for every assignment of
learner budgets at least one on this fixed topology. Raising the decision
budget does not remove the stale obligation.

The same failure was found independently by bounded model checking. A
sequential fuse skips a voting obligation and then votes otherwise, and no fair
extension keeps it live. `tools/fuse_check/dead.py` exhibits such an
execution and checks the claim up to 20 events.

#### A repaired theory with final-world guards

`HBB4.Stable.ForwardRules` changes exactly the voting guards described in
Section 9.5. An old certificate alone does not impose a vote when its value
fails final `UoO`; transfer additionally needs final correlation. The original
`ForwardRules` and `Completion` definitions remain available and unchanged.
Theorems about the repaired theory are named under `HBB4.Stable`.

The repaired correctness proofs use the original backward-rule safety theorem.
Under a unique proposal, provenance makes its value final-uncontested. Under
a delivered decision certificate and final correlation, the rank-conflict
bound makes the delivered value final-uncontested-or-outranked. These facts
provide the revised voting guards for Happy and Cascade Termination.

### 5.7 HBB4CLocal: obligations judged at the last tuple

Testing `UoO` at the end of time is sufficient for fair completion but not
necessary. `LowerBound/HBB4Analysis/LocalFairness.lean` states the forward rules with the
three voting obligations asked only at `Terminal` tuples, a participant's last
tuple in the history: if a live participant, at its last tuple, sees the
certificate and `UoO` holds there, then it has cast the vote. `Echo!` and the
two delivery obligations are unchanged, and so are the backward and environment
rules. Unlike the final-world guard, this test mentions only what the
participant has itself observed.

These are the original obligations asked at fewer tuples:
`Local.ForwardRules.of_original` derives them from `ThyHBB4C.ForwardRules`.
They still suffice for termination. `Local.livenessOne` and `Local.livenessTwo`
prove Happy and Cascade Termination from `ThyLive` and these obligations: under
a unique proposal `UoO` holds at every tuple, and a participant that has
observed a decision-rank vote for a correlated learner still observes it at its
last tuple, where the rank-conflict bound gives `UoO`. Agreement uses no forward
rule.

The stale obligation of the counterexample lapses, because the participant's
later vote is in view at its last tuple. `LocalCompletion.lean` proves fair
completion on every finite fuse topology (`Local.Construction.completion`),
using the fair extension already built for `HBB4.Stable`: that extension ends
with two layers of null observations, so the last tuple of each live participant
sees every vote and every exposed fuse (`seesAll_twice`), and there the two
guards agree (`ForwardRules.of_stable`). `HBB4.Local.finiteProtocol B` is thus
a correct `Protocol` (`finiteProtocol_correct`) covered by the lower bound
(`finiteProtocol_depth_bound_proposal`), with a fair execution attaining
`B + 4` (`finite_live_exact_witness`).

In general neither the last-tuple guard nor the final-world guard implies the
other (a last tuple may miss a conflicting vote, or the vote that outranks one);
this is a hand argument, not checked in Lean. They coincide when last tuples see
the whole history.

"At my last tuple" is not a modality of the paper's logic, where `⤒` refers to
the end of time for the whole system, but none is needed. Along the tuples of a
sequential participant an observation `♢↓Vote_n(l', v')` only ever becomes true
and a correlation `l' ⋈ l` only ever becomes false, so at the last tuple they
have the values `↕♢↓Vote_n(l', v')` and `⇕(l' ⋈ l)`. `LowerBound/HBB4Analysis/LocalModal.lean`
defines `UoOEver(l, v)` as `UoO(l, v)` with its atoms read this way,

    ∀ l'. ⇕(l' ⋈ l) ⇒ ∀ v' ≠ v. ∀ n. ↕♢↓Vote_n(l', v') ⇒
      ∃ l''. ⇕(l'' ⋈ l) ∧ ∃ m > n. ↕♢↓Vote_m(l'', v)

and states the voting rules as `↕(live ∧ certificate) ⇒ UoOEver(l, v) ⇒ ↕Vote`
(`ModalForwardRules`). `modal_iff` proves these equivalent to the last-tuple
rules in every model of `ThyLive` and the environment rules, so the theorems
above apply to them (`rules_of_modal`, `modal_of_fair`). Putting a single
modality in front of `UoO` does not work: `↕` is the original rule, and with `⇕`
(`UoO` at every tuple of the participant) the bounded checker finds a violation
of Cascade Termination with 12 events (`enc.py --guard always`).

*Learners and values.* The framework, like the paper, has one sort of values,
and every value has a quorum system. Rules that say "for every learner `l`"
therefore range over every value, which forces the values to be finitely many
(Section 9.6). The rules of `LocalFairness.lean` take a set `Λ` of learners:
votes and deliveries are owed only for `l ∈ Λ`, and the two termination theorems
are stated for learners in `Λ` (`CorrectOn`, `localProtocol_correctOn`). With
`Λ = Set.univ` every value is a learner and `CorrectOn` is `Protocol.Correct`
(`correct_of_correctOn_univ`). The values that may be proposed are unrestricted.
The signature itself is not split into two sorts; that would be a change to the
core definitions and to every module built on them.

*Hiding completion.* `LowerBound/HBB4Analysis/LocalHiding.lean` proves
`Protocol.HidingCompletion` for these rules, for finitely many participants and
finitely many learners, on every topology `T` and correlation `κ`, in the
canonical vocabulary with uniform budget `B`, under two conditions that do not
mention the forward rules. The values are not assumed finite: only values
proposed in the given execution can be echoed, voted on or delivered, and the
extension adds no proposal (`enabled_bounded`). `EnvStable T κ B`: a history
that respects the backward rules, and in which everyone sequential in a given
admissible execution is still sequential, satisfies the environment rules.
`TickInvariant κ`: a layer of null observations does not change `κ`. The
construction follows `ClockHBB4Completion.lean`: the visible history is
saturated with the actions that live participants are obliged to take by what is
visible, each followed by two visible layers of null observations. Because the
obligations are judged at the last tuple, and a participant's own events are
always visible, no stale obligation arises. Both conditions hold on fuse
topologies (`fuse_envStable`, `fuse_tickInvariant`), so
`Local.finiteProtocol B` has hiding completion
(`finiteProtocol_hidingCompletion`), and on every topology with constant total
correlation, which includes the three-acceptor topology
(`top_hidingCompletion`). `fuse_protocol` and `top_protocol` package the
result for an arbitrary type of values: a protocol, correct for the learners in
`Λ`, with hiding completion.

## 6. The depth question, precisely

### 6.1 The deliveries being measured

Fix a learner `L` and one of its quorums `Q`. Let `d` be an event that delivers
some value for `L`. Its **cone** is `d` together with its causal past (`cone`,
`LowerBound/FuseLowerBound/Basic.lean`). Three conditions on `d` describe the good case.

`d` is **`Q`-only** (`UsesOnly Q d`) when every event in its cone is by a member
of `Q`. The quorum has heard from nobody else.

`d` has an **honest cone** (`HonestCone d`) when every participant is sequential
in the cone. Nothing is assumed about what happens outside the cone; members of
`Q` may equivocate elsewhere in the execution.

`d` comes **after a proposal** (`AfterProposal σ d`) when every event of the
delivering participant in the cone, including `d`, has a proposal strictly in
its past. The deliverer does not act before it has heard a proposal.

The quantity of interest is the least possible depth of such a `d`.

### 6.2 Why these conditions

Without them there are shortcuts that say nothing about the cost of safety.

The fast path delivers at depth `3` (proposal, echo, delivery). But it needs an
echo from *every* participant not seen to equivocate. If some participant is
outside `Q`, then in a `Q`-only cone that participant has no events, is
trivially sequential there, and has echoed nothing, so the fast path is closed
(`no_fast_path_of_usesOnly`, for `ThyHBB4`). The `Q`-only condition is how the
question isolates what a single quorum can do alone.

The honesty condition cannot be dropped either; Section 9.4 ends with the
reason.

### 6.3 What a budget means for an arbitrary protocol

For HBB4 the budget is a parameter of the rules. For an arbitrary protocol we
say it has budget `B` when it promises its correctness properties in every
environment in which `⋈seq` holds, `⋈` is coherent (symmetric, transitive,
persistent along a participant's own past, causally monotone), and
`maxDepth(l) ≤ B` for all `l`. In Lean these three conditions on a model are
`EnvOK`, `Coherent` and `DepthLE` (`LowerBound/FuseLowerBound/Basic.lean`). The lower bound
needs the promise on one topology only.

This is a **one-way coverage condition**: on the fixed topology and correlation,
`EnvOK ∧ Coherent ∧ DepthLE B → Proto.env`. The theorem separately requires
`Proto.env → EnvOK`; it does not require `Proto.env → Coherent ∧ DepthLE B`.
Its conclusion bounds deliveries in every `executionsOn T κ` model, meaning
an execution satisfying `Proto.env` on those interpretations. It does not add
a separate standard-environment premise to the measured model. This distinction
is used explicitly in the general construction of Section 10.5.

### 6.4 The original questions

The problem was handed over as two questions. They are kept here verbatim.

> **Question A (a faster protocol).** Is there a correct protocol with budget
> `B` that, on the fuse topology with `B + 1` fuses, has a `Q`-only delivery for
> `L`, with an honest cone and after a proposal, at depth `B + 3`?

> **Question B (a stronger bound).** Is there a topology on which protocols do
> deliver in the good case, and on which every correct protocol with budget `B`
> needs depth `B + 4` for such deliveries?

Answers: Question A is yes, both under the literal abstract interface
(Section 10.1) and with the original `ThyLive` communication rules and hiding
completion (Section 10.2). Question B is no under the literal interface for
every globally causal correlation (Section 10.5), and yes once hiding
completion is required, through a correlation that reads delivery depth
(Sections 1.2 and 11). For correlations that do not read delivery events,
`B + 3` is attained on every stable topology (Section 1.1).

The handover also asked three groundwork questions. Whether the original HBB4
rules have fair completion: no (Section 5.6); the repaired and last-tuple
rules do (Sections 5.6, 5.7, 9.6). What happens at `B = 0`: Section 12. A
formal budgeted upper bound for HBB4: `BudgetDepth.slow_delivery_depth` and
`BudgetDepth.Rounds.finite_exact_witness` (Section 7).

## 7. The upper bound: HBB4 needs `maxDepth + 4`, and attains it

These results are about the specification variant `ThyHBB4`, whose decision
rank is `maxDepth(l)`.

The chain of Section 5.3 is formalised in `LowerBound/FuseLowerBound/Depth.lean`:
`echo_depth` (an echo has depth at least `2`), `vote_depth` (a rank-`n` vote has
depth at least `n + 3`), and

> `delivery_depth_of_usesOnly`: in every model of the HBB4 rules, if some
> participant lies outside `Q`, then a `Q`-only delivery for `l` has depth at
> least `maxDepth(l) + 4`.

The side condition closes the fast path, as explained in Section 6.2.

The bound is attained. `hbb4_depth_lower_bound` in `LowerBound/FuseLowerBound/HBB4.lean`
exhibits, for every `D`, a causally monotone model of HBB4 in which
`maxDepth(L) = D` and `Q` delivers at depth exactly `D + 4`.

**The witness topology** (`LowerBound/FuseLowerBound/Witness.lean`). Participants are the
natural numbers. Participant `0` is the only live one and `Q = {0}`. Learner `l`
has as quorums the sets containing both `0` and `l`, so participant `0` is in
every quorum. Learners `a, b ≤ D` are correlated when participants `a` and `b`
are both sequential in the view, and every learner is correlated with itself.
Participants `1, …, D` each make two incomparable proposals. Participant `0`
proposes, echoes, votes at ranks `0, …, D`, and delivers, seeing only its own
past; this is the delivery at depth `D + 4`. It then observes the `D`
equivocations one at a time. Each observation removes one learner from the row
of `L`, which is what makes `maxDepth(L) = D`.

For budgeted `ThyHBB4C`, `LowerBound/HBB4Analysis/BudgetDepth.lean` proves the complete
chain under `BackwardRules` alone:

| Theorem in namespace `BudgetDepth` | Bound |
|---|---|
| `echo_depth` | `2 ≤ worldDepth e` |
| `vote_depth` | `n + 3 ≤ worldDepth e` for a rank-`n` vote |
| `slow_delivery_depth` | `B(l) + 4 ≤ worldDepth d` |
| `delivery_depth_of_usesOnly` | The same bound for either delivery path when a participant lies outside `Q` |

The rank-zero proof uses well-founded induction through transfers; it does not
assume that every vote was directly seeded by an echo certificate. The last
theorem excludes the fast path by the absent participant's sequentiality and
lack of an echo.

`BudgetDepth.Rounds.finite_exact_witness` gives the matching model on exactly
`B + 2` participants and `B + 3` values/learners, with `D = B + 1` fuses.
For `B ≥ 1`, `q₁` proposes, every fuse echoes, every fuse votes at each rank
`0,…,B`, and `q₂` delivers. Each round observes the entire preceding history.
The delivery depth is exactly `B + 4`; its causal cone is honest and uses only
`Q`. Its deliverer is different from the proposer, so `AfterProposal` holds.
This is a full model of the original rules, initially with nobody designated
live. It does not by itself prove a completion property.

There is also a witness in the unconditional repaired protocol with exactly
`Q` live: `HBB4.Stable.finite_live_exact_witness`. Its completion preserves the
same delivery tuple, hence preserves its past, depth, honesty, and `Q`-only
property.

## 8. Why a theory of single executions cannot give a lower bound

Given Section 4.5, the natural way to say "every correct protocol" is "every
theory whose models satisfy the three correctness properties", or more simply:
take the correctness properties themselves as the axioms and prove the bound
from them. `ThyAgreement` (`Examples/ThyAgreement/`) does this. It keeps
`ThyLive` and the environment rules, takes Agreement, Happy Termination and
Cascade Termination as axioms, and has no event rules. Every model of HBB4 with
causal or vote monotonicity is a model of it (`FromHBB4.lean`).

The bound fails for it. On the witness topology of Section 7 there is a model
of `ThyAgreement` with `maxDepth(L) = D` in which participant `0` delivers as
its very first event, at depth `1`, and then observes the `D` equivocations
(`LowerBoundAgreement/Counterexample.lean`,
`agreement_depth_lower_bound_fails`). Agreement holds because there is only one
delivery. Happy Termination holds vacuously because, whenever anything is
proposed, two different values are. Cascade Termination holds because the only
learner with a live quorum is `L`.

Nothing is wrong with that execution taken alone. What makes a depth-`1`
delivery unsafe is what would happen in *other* executions that look the same
to the deliverer. A model is one execution, and a list of axioms about single
executions cannot say "and the participant would have done the same in that
other run". So the lower bound has to be about a *set* of executions with
closure properties. The next section sets that up.

## 9. The general lower bound

### 9.1 What a protocol is

`LowerBound/FuseLowerBound/Statement.lean` defines a `Protocol` over a fixed vocabulary. The
vocabulary names the symbols for `Propose`, `Deliver`, `live` and `⋈`; the
protocol may use any other events it likes. A protocol specifies a set of executions, an environment predicate on models,
and a fairness predicate on models, together with the five properties below.

These are the three groups of rules of Section 4.5, with the logic stripped
away. For HBB4 the executions are the models of the backward rules, `env` is
the environment rules, and `fair` is `ThyLive` with the forward rules. An
arbitrary protocol need not be given by rules at all. What it must have is five
properties, each of which abstracts something that holds for rule-based
protocols.

**Locality** (`local_closure`). Suppose that every event of a history occurs,
with the same participant and the same causal past, in some execution on the
same topology and with the same correlation function. Then the history is an
execution. This is what "the backward rules look only at an event and its past"
becomes. It is the indistinguishability principle: a participant cannot tell
which execution it is in, so branches of different executions can be grafted
into one. It is the property that `ThyAgreement` lacks.

**Free proposals** (`propose_free`). Adding a proposal event, of any value, by
any participant, with any past, to an execution gives an execution. Proposing
is an input from the environment and has no precondition.

**Live participants are sequential** (`fair_sequential`). This is `LiveSeq`.

**Live participants hear from live participants** (`fair_observes`). In a fair
execution, for each non-null event atom performed by a live participant,
each live participant eventually observes some world with that same event
atom. This is `Knowledge♢↓`. It does not require receiving the original
source tuple: the witness may have a different participant or strict past.
Nothing is promised about atoms performed only by participants that are not
live. Section 4.6 distinguishes this property from the other `ThyLive`
schemes and from exact-source dissemination.

**Fair completion** (`fair_completion`). Take an execution satisfying `env` and
any set `Live` of participants that are sequential in it. Then it extends to an
execution that is fair, satisfies `env`, has the same topology and correlation
function, marks exactly `Live` as live, and in which every new event is by a
member of `Live` and is not a proposal. This says the protocol can always be
run to completion by whichever sequential participants the adversary keeps
alive, without new actions by other participants or new proposal inputs.
The extension may observe old worlds of silent participants; excluding that
possibility requires the separate `HidingCompletion` property.

Two technical points. The correlation relation is carried as a function `κ` of
a participant and its local prehistory (`Correlation`; `corrOf σ M` reads it
off a model), and locality requires `κ` to be the same in the executions being
grafted. The `live` predicate is deliberately left free, so that the auxiliary
executions in the proof can have different live sets.

A protocol is `Correct` when Agreement holds in every execution satisfying
`env`, and Happy Termination and Cascade Termination hold in every execution
satisfying `env` that is fair. The statements are those of Section 3.5
(`Protocol.Agreement`, `Protocol.LivenessOne`, `Protocol.LivenessTwo`).

Together the five properties give the adversary three moves: graft pieces of
executions together, inject a proposal, and choose who stays alive and let the
run finish. The lower bound uses nothing else.

### 9.2 The theorems

Both are in `LowerBound/FuseLowerBound/Theorem.lean`, and both are stated on one particular
topology, the *fuse topology* of Section 9.3. It is determined by parameters
`π : Params S P`: a number `D`, a hub and `D` fuses, and `D + 2` learners, all
distinct. Let `D ≥ 2`. Assume that the protocol's `env` holds in every model
**on that topology** satisfying `EnvOK`, `Coherent` and `DepthLE (D − 1)` (the
protocol has budget `D − 1` there, in the sense of Section 6.3), and that `env`
implies `EnvOK`.

> `fuse_depth_lower_bound`: in every execution on the fuse topology that
> satisfies `env`, every delivery for `L` that is `Q`-only and has an honest
> cone has depth at least `D + 1`.

> `fuse_depth_lower_bound_proposal`: the same, and if the delivery also comes
> after a proposal its depth is at least `D + 2`.

With `B = D − 1` these are `B + 2` and `B + 3`, for `B ≥ 1`.

`depth_lower_bound` and `depth_lower_bound_proposal` repackage them in the form
"there is a topology such that …": given `D + 1` distinct participants and
`D + 2` distinct values, there are a topology, a causally monotone correlation
function, a learner `L` and a quorum `Q` of `L` such that, if the protocol's
`env` covers that topology with budget `D − 1`, the bound holds.

Three things about the form of these statements are deliberate, and a fourth
should be kept in mind.

The cardinality requirement is finite: `D + 1` participants and `D + 2` values,
and nothing more (`InjUpTo`). It must not be strengthened to "infinitely many";
Section 9.6 explains why.

The hypothesis on `env` is local to the fuse topology. Nothing is asked about
the protocol on other topologies or correlation functions. This makes the
hypothesis weaker and the theorem stronger. The unconditional repaired and
early-delivery instances satisfy exactly this local coverage requirement
(Section 9.5).

The protocol's notion of fairness is left abstract, apart from the two
consequences listed in Section 9.1.

The theorems bound whatever deliveries of the given kind exist. They have
content because protocols do deliver on the fuse topology: HBB4 does so at
depth `D + 3`. `BudgetDepth.Rounds.finite_exact_witness` proves that
construction, and `Stable.finite_live_exact_witness` puts the same measured
delivery in a fair execution with `Q` live.

### 9.3 The fuse topology

The topology and correlation function are built in `LowerBound/FuseLowerBound/Topology.lean`
(`Params`, with fields for the participants, the learners and `D`).

There is one *hub* `c` and there are `D` *fuses* `q₁, …, q_D`. The learner `L`
has the single minimal quorum `Q = {q₁, …, q_D}`. For each fuse there is a
learner `Lᵢ` with minimal quorum `{qᵢ, c}`. Every other learner has minimal
quorum `{c}`, and there is at least one such learner; it is what forces the hub
to stay sequential. (A learner's quorums are the supersets of its minimal
quorum.)

Correlation is governed by the fuses, and is the same for every observer with
the same view. `L ⋈ Lᵢ` holds exactly when `qᵢ` is sequential in the view, and
`Lᵢ ⋈ Lⱼ` holds exactly when both `qᵢ` and `qⱼ` are. Every learner is correlated
with itself, and the remaining learners are correlated with nothing else.
Seeing `qᵢ` exposed therefore disconnects `Lᵢ` from everyone, and does nothing
else: the fuses are independent.

Four properties of this topology carry the proof.

First, quorums of correlated learners meet in a single participant:
`Q ∩ {qᵢ, c}` is `{qᵢ}`, and `{qᵢ, c} ∩ {qⱼ, c}` is `{c}`. Consequently `⋈seq`
holds exactly when, at every time, the hub is sequential and at least one fuse
is sequential (`envOK_of`, `envOKAt_of_envOK`).

Second, the correlation function is causally monotone and coherent in every
model that carries it (`causallyMonotone`, `coherent`).

Third, each change of a row exposes a new fuse, and `⋈seq` keeps one fuse
sequential, so the realised `maxDepth` is at most `D − 1`
(`depthLE_of_envOK`). This is why a budget of `D − 1` is enough for the theorem
to apply, and it is the source of the offset between `D` and `B` that runs
through this document: **`D` fuses correspond to budget `B = D − 1`**.

Fourth, the topology does not depend on how the fuses are numbered (`relabel`),
so the adversary may choose their order after seeing the execution.

### 9.4 The argument

Suppose an execution on the fuse topology contains a `Q`-only delivery `d` of a
value `v` for `L` with an honest cone, and let `X` be its cone. Choose a value
`v₁ ≠ v`. The adversary builds executions `E₁, E₂, …` in stages
(`LowerBound/FuseLowerBound/Proof.lean`).

In stage 1 the hub proposes `v₁` and nothing else happens. This is an execution
by free proposals. Complete it fairly with `{q₁, c}` live. That is a live
quorum of `L₁` and `v₁` is the only proposal, so by Happy Termination the hub
delivers `v₁` for `L₁`.

In stage `j + 1` take `E_j` and add to it a part `Y_{j+1}` of the cone `X`. The
result is an execution by locality. It satisfies the environment assumptions
because the hub and `q_{j+1}` are sequential in it. Complete it fairly with
`{q_{j+1}, c}` live. Both `q_j` and `q_{j+1}` are sequential at the end, so
`L_j ⋈ L_{j+1}`, and by Cascade Termination the hub delivers `v₁` for
`L_{j+1}`.

At the end, add all of `X`. If the last fuse used, `q_m`, is still sequential,
then `L ⋈ L_m` at the end, `d` delivers `v` for `L`, and the hub has delivered
`v₁` for `L_m`. This contradicts Agreement.

The whole difficulty is in choosing which part of the cone to add at each
stage, so that the fuse about to go live is never exposed. A fuse that went
live at stage `t` has acted on what it had seen by then; any event of that fuse
in the cone that is added later is incomparable with those actions and exposes
it. So the schedule (`LowerBound/FuseLowerBound/Schedule.lean`) is: `Y₁` is empty, and
`Y_{t+1}` is the largest downward-closed part of `X` that contains no event of
`q_t` outside `Y_t`.

Depth enters through one lemma (`Y_depth`): an event of the cone outside
`Y_{t+1}` lies above a chain `x₁ ≪ x₂ ≪ ⋯ ≪ x_t` in which `x_s` is an event of
`q_s`. So a cone of depth less than `t` is contained in `Y_{t+1}`
(`Y_covers`). With `D` fuses the adversary can run `D` stages, which refutes
any delivery of depth less than `D`.

Two refinements raise this to the stated bounds. First, the adversary numbers
the fuses so that the deliverer is `q₁`. The last event of any chain it has to
wait for is then by a different fuse, hence strictly below `d`, which gains one
level (`Y_covers_top`, `no_shallow_top`). Second, if the delivery comes after a
proposal, the deliverer's events have depth at least `2`, so the chain starts
one level higher (`Y_depth_two`, `no_shallow_proposal`).

The honesty hypothesis on the cone cannot be dropped. In a `Q`-only branch
where all but one member of `Q` equivocate, `⋈seq` disconnects every other
learner, and no proposal is unique; a protocol may deliver quickly there
without ever violating Agreement or either termination property.

### 9.5 Instances of the lower bound

`LowerBound/HBB4Analysis/HBB4Protocol.lean` defines `hbb4Protocol` from the original
`ThyHBB4C` backward rules, environment rules, and forward rules, with the
abstract `Deliver` read as `DeliverSlow`. Locality, free proposals, the two
fairness projections, and correctness are proved there under the extra
parameter `Completion σ T κ`. That parameter is false on the finite two-fuse
environment of Section 5.6, so this conditional instance cannot be
instantiated there; finiteness and the bound `maxDepth ≤ D − 1` do not fix
the stale obligation.

`LowerBound/HBB4Analysis/StableFairness.lean` defines the repaired theory of Section 5.6.
Voting obligations retain their actual observation or certificate trigger, but
test `UoO` at the final world. Transfers also test final correlation, replacing
the historical `⇕` condition. Echo and delivery obligations, backward rules, and
environment rules retain their original meaning. The definition is
retrospective; no online scheduling theorem is asserted for it.
`StableCompletion.lean` and `StableSaturation.lean` prove finite completion for
the canonical vocabulary on finite fuse topologies (Section 9.6). The resulting
`HBB4.Stable.finiteProtocol B` is an unconditional `Protocol`;
`finiteProtocol_correct` proves its three correctness properties, and
`finiteProtocol_covers` verifies the environment hypothesis of the universal
lower bound, so `finiteProtocol_depth_bound_proposal` applies that bound with
no completion premise left. HBB4CLocal (Section 5.7) is a second unconditional
instance, and `HBB4.Early.finiteProtocol` (Section 10.1) attains the bound.

### 9.6 Nonvacuity and finite completion

The lower bound needs only `D + 1` distinct participants and `D + 2` distinct
values/learners, and its environment-coverage hypothesis is restricted to the
fuse topology. Both restrictions matter. With infinitely many distinct
learners the protocol class is empty: complete a single proposal fairly with
the hub live, and Happy Termination requires the hub to deliver for infinitely
many learners having quorum `{c}`, impossible in a finite history.
`correct_impossible` and `HBB4.completion_impossible` in `Vacuity.lean` prove
this.

With finitely many learners the class is inhabited:
`HBB4.Stable.finiteProtocol_correct` holds for every budget on `Fin (B + 2)`
participants and `Fin (B + 3)` values. For `B ≥ 1`,
`Stable.finite_live_exact_witness` gives a fair execution with a live main
quorum and a measured delivery at `B + 4`.

Finite completion of the repaired theory is split into independently checked steps:

1. `ObservationClosure.thyLive` adds two full-history null layers, one world
   per live participant in each layer. The first layer supplies live witnesses
   for `K E` and `Q_l E`; the second observes them. Atom witnesses are retained
   old events. Witness replacement keeps the same participant, so it works
   for every outer learner list, including the empty list. No recursive
   Knowledge grammar beyond the repository's `E`, `K E`, `Q_l E` is assumed.
2. `Stable.Construction.initial_good` establishes backward rules, the
   environment, observation closure, old-history inclusion, and unchanged
   sequentiality for every participant. Only designated live participants
   gain worlds, and no proposal is added.
3. `grow_good` appends one enabled action with the whole current history as
   its past, then restores observation closure. `eligible_local` checks the
   exact same-signer `VoteNE` condition using current final `UoO` and correlation.
   The proof does not assume that an old `UoO` remains true.
4. `FiniteSaturation.exists_saturated` maximizes the finite number of
   participant/action pairs already performed. An enabled missing pair would
   permit `grow_good` and strictly increase that number, a contradiction.
   Enabledness need not be monotone. The old performed pairs are retained.
5. `forward_of_saturated` proves all repaired forward rules at the resulting
   history; `completion` packages the full extension interface.

With `p` participants and `v` values/learners, at most
`p * (v + (B + 3) * v * v)` different new pairs are needed: echoes,
votes at ranks `0,…,B`, slow deliveries, and fast deliveries. Old prefixes may
have arbitrarily high vote ranks; those worlds are fixed and do not make this
new-action set infinite. Observation layers add only null worlds.

No new participant becomes nonsequential. On the fuse topology this preserves
the globally sequential hub and at least one fuse, so `EnvOK` holds and
`maxDepth ≤ D − 1 = B` remains valid. The construction fixes the original
topology and correlation function and marks exactly the requested participants
live at every prehistory.

`Stable.Construction.finite_completion` therefore has no completion
hypothesis. Together with `Stable.finiteProtocol_correct` it resolves finite
nonvacuity of the general lower bound. This is a theorem about retrospective
fairness; neither an online scheduler nor hiding completion for this repaired
positive-budget theory is inferred from it.

## 10. Protocols that attain `B + 3`

Four constructions attain the fuse lower bound. They differ in what they
assume about communication and in which topologies they cover.

### 10.1 Full observation of silent participants: the early protocol

For every `B ≥ 1`, `HBB4.Early.finite_depth_tight` proves that a correct
protocol on the finite `B + 1`-fuse topology attains depth `B + 3`, with an
honest `Q`-only delivery cone satisfying `AfterProposal`, in a fair execution
with exactly `Q` live. Its environment covers all models required by the
universal fuse lower bound. Consequently **`B + 3` is the exact fuse bound
under the literal `Protocol` definition**.

The construction in `LowerBound/EarlyDelivery/EarlyDeliveryProtocol.lean` is precise:

* Its permitted event histories satisfy the unchanged HBB4C backward rules.
* Its abstract delivery symbol is `Vote_B`, rather than `DeliverSlow`.
* Its fairness is the repaired `Stable.Fair` together with `FullObservation`:
  for every actual non-null world `s` and every live participant `p`, some
  actual world of `p` has that exact `s` in its strict past. The author of `s`
  need not be live. Null worlds are not subject to this requirement.

Single decision-rank votes already agree. If two finally correlated learners
had differently valued rank-`B` votes, `VM.conflicting_rank_lt` would make one
of those ranks strictly smaller than the realized depth, while `Depth` bounds
that depth by `B`. This proves Agreement without fairness.

For Happy Termination, the unique proposal determines echoes, a live quorum
supports rank zero, and the repaired progress rules reach rank `B`. For
Cascade Termination, `FullObservation` delivers the source rank-`B` vote to
all live participants even when its author is silent. Its rank outranks every
conflicting vote in the relevant row, enabling transfer and the destination's
rank progression. These are `Early.livenessOne_vote` and
`Early.livenessTwo_vote`.

Finite completion is constructed, not postulated. The finite saturation proof
maintains `Good` and `AllAtomsObserved` together, restoring observation closure
after each new action. The terminal null layers do not demand further null
observations. Thus the stronger dissemination condition is consistent with
finite histories. `Early.Construction.finite_completion` supplies every field
required by the abstract completion interface.

For the witness, the round construction's rank-`B` vote by `q₂` has depth
`B + 3`. Complete that history with `Q` live. The same vote tuple is retained,
so its depth and causal cone remain unchanged. The protocol still permits its
ordinary `DeliverSlow` events; those are not its abstract delivery event.

### 10.2 Original communication and hiding completion: own-vote recovery

The full-observation construction does not meet this restriction:
`Early.finiteProtocol_not_hiding_completion` proves that failure for every
budget. A **different protocol** does meet it. The kernel-checked construction
in `OwnVoteWitness.lean`, explained in [`own-vote-recovery.md`](own-vote-recovery.md), works on every finite fuse
topology with `D ≥ 2`, environment budget `B = D−1`, and decision rank
`r = B−1`. Its exact fair witness has depth `r+4 = B+3`.

The protocol keeps the original echo and vote backward prerequisites. Votes
are restricted to the learner's minimal quorum. Through rank `r`, the hub
follows the matching same-rank fuse vote for a side learner. At rank `B`,
that extra follower restriction is removed, allowing the live hub to use an
already known decision certificate for recovery. Deliveries require rank-`r`
certificates. Fast delivery is not part of this protocol.

Its voting progress condition is the exact local `VoteNE` permission: only
conflicting **own** votes at the prospective rank need a higher same-valued
witness. It does not require `UoO` against every observed vote. Obligations are
tested at each live participant's greatest actual null world's strict past,
which includes every own non-null event and all earlier observations. There
is no final-global-information guard. Fairness consists of these local action
obligations, the terminal null worlds, and the original restricted `ThyLive`.

Two checked results make the safety and local permission arguments work:

* `CertificateSafety.conflict_certificates_strict_depth` proves that opposed
  rank-`r` certificates force `r+2` row changes. Therefore decision certificates
  already agree when the budget is `B=r+1`.
* `OwnCompatibility.row_eq_after_conflict` proves that observing opposed
  rank-at-least-`r` votes exhausts that budget: the observer's entire anchor
  row equals its row at every later possible world. This prevents a hidden
  later disconnection from invalidating the supporting higher vote used in a
  same-signer switch.

For Cascade from the main learner to a live side learner, the live fuse has
its own vote from the source certificate. The checked own-compatibility lemma
makes the target votes locally permissible. A conflicting hub vote would
itself complete a side certificate; the row-exhaustion and certificate-safety
lemmas exclude that blocker. The two live actors can therefore advance the
target quorum through rank `r`.

For Cascade from a side learner, the live hub already observes that source's
complete decision certificate, because its own rank-`r` vote followed the
matching fuse vote. It can emit the recovery vote at rank `B`; this outranks
every target decision rank and permits the target quorum's ascent. If the main
quorum is live, all fuses are sequential and the main correlation row has depth
zero, giving vote uniqueness directly. Independent learners use their live hub
certificate. These cases exhaust the topology.

The proof does not add a signer-delivery axiom. In `ThyLive`, outer learner
list `[L,Li]` has minimal-quorum intersection `{qi}`, and `[O]` has intersection
`{c}`. The existing event Knowledge scheme with those lists supplies a same-
signer, same-label event to every live observer. It need not be the identical
stored tuple, and no proof step assumes that stronger conclusion.

Finite completion saturates the finite participant/action pairs using only
a permitted visible prefix. Every new event follows the current visible
history. The visible prefix already includes every old event of each live
actor, so global sequentiality of the hub and an intact fuse is preserved.
The fuse environment theorem preserves the depth budget. Two null passes
preserve the local guards and establish all restricted Knowledge schemes.
No proposal is added and no hidden old world is newly observed. This proves
both ordinary completion and `HidingCompletion`.

The full protocol and all completion and correctness obligations are checked
in `OwnVoteRecovery.lean`. `OwnVoteWitness.lean` proves the exact fair witness
and `HBB4.OwnVoteRecovery.finite_depth_tight`.

The supporting `CertificateSafety` and `OwnCompatibility` results are checked
in Lean. `OwnVoteRecovery.lean` and `OwnVoteWitness.lean` check the complete
second `Protocol`, its hiding completion, correctness, and exact witness.

The deterministic regression in
[`audits/own_compatible/RECOVERY.md`](../audits/own_compatible/RECOVERY.md)
checks the 38-world hub-follows counterexample after 13 permitted recovery actions and four null
worlds. Its 55-world execution satisfies the own-vote local rules and all 1,838
Knowledge obligations; both live actors deliver the value that blocks the hub-follows candidate
for `L₃`:

```sh
python3 scripts/check-own-compatible.py --fixture audits/own_compatible/recovery.json
python3 audits/crossed_fuses/check.py
python3 audits/crossed_fuses/expand.py
python3 tools/fuse_check/test_gen.py
```

The fixture checks one execution. The universal claim follows from the complete
mathematical proof and its checked core lemmas, rather than from the regression.
The original “hub follows” and preferred-fast0 candidates remain refuted; the
new protocol changes their progress rule and permits the additional recovery
rank explicitly.

### 10.3 Why the fuse argument stops at `B + 3`

The staged proof refutes a delivery unless its cone has, for every ordering of
the fuses, a causal chain visiting them in that order, starting above a proposal
and ending strictly below the delivery. A proposal followed by `D` rounds in
which every fuse observes the whole previous round meets that condition at
depth `D + 2 = B + 3`. `FuseScheduleLimit.early_delivery_stops_schedule`
checks the actual recursive schedule's noncoverage at that depth, for every
ordering of the fuses. The early protocol realizes exactly that depth, so no
strengthening of the abstract theorem on the same topology can raise it to
`B + 4`.

The theorem assumes `B ≥ 1`. At `B = 0`, the one-fuse quorum is a singleton and
the required `AfterProposal` witness is impossible at any depth. The separate
three-acceptor problem in Section 12.1 has non-singleton quorums and must be
analyzed independently.

### 10.4 Every stable exposure-based topology: frozen-row recovery

The complete construction is in `LowerBound/Recovery/FrozenRecovery*.lean`. Its detailed
proof and rule list are in [`frozen-row-recovery.md`](frozen-row-recovery.md).
The parameter is a positive uniform budget `B = r + 1`.

#### Local permissions

Normal echoes and votes retain the original prerequisite and non-equivocation
rules. Normal votes have ranks `0,…,B`. A rank-`r` vote for `(a,v)` is **direct**
when its own strict past has an `a` echo quorum for `v`. For positive `r`, its
rank-`r−1` vote certificate is required as well. An external normal decision
requires either an `a` quorum of direct rank-`r` votes or an `a` quorum of
rank-`B` votes.

A participant seeing two different normal vote values at ranks at least `r`
within its current row may issue `Trigger(C,a)`, where `C` is exactly that row.
The conflict uses all `B` permitted row changes. The checked row-exhaustion
lemma proves that every member of `C` has the same row `C` at every later
observer, including every final observer. Thus each actual trigger names one
complete nonempty final equivalence class. Actual trigger tags coincide or
are disjoint.

After observing a trigger, a participant may issue `Seal(C)`. Its signed
strict past reports its own earlier normal votes. After its own seal it may
issue neither a direct rank-`r` vote nor a rank-`B` vote for any learner in `C`.
A quorum of seals for any learner in `C` is a handoff certificate. It nominates
values from reported rank-`B` votes if any exist; otherwise from reported direct
rank-`r` votes. If neither exists, it nominates nothing.

Recovery has one `EchoR(C,v)` choice per sequential participant and class,
followed by `ReadyR(C,v)` from either a quorum of those echoes or another ready
vote. A recovery delivery for `b ∈ C` requires a visible trigger and a ready
quorum for any learner in `C`. All three decision modes emit the same original
`DeliverSlow(b,v)` event. Auxiliary labels have distinct fixed encodings and
never denote an ordinary two-argument HBB vote.

#### Why the handoff is safe

If any normal decision of `v` exists in `C`, every handoff for `C` nominates
`v`. Its seal quorum meets the deciding quorum at a globally sequential signer.
That signer's supporting vote must precede its selected seal; the reverse
order is forbidden. The value is therefore reported even if the decision
itself is hidden or occurs after the handoff. Rank-`B` reports agree by the
normal conflict theorem. Direct reports agree by their echo certificates.
When a rank-`B` report takes priority over a direct decision, the rank-`r`
certificate below that report agrees with the deciding rank-`r` certificate.

All recovery ready votes have a recovery echo quorum in their strict causal
ancestry. Two such quorums in the same frozen class meet at a globally
sequential signer, so the one-echo rule makes their values equal. If a normal
decision exists, the handoff theorem also makes every recovery echo agree with
it. These cases prove agreement among every pair of finally correlated normal
or recovery decisions. `FrozenRecovery.outcomes_agree` proves the safety
argument; `Concrete.agreement` applies it to the actual local rules and actual
external delivery symbol.

#### Why a hidden decision still propagates

For a normal source decision, final quorum intersection supplies a live signer
of its rank-`r` or rank-`B` support. Event Knowledge communicates a vote with
that label to each live observer. The proof needs neither the hidden source
certificate nor the same signed tuple.

If any live observer sees a high-rank conflict in the target's row, terminal
saturation produces its trigger. Observed-event Knowledge communicates the
tag. The live target quorum then seals; quorum Knowledge supplies a handoff;
every handoff nominates the source value. Recovery echoes, ready votes and
external deliveries follow through that live quorum.

If no such trigger is visible, the source vote outranks every conflicting
normal vote visible at a live target observer. No own seal blocks that target.
Rank-zero transfer is allowed from **any normal rank**. Normal vote saturation
then constructs all ranks through `B`, followed by delivery. A recovery source
instead propagates its ready label through a live quorum intersection. Its
trigger is in its causal ancestry, so the same ready value reaches every live
target participant. `Concrete.Progress.livenessOne` and `livenessTwo` prove
these obligations using the original `ThyLive` as their only communication
theory, together with the concrete backward guards, environment and terminal
action obligations.

#### Completion and attainment

Fairness requires the original `ThyLive`, an actual greatest own null world for
each live participant, and saturation of the exact local permissions there.
Normal and recovery echoes are owed only before that participant has made its
first echo of the relevant kind. Every other enabled action is owed directly.

The completion construction retains the entire old global history and extends
only the allowed visible subhistory. It appends a missing enabled action by a
live participant and closes visibility with two null layers. Finite saturation
terminates because there are finitely many participant/action pairs; it does
not assume enabledness is monotone. Appending these worlds preserves all
previously sequential participants, so action-independent environment stability
keeps the exact original budget and coherence. Null invariance equates the
terminal action tests with the saturated visible history. `HiddenObservation.thyLive`
proves the full restricted Knowledge schemes in the retained hidden history.
Every new action is by a chosen live participant, sees no forbidden old world,
and is not a proposal. `Concrete.completion` explicitly proves these
properties and supplies the `hidingCompletion` theorem.

For every nonsingleton quorum, schedule one proposal, parallel echoes, parallel
normal vote rounds `0,…,r`, and the external direct decision. Their depths are
`1`, `2`, `3,…,r+3`, and `r+4 = B+3`. Every decision-rank vote in this chosen
schedule is direct because it sees the echo quorum. This is a property of the
witness, not of arbitrary single-value schedules. The prefix satisfies the
actual local permissions. One admitted environment and stability admit this
fully sequential prefix; completion makes it fair without changing the
measured tuple or introducing another proposal. `Concrete.goodCase` proves the
combined statement, including exactly one proposal **world**, rather than just
one proposed value.

HBB4CLocal's stability premise suffices for every exposure-based correlation.
`EnvironmentTransfer.of_exposure` proves this by an injective relabeling that
preserves exact tuple equality, past-list structure, accessibility and
sequentiality while making the original echo/vote/delivery backward antecedents
false. Exposure-based `κ` is unchanged, so the rule-dependent stability
theorem applies and its standard-environment conclusion transports back.
The relabeling is an auxiliary proof operation, not a protocol action or a
change of the fixed correlation in the resulting protocol.

This closes the positive-budget gap for the stated finite stable class. The
fuse lower bound supplies `B + 3`; the general construction attains it under
the original communication restriction. Zero budget remains the separate
four-level, two-value theorem. Arbitrary label-sensitive correlations remain
outside this upper-bound theorem, and the checked matching clock refutes that
broader claim rather than leaving it as an assumed generalization.

### 10.5 Every globally causal correlation, with full observation

#### The general globally causal construction

`CausalProtocol.lean` defines a concrete protocol for every finite canonical
signature, topology, and globally causally monotone correlation function.
`Causal.protocol_covers` accepts every standard model, without requiring it
to be an execution. `Causal.protocol_correct` proves Agreement and both
termination properties. `Causal.Witness.fair_exact` supplies the exact
`B + 3` fair witness for every value and nonsingleton quorum.
[`global-causal-early-delivery.md`](global-causal-early-delivery.md) states the
complete rules and fixed-signature encoding.
`EncodedCausal.Witness.exists_protocol` in `EncodedCausalWitness.lean`
packages the full result over the caller's original abstract signature and
correlation function, including standard coverage and all exact witnesses.

A standard history satisfies `EnvOK`, `Coherent`, and `DepthLE B`.
The original abstract delivery symbol is interpreted internally as the
rank-`B` vote. Ordinary echo and vote prerequisites are permitted through that
rank. Every delivery also checks compatibility with prior deliveries in the
symmetric-transitive closure of its local correlation relation, without
adding reflexivity. When the strict past is nonstandard, an observed proposal
with that same compatibility guard supplies an additional recovery rule.

The environment explicitly requires `EnvOK`. It admits all standard histories
and all histories with at most one proposed value, and closes those bases
under full-history appends and parallel null layers. The unique-proposal
bases provide the honest witnesses; they do not restrict coverage of arbitrary
standard prefixes with conflicting proposals.

`Causal.strong` proves agreement separately at every final observer. Standard
bases use the decision-vote conflict theorem. Single-proposal bases use
causal provenance. A full-history append satisfies
`κ(q,H+t) ⊆ κ(t.place,H)` by global causal monotonicity, so the compatibility
guard preserves that invariant. Null layers add no deliveries and preserve
it as well. The same inclusions and preservation of sequentiality maintain
`EnvOK`.

Finite saturation discharges enabled echo and vote pairs in standard histories
and enabled recovery deliveries in nonstandard histories. Eligibility need
not be monotone. Two null layers establish restricted `ThyLive` and complete
event observation after each step. The saturated history satisfies both
model-local termination implications. Thus the semantic fairness clauses are
proved for every completion, rather than supplied as construction assumptions.

The exact witness consists of a proposal, parallel echoes, and parallel vote
ranks `0,…,B` in the chosen quorum. All labels carry one value, so the
compatibility guards hold. Its history is admitted even if it is nonstandard.
Completion with exactly that quorum live preserves the measured tuple,
`AfterProposal`, honesty, and exact depth. No reverse implication from `env`
to coherence or budget is asserted for this generic result.

#### Exposure-based correlation keeps every completion within the budget

The separate proof in [`early-delivery-scope.md`](early-delivery-scope.md)
assumes `κ(p,h,a,b)=F(Seq(h),a,b)`, independently of `p`. Here full-history
appends preserve the complete sequentiality set, correlation, coherence, and
realized depth. Its fair witness therefore remains standard throughout.
It applies to every finite topology of that form, including static
correlation, and needs no recovery environment. The general construction is
checked in `ExposureProtocol.lean` and `ExposureWitness.lean`; the fuse
instance is checked in `EarlyDeliveryProtocol.lean`.

## 11. Correlation that reads deliveries can force any depth

### 11.1 Hiding completion changes the answer to Question B

Question B asks whether **some topology** forces every correct protocol to
need depth `B + 4`, while admitting the relevant good executions. A faster
fuse protocol alone would not answer that existential question. The complete
general construction in
[`global-causal-early-delivery.md`](global-causal-early-delivery.md) does:
for finite participant and value/learner sorts, every fixed topology and
globally causally monotone correlation function admitting an `EnvOK` model
has a correct abstract protocol with a fair exact `B + 3` delivery for every
nonsingleton quorum and every value, with the three required cone properties.
The abstract event signature and correlation function remain fixed.

The construction covers every standard budget-`B` model. Its environment also
accepts specified recovery extensions after coherence or the depth budget
fails, while preserving `EnvOK`. Its fairness includes full observation of
silent participants' non-null tuples. The original five-field interface and
one-way environment coverage permit both choices. The measured witness may
use such a recovery extension; the original theorem's conclusion quantifies
over all environment executions, so that is sufficient to refute its proposed
`B + 4` strengthening.

Requiring `HidingCompletion` in addition changes the answer. For every `B ≥ 1` and `N ≥ 3`, the construction in
[`hiding-clock-bound.md`](hiding-clock-bound.md) gives four participants and
two learners with globally causally monotone, globally coherent correlation
of depth at most one. Every hiding-completable protocol covering its standard
budget-`B` models and satisfying `env → EnvOK` must put the specified honest
quorum-only `AfterProposal` deliveries at depth at least `N`. The exclusion is
kernel-checked and does not even need correctness as an assumption. A complete
finite protocol with the original `ThyLive` communication rules has hiding
completion and fair standard witnesses at exact `N` for both values.

Setting `N=B+4` answers the strengthened positive-budget question. Because
arbitrarily larger `N` are also possible, the original inference from a
positive answer to universal HBB4 optimality was invalid. The correlation
function may inspect the fixed delivery atom and its depth; hiding completion
then turns that dependence into a delay requirement.

There is a third reading to distinguish. `Protocol` itself does not require
the fixed function `κ` to be globally causally monotone, although the
existential lower-bound theorems explicitly provide that property. If it is
omitted, the construction in [`environment-filter.md`](environment-filter.md)
forces any chosen minimum delivery depth, with nonvacuous good executions.
The filter is coherent on every admissible model but fails global causal
monotonicity. Thus an affirmative answer in that broader class does not
establish HBB4's communication optimality.

Requiring the reverse environment implication or separately restricting the
measured execution to `Coherent ∧ DepthLE B` changes the abstract negative
statement. The hiding-clock positive result meets both restrictions, in
addition to hiding completion. Question A with the original network
restriction is answered independently by Section 10.2. The `Tri` example
alone does not rule out every `B + 4` lower bound at budget zero; the general
construction, with its explicit hypotheses, is the needed argument.

### 11.2 A globally causal arbitrary-depth bound with hiding completion

[`hiding-clock-bound.md`](hiding-clock-bound.md) gives the complete construction.
Use participants `p,q,x,z`, learner `L` with principal quorum `{p,q}`, and
learner `O` with principal quorum `{x}`. There are no correlations between
distinct learners. `L` is always self-correlated. For the fixed threshold `N`,
let `Shallow(h)` mean that some `Deliver(L,v)` tuple of depth below `N`
belongs to `h`, and let `HasZ(h)` mean that an actual tuple at `z` belongs
to `h`. Define recursively

\[
K(h)\iff
\bigl(\operatorname{Seq}_x(h)\lor
      (\operatorname{Shallow}(h)\land\operatorname{HasZ}(h))\bigr)
\land \forall t\in h,\ K(t.\operatorname{time}).
\]

`O` is self-correlated precisely when `K` holds. The recursive conjunct makes
this correlation globally causally monotone; its diagonal form makes it
globally symmetric and transitive. Every `O` row is either `{O}` or empty,
so its realized depth is at most one. These properties are checked in
`HidingClock.lean`.

Suppose a protocol admits an honest `{p,q}`-only `AfterProposal` delivery below
`N`. Locality restricts it to its cone, and free proposals add two incomparable
proposal tuples at `x`. Every actual strict past is `x`-free, but `x` is
nonsequential at the final history. There is no tuple at `z`, so `O` loses its
self-correlation only at that final history. This is an `EnvOK`, coherent,
depth-one prefix and must be covered for every `B ≥ 1`.

A causally minimal proposal before the delivery has an author `a` different
from the deliverer. Apply hiding completion with exactly `{a,z}` live and
only the delivery's strict past visible. The proposal at `a` forces an actual
tuple at `z` by `fair_observes`. Every actual strict past remains `x`-free,
since the two old `x` tuples are hidden and no new tuple may be authored by
`x`. Thus every recursive conjunct remains true. The retained shallow delivery
and new `z` tuple reactivate `O`'s self-correlation at the new final history.
`EnvOK` now requires `x` to be sequential, contradicting its retained forks.
`HidingClockExclusion.Finite.delivery_depth` checks the full universal argument;
it uses neither correctness nor an environment assumption on the measured
execution.

`PaddedEcho.Clock.attainable` checks nonvacuity and attainment. Use unrestricted proposals, own-value
consistent echoes, and a delivery requiring its principal echo certificate
and local depth at least `N`. Its fairness is `ThyLive` plus positive echo and
delivery progress. Visible-history saturation with null padding proves both
ordinary and hiding completion. Since no shallow delivery is permitted,
`K(h)` equals `Seq_x(h)` on every possible history. This preserves `EnvOK`
during completion. A proposal, parallel echoes by `p,q`, `N−3` null tuples,
and a delivery by `q` give an honest `Q`-only `AfterProposal` witness at depth
exactly `N`. Completing with exactly `Q` live preserves it. The witness itself
has realized correlation depth zero, and the protocol's environment is wholly
standard for every `B ≥ 1`.

The lower exclusion, correlation properties, full attaining protocol,
completion, and fair exact witnesses are **kernel-checked**. Choosing
`N=B+4` settles the strengthened question; choosing larger `N` disproves the
original inference that this existential question identifies a universal
`B+4` optimum. The literal history dependence of correlation is essential to
this answer and is stated explicitly rather than excluded by an unstated
restriction.

Original HBB4 itself has hiding completion on this topology. Section 9 of the
note proves that for this topology at `N=B+4`,
using the original historical forward rules. The checked slow-delivery bound
eliminates all shallow deliveries, so `K` reduces to `Seq_x`. Every `L` vote
has the one globally consistent `L` echo-certificate value. Every `O` vote
has an ancestral echo at `x`: if `x` remains sequential in the current visible
history, those values agree; if it has equivocated, the current `O` row is
empty and `VoteNE` imposes no restriction. The ancestral singleton echo also
discharges old transfer obligations after the row disappears. Finite visible
saturation therefore proves hiding completion. The ordinary proposal, echo,
and ranks `0,…,B` give the matching depth-`B+4` witness.
`HBB4.Clock.correct`, `hiding_completion`, and `fair_exact` check the full
instantiation of original HBB4 on this topology.

### 11.3 Per-model coherence alone permits an arbitrary delay

[`environment-filter.md`](environment-filter.md) uses two learners with
disjoint quorum bases and defines `κ_N` to be identity until a delivery of
depth below `N` is observed, and universal thereafter. Such a delivery would
make the disjoint quorums correlated at the final history, contradicting
`EnvOK`. `EnvironmentFilter.protocol_delivery_depth` checks that exclusion
for every abstract protocol whose environment implies `EnvOK`.

A complete finite protocol with echo certificates and a local delivery-depth
guard has ordinary and hiding completion, and a fair honest `Q`-only witness
at exact depth `N`. Every admissible history has constant identity correlation
and realized depth zero. The function itself is not globally causally monotone;
`EnvironmentFilter.not_causallyMonotone` proves its failure on an inadmissible
singleton history. Setting `N=B+4`, or any larger threshold, settles precisely
the broader per-model formulation.

## 12. Zero budget

At budget zero no correlation row changes, HBB4 is essentially Bracha's
protocol, and it delivers at depth 4. Four is the worst-topology optimum for
two values, but a protocol that favours one value can deliver it at depth 3,
and particular topologies have optimum 2 or 3 (Section 1.3).

### 12.1 Hiding completion and the three-acceptor topology

`Protocol.HidingCompletion` in `LowerBound/FuseLowerBound/OneRound.lean` lets the adversary
choose a downward-closed set of visible old worlds, including all old worlds
of participants designated live. A fair extension may observe no other old
world at a newly added world. The ordinary `fair_completion` field does not
impose this restriction.

On `Tri`, the distinct acceptors are `x,y,z`; every learner's minimal quorums
are `{x,y}`, `{x,z}`, and `{y,z}`; correlation is constantly total. Applying
`EnvOK` to two quorums whose only common participant is a specified acceptor
forces that acceptor to be sequential. Thus all three acceptors are sequential,
though some may be silent, and every realized row depth is zero.

`one_round_impossible` remains a **two-value** theorem. It excludes a pair of
oppositely backed deliveries of different values when each side acceptor has
heard nothing from the common acceptor. `one_round_depth` gives its depth form:
under its exact cone and proposer hypotheses, at least one of the two deliveries
has depth at least four. It does not exclude every individual depth-three
delivery.

The proof hides the first delivery and the common acceptor's events, completes
with the two side acceptors live, and uses Cascade to obtain a re-delivery.
It then grafts the other value's cone into the visible execution. All acceptors
remain sequential, contradicting Agreement.

Both questions about this example have kernel-checked protocol constructions,
explained in [`b0-analysis.md`](b0-analysis.md):

1. The original HBB4 rules, with uniform budget zero, finite sorts, and a
   faithful event vocabulary, admit hiding completion on `Tri`. Constant total
   correlation makes all votes agree and makes every echo certificate agree
   with them. The supporting lemmas are checked in `B0Analysis.lean`.
2. A single-delivery strengthening is false even with `HidingCompletion`.
   A distinguished-value Paxos construction accepts value zero at ballot zero
   directly after its proposal. Positive ballots use explicit prepare, promise,
   request, and accept rules. A quorum of initial accepts gives a depth-three
   delivery; recovery through a live quorum gives hiding completion from every
   valid finite prefix. Its exact local rules, safety induction, and semantic
   fairness predicate are supplied in the note.

The second protocol permits that shortcut for only one value. It therefore
satisfies the original two-value lower bound. Its fairness is a semantic
progress condition whose finite hiding completions are constructed; no claim
of Paxos termination from `ThyLive` alone is made.

These examples rule out the proposed single-delivery bound on `Tri`. They do
not, by themselves, refute an existential stronger bound on a different topology.

### 12.2 Original HBB4 on `Tri` and the asymmetric protocol

The zero-budget completion proof uses two checked facts:
`HBB4.ZeroBudget.votes_agree` and `echo_certificate_agrees_vote`. They require
backward rules and the constant-total-correlation environment, not fairness.
Visible-history saturation can therefore add required rank-zero votes without
introducing a value conflict. Appending two null layers establishes the
restricted Knowledge schemes while retaining hidden old worlds in the global
history.

The shallow counterexample is a different protocol with complete rules in
[`b0-analysis.md`](b0-analysis.md). Its distinguished value is accepted at ballot
zero after a proposal. Other values use numbered recovery ballots. The proof
checks safety by induction over ballots and constructs every hiding completion
using a live quorum and a ballot above the visible prior ballots. Its semantic
fairness condition is explicitly specified and satisfied by that construction.
This is a complete checked Lean `Protocol` record: `Asymmetric.protocol`,
`protocol_correct`, `protocol_hiding`, and `fair_depth_three` in
`LowerBound/HBB4Analysis/AsymmetricProtocol.lean`.

### 12.3 Depth four is optimal when no row changes

*Optimality of the depth.* `LowerBound/HBB4Analysis/LocalThreeAcceptors.lean` settles the case
in which no correlation row changes. The class is: three acceptors `x`, `y`,
`z`, every learner's quorums are the sets containing two of them, and all
learners are always correlated (`maxDepth_zero`: the realised depth is `0`). The
last-tuple rules with budget `0` are a protocol there for any finite set of
participants and learners and any type of values (`ThreeAcceptors.protocol`),
correct for the learners, with hiding completion, covering the environment.
`ThreeAcceptors.exact` gives fair single-proposal executions, with exactly a
side quorum `{x, z}` or `{y, z}` live, that deliver at depth exactly `4`.
`ThreeAcceptors.lower_bound` is `one_round_depth_of`: for every protocol with
Agreement, Liveness 2 from `L` to itself (`Protocol.SelfCascade`), hiding
completion and the same environment, a delivery of `v₀` through `{x, z}` and a
delivery of `v₁ ≠ v₀` through `{y, z}` cannot both have depth below `4`.
`ThreeAcceptors.tight` checks that the executions of `exact` satisfy every
hypothesis of the bound. So `MaxDepth(L) + 4` is optimal on this class.

Two limits of this statement are real and not artefacts of the proof. It is
about two values: a protocol may privilege one value and deliver it at depth `3`
(`Asymmetric.fair_depth_three`). And it does not extend to rows that change: on
the finite fuse topology with budget `B ≥ 1`, every slow delivery of the
last-tuple rules has depth at least `B + 4`, while the own-vote recovery
protocol, correct, with hiding completion and the same communication
assumptions, delivers at `B + 3` (`Local.fuse_gap`), which is the lower bound
there. Frozen-row recovery (Section 10.4)
extends the `B + 3` upper bound to all finite stable exposure-based
environments. The matching clock separately forces `B + 4` because its
correlation relation reads delivery depth; it is outside that class.

### 12.4 No one-fuse witness at budget zero

The qualification `B ≥ 1` is necessary for this witness shape. At `B = 0`,
the main quorum has one participant. Any proposal ancestor in a `Q`-only cone
is then by the deliverer; `AfterProposal` would require a still earlier proposal
ancestor of that world. Minimality in the finite history gives a contradiction.
`BudgetDepth.no_afterProposal_one_fuse` proves this at every depth, independently
of the HBB4 rules.

## 13. Refuted candidate protocols and the limits of the proof techniques

### 13.1 The “hub follows” and preferred-fast0 candidates fail Cascade Termination

The hub-follows candidate lowers the decision rank by one and makes the hub
follow fuse votes. A fixed finite certificate shows it fails Cascade
Termination. The exact candidate and all 38 worlds are documented in
[`audits/hub_follows/COUNTEREXAMPLE.md`](../audits/hub_follows/COUNTEREXAMPLE.md).
Reproduce the check from the repository root:

```sh
python3 scripts/check-hub-follows.py --fixture audits/hub_follows/counterexample.json
```

The environment has three fuses and budget two. The candidate decides at rank
one, restricts voting to the learner's minimal quorum, and requires a hub vote
for `Lᵢ` to follow the same-rank, same-value vote by `qᵢ`. These restrictions
also guard its forward obligations. Thus the checker does not demand events
that the candidate itself forbids.

The trace satisfies every backward rule, both the original historical and the
repaired final-guard forward variants, the restricted `ThyLive` schemes, and
the fuse environment. Its row depths are `2,1,2,2,0` for `L,L₁,L₂,L₃,O`.
There are 116 enabled historical forward checks, 113 enabled repaired forward
checks, and 1,192 Knowledge consequences. These are complete checks of this
finite certificate, not a search-based absence claim and not a Lean theorem.

The obstruction is concrete. `q₃` first votes for `h` at rank zero. Before
learning `q₂`'s conflicting branch, it observes a higher vote for `x` from
`L₂` and legally changes to `x`. All fuses then vote for `x` at rank one,
and `L` delivers `x`. A separate rank-one `h` vote for `L` remains justified
by the older rank-zero certificate. Old signed votes are not deleted by a
later switch.

Finally `q₁,q₂` are exposed, `c,q₃` are live, and the correlation class of `L`
is `{L,L₃}`. Both live participants observe the opposed rank-one main-learner
votes, with no higher vote. Both `UoO(L₃,x)` and `UoO(L₃,h)` are false.
All enabled obligations are discharged, but no `L₃` vote or delivery exists.
The source delivery, final correlation, and live target quorum therefore
satisfy Cascade's antecedent while its conclusion fails.

This refutes this candidate at three fuses. It does not refute every possible
hub-based protocol, and does not assert a failure of the original budget-two
HBB4 rules: the candidate deliberately lowered its decision rank to one.

A second attempted shortcut is also refuted. It adds a preferred `Fast0(x)`
that supplies both an echo and a rank-zero main vote, so the preferred value
would save the initial echo step. At three fuses, environment budget two, and
decision rank two, the ordinary-voter version has a 59-world Cascade
counterexample; the quorum-voter/hub-follows version has a 50-world one.
The normal value is delivered, while a retained preferred rank-two vote blocks
the live destination's `UoO` guards. The exact rule definitions, literal-versus-
derived event semantics, and full certificates are in
[`audits/preferred_fast0/COUNTEREXAMPLE.md`](../audits/preferred_fast0/COUNTEREXAMPLE.md):

```sh
python3 scripts/check-preferred-fast0.py --fixture audits/preferred_fast0/counterexample.json
python3 scripts/check-preferred-fast0.py --fixture audits/preferred_fast0/quorum-counterexample.json
```

This second result is also an executable finite check, not a universal
impossibility theorem for value-asymmetric protocols.

`HBB4.three_vote_values` in `FuseVoteValues.lean` proves that at most two
values can receive votes in an original HBB4 execution on the fuse topology. Main-quorum echo certificates all have one value because at least one
fuse stays sequential; every other learner's echo certificate includes the
sequential hub and therefore has the hub's one echo value. Following a vote's
finite causal ancestry reaches such an echo certificate. If the two values
differ, any view observing both certificates observes an exposed fuse at their
intersection. This fact does not imply that the proposed forwarding rules
satisfy Cascade.

### 13.2 The driver candidate cannot supply fair completion

The stated driver candidate cannot satisfy `Protocol.fair_completion`.
`DriverCompletion.lean` proves this as `HBB4.DriverCandidate.no_protocol`.
At `D = 2`, the candidate's decision rank is zero. A kernel-checked ten-world
prefix respects its rank cap, quorum membership, and hub-following rules.
Fuse 2 first observes a main-learner echo certificate for value 1 while
`UoO`, its own-vote licence, and the follower condition hold. It later legally
casts a main-learner rank-zero vote for value 0.

Completing with fuse 2 live makes the historical obligation require its
value-1 vote. Sequentiality puts that vote after its value-0 vote, and
`VoteNE` then requires a positive-rank vote forbidden by the cap. The theorem
applies to any `Protocol` realizing those local rules and admitting the
standard environment. It does not assert that a fair execution violates
Agreement or either termination property. Bounded checking of fair executions
does not establish the extension property needed here.

The conflict lemma has a separate backward-only formulation in
`CappedVoteSafety.lean`: `conflict_yields_strict_depth_chain` assumes only
backward rules, the rank cap, `EnvOK`, and coherence. Its fuse specialization
`conflict_exposes_fuses` proves the corresponding exposed-fuse count.

### 13.3 Static voting orders and crossed fuses

#### The finite voting-order result

The candidate permits votes by quorum members, uses exact own-vote permission,
allows rank-zero transfer from either normal rank, delivers from rank-zero
quorums at budget one, and imposes a fixed strict partial order on each minimal
quorum's decision-rank votes. Its crossed-fuse topology has six participants
and these five minimal quorums:

| Learner | Minimal quorum | Active in the common correlation class while |
|---|---|---|
| `c` | `{x,y}` | always |
| `a1` | `{f1,x,t}` | always |
| `a2` | `{f2,y,t}` | always |
| `cc1` | `{f1,y,s}` | `f1` is sequential in the observer's past |
| `cc2` | `{f2,x,s}` | `f2` is sequential in the observer's past |

Every learner is self-correlated. Two distinct learners are correlated exactly
when both are active. Quorums are the supersets of the displayed minimal sets.

**498 saved counterexamples cover all 390,963 strict partial orders**: three
orders on the two-member quorum and nineteen on each three-member quorum,
hence `3 * 19**4`. Each stored trace uses at most seventeen proposal,
echo, or vote events, a strict global cap of one exposed quorum participant,
and the common live-view restriction. `audits/crossed_fuses/check.py`
independently verifies each trace and enumerates its excluded orders using only
Python's standard library. The order problem is unsatisfiable after replaying
all stored traces against the current SAT formula as well.

The checker enforces two conditions. Distinct indices cannot
stand for an identical `(participant, event label, strict-past set)` triplet.
The sequential quorum-intersection condition is checked at every represented
actual strict past and live final view, not just at the global final history.
For a canonical Lean realization, predecessor lists use increasing indices
without repetitions. Raw Lean prehistories are list-backed and may distinguish
reordered or repeated list entries; they are not quotients by set equality.
Saved search states retain complete traces and parameters, and traces are
revalidated before their order-exclusion clauses are reused.

`audits/crossed_fuses/expand.py` further realizes all 498 counterexamples on the
six participants, assigns the two proposals to actual participants, adds an
explicit hidden source delivery and every required visible live delivery, and
adds two layers of actual live null observations. It checks at most 27 worlds
per execution, full terminal voting obligations, the actual Cascade violation,
all represented environment times, and the three permitted `ThyLive` Knowledge
bodies at every live signer. The pointwise implication for each signer implies
the two outer schemes for arbitrary learner lists. This is executable finite
evidence, not a Lean theorem about arbitrary protocols or about completion.
The distinction between seventeen input events and twenty-seven expanded
worlds is deliberate.

The absence of a counterexample up to sixteen events for topology `T_A` is
only a bounded result. It is not a correctness or completion proof. None of the
SAT queries measures causal delivery depth.

#### Why a voting order also costs depth

Suppose a deciding rank-`r` vote `e` must observe another rank-`r` vote `f`, and
the decision `d` observes `e`. Normal echo/vote prerequisites give

`depth(f) ≥ r + 3`, `depth(e) ≥ r + 4`, `depth(d) ≥ r + 5`.

At `r = B − 1` this is `depth(d) ≥ B + 4`. The proof in
`LowerBound/HBB4Analysis/OrderedCertificateDepth.lean` assumes only the normal echo and vote
prerequisites; it places no original HBB restriction on the competing delivery
rule. `early_certificate_depth` quantifies over every certificate quorum and
requires a follower in each of them. Thus a valid ordering cannot establish the
claimed `B + 3` witness on a quorum whose decision certificate necessarily uses
such a follower. Safety and termination checks alone could not settle the
latency question.

#### The original crossed fuses have no hiding completion at budget one

`CrossedFuseHiding.not_hiding` is stronger than a failure of a particular
protocol. Let a protocol cover every standard budget-one model on the displayed
topology and correlation. Suppose its admissible executions preserve that
budget and its fair admissible executions satisfy the original `ThyLive`.
Then it does **not** have `HidingCompletion`. Correctness is not an additional
hypothesis of this exclusion.

The proof uses six free proposal worlds. `f1` issues two incomparable
proposals. `x` and `y` issue the same proposal value after seeing different
members of that fork. `f2` issues a second, wholly hidden fork. Every actual
strict past exposes neither complete fork; the final history exposes both at
once. Every learner's row changes at most once, and the initial prefix meets
the standard environment. Declare `x,y` live and hide the old `f2` worlds.

The original quorum Knowledge rule forces a live observer to see a `c` quorum
of the common proposal label. Sequentiality of the live signers forces that
observer to see both relevant `f1` branches, even if Knowledge supplies later
tuples carrying the same label. Hiding excludes the `f2` fork from this new
view. Along a causal chain, `cc1` therefore disappears before `cc2` disappears
at the retained global final history. The row changes twice, contradicting
budget one. `simultaneous_exposure` checks the initial prefix;
`local_not_hiding` specializes the contradiction to HBB4CLocal.

A global cap of one exposed participant in the SAT search excludes this
simultaneous-fork prefix. That cap was an **extra** restriction, not equivalent
to the Lean bound of one row change along each causal chain. Its use explains
why a bounded HBB4CLocal control did not expose the completion obstruction.
Consequently `T_X` cannot witness the originally requested lower bound among
environments where HBB4CLocal has the required hiding completion.

#### A stable crossed-fuse topology

`LowerBound/HBB4Analysis/CrossedFuseStable.lean` adds two independent, self-only correlated
learners: one with minimal quorum `{f1,f2}`, the other with minimal quorum `{s}`.
It keeps the five displayed quorum systems. The exact standard-environment
condition becomes: `x,y,t,s` are globally sequential and at least one of
`f1,f2` is globally sequential (`environment_iff`). Preserving the previously
sequential participants preserves this condition; its exposure-based
correlation is null invariant. The row-change depth is at most one.

The module proves environment stability, ordinary completion, a concrete
HBB4CLocal protocol, correctness, hiding completion and environment coverage.
For every value, `CrossedFuseStable.Witness.exact` gives a fair Happy execution
with exactly `{x,y}` live, an honest `{x,y}`-only `AfterProposal` slow delivery
at depth five, exactly one proposal world, no fast delivery, and actual realized
maximum row-change depth one for `c`. Thus this repaired example has the
required changing-row environment without a completion premise left unproved.

On the same seven learners, `FrozenRecovery.Concrete.Crossed.fastProtocol` has
checked correctness and hiding completion.
`Concrete.Crossed.exact_one_change` in `FrozenRecoveryCrossed.lean` gives depth
four for every value, with actual realized central row-change depth exactly one
and the original all-sequential-participant echo condition false at every
possible observer. The recovery protocol has no static voting order. The
extra sentinel learners are an explicit change of topology; the result is not
presented as a protocol on the original five-learner `T_X`.

#### Direct echo certificates alone are insufficient

Keeping the original voting obligations and adding early delivery from direct
rank-zero votes is not enough. A fixed ten-event regression refutes that
change. A `cc1` echo quorum and direct vote quorum for `v` can be
completed by a hidden signer. The live central quorum has split echoes and sees
neither the full source certificate nor a rank-one vote. Its old rank-one-only
transfer obligation does not propagate the early decision. Cascade fails even
with no exposed quorum participant. The identical trace is permitted and has
no such violation when the early delivery permission is disabled.

`tools/fuse_check/test_gen.py` checks both the failure and that control. Its
`--direct-fast` option makes the changed rule explicit. Frozen-row recovery
therefore changes both recovery and transfer obligations; its termination proof
does not infer liveness from certificate safety alone.

### 13.4 Combining the fuse and three-acceptor arguments

A topology with both fuses and a two-out-of-three core does not make the two
costs add up to `B + 4` by these arguments. Four designs fail for the same
reason.

The two arguments treat a participant shared between two quorums in opposite
ways. The three-acceptor argument *drops* the shared acceptor's events from one
side, which is possible only for events the re-delivering quorum has not seen.
After a second round every quorum member has seen every other member's
first-round event, so nothing can be dropped. The fuse argument *exposes* the
shared participant instead, and pays one row change per round for it.

The four designs, checked by hand argument:

*Fuses plus an anchor.* Add a participant `z` to `Q`, and give `L` a second,
small quorum `{z, c}`. `⋈seq` then forces `z` to stay sequential. The staged
argument can start from a delivery through the small quorum instead of from a
lone proposal, and it does reach `D + 3`, but only if in that delivery the hub
acted without having heard from `z`. For protocols that use the same number of
rounds on every quorum this excludes only one-round protocols, which Section
10.1 already does.

*Two large quorums for `L`.* If both deliveries are backed by quorums that
contain the fuses, every fuse acts in both cones and merging them exposes all
of them.

*A chain of quorums* `{q₁, q₂}, {q₂, q₃}, …`. The idea was that a re-delivery
moving along the chain would see less at each step. No argument came out of
it.

*Paired fuses.* Replace each fuse by a pair and disconnect `Lᵢ` only when both
are exposed, so that exposing one of a pair costs no row change. In a run where
everyone sees the whole previous round the two members of a pair are
interchangeable, and nothing is gained.

In each case `⋈seq` forces the two quorums involved to share a participant that
stays sequential, and after two rounds that participant's events carry the
whole previous round with them.

On the fuse topology by itself the extra assumption gives nothing: a blind
re-delivery there saves one level of depth and uses up one fuse.

### 13.5 Why the two lower-bound techniques stop at `B + 3`

This hand argument explains why neither lower-bound technique can exceed
`B + 3` when rows change; frozen-row recovery (Section 10.4) shows the bound
is attained. In the fuse argument the given delivery `d`, with `R` rounds through a quorum `Q`, is
kept, and a different value is delivered for a learner still correlated with
`L`. That learner's quorum meets `Q` in a sequential participant that completed
all `R` rounds before switching; it switched because of an earlier delivery of
the other value, whose quorum meets `Q` in a participant that had completed at
most `R − 1` rounds and is exposed when the rest of its events are added; and so
on down to a delivery made with nothing of `d`'s cone present, which is where
Happy Termination, needing a unique proposal, can start the chain. That is one
exposure per round: `R ≤ MaxDepth(L)` rounds are refuted, `MaxDepth(L) + 1` are
not. In the three-acceptor argument two good-case deliveries are used. Their
quorums share a sequential participant that acts in both cones, so one cone's
events of that participant have to be forgotten, which requires the members
that are kept not to have heard from it. That holds for one-round cones only.
With `MaxDepth(L) ≥ 1` every good-case cone has at least two rounds, so the
second argument has nothing to add to the first.

Two further topologies do not exclude the faster protocol (hand arguments).

*More fuses than the budget.* Own-vote recovery needs exactly `B + 1` fuses.
With `B + 2` fuses the staged argument can be changed: run stages `1, …, B + 1`,
add the whole cone, complete with a fresh fuse and the hub live while hiding the
top round of the other fuses and the delivery, and then discard what was hidden.
The fuse of the last stage is then sequential again, and Agreement fails for a
cone of `B + 1` rounds, which would give `B + 4`. But the execution that is
completed contains `B + 1` exposed fuses, one of them hidden, and its completion
has `B + 1` row changes along a chain. A protocol whose environment is "at most
`B` row changes" owes nothing there, and cannot have hiding completion at that
execution. A protocol that does have it has an environment that admits `B + 1`
row changes, and for such a protocol `B + 4` is the fuse bound `(B + 1) + 3`.

*Side learners with several quorums.* The faster protocol works on fuse
topologies because the hub is in every side quorum. Replacing the hub by a
two-out-of-three core, or giving side learners two quorums, does not help the
adversary. To block a live quorum it needs a decision-rank vote for another
value that the quorum cannot dismiss, in a run indistinguishable from one in
which that vote belongs to a real delivery. Two certificates that are complete
up to the top round, for learners that are still correlated at the end, share a
sequential participant that has acted for both values below the top round, so
that participant is exposed and the learners are not correlated. With two or
more rounds every member of a quorum has heard every other, and only the top
round can be hidden.

The first condition cannot be dropped. On the threshold clock of Section 11.2
with threshold `N > B + 4`, the ordinary run delivers at depth `B + 4`, which
`HidingClockExclusion.Finite.delivery_depth` forbids in any protocol with hiding
completion; `Local.Hiding.Clock.not_hidingCompletion` draws the conclusion. There
the environment rules themselves can be made to fail after a delivery below the
threshold, whatever the protocol does.

### 13.6 The published round bounds

Two published round bounds are sometimes cited for this problem. Neither applies:

| Primary source | Relevant result and limitation here |
|---|---|
| Abraham, Nayak, Ren, Xiang, [*Good-case Latency of Byzantine Broadcast: A Complete Categorization*](https://arxiv.org/pdf/2102.07240), Definitions 1 and 3, Section 3 | Authenticated asynchronous reliable broadcast has a two-round good-case construction. Its termination premise is a commit by an honest party, and the proof uses that party's forwarding of a certificate. Here Cascade is triggered by a delivery by any participant, including a silent one. Its good-case metric also ranges over all honest parties and adversarial schedules, rather than the depth of one particular delivery cone. |
| Abraham, Ren, Xiang, [*Good-Case and Bad-Case Latency of Unauthenticated Byzantine Broadcast*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol217-opodis2021/LIPIcs.OPODIS.2021.5/LIPIcs.OPODIS.2021.5.pdf), Definitions 3–4 and Theorems 9–10 | The two-versus-three-round threshold at `n = 4f` concerns unauthenticated, homogeneous threshold systems with its own fault and timing assumptions. Its relay termination premise is likewise an honest commit. The result is not a lower bound for this signed full-information, heterogeneous model. |

Therefore neither cited round theorem proves the proposed stronger bound here.
The differences are in the quantified fault behavior, the dissemination
assumption, the event that triggers termination, and the latency measure; a
translation would have to preserve all four. The zero-budget asymmetric
counterexample already shows why a theorem about all values and all honest
parties cannot be applied to rule out one favored shallow delivery.

## 14. Working in the repository

The project is plain Lean 4 without external dependencies or Mathlib; the
toolchain is pinned in `lean-toolchain`. From the repository root, run:

```sh
lake build
lake exe axiom-audit
```

`lake build` checks every proof, protocol record, completion and correctness
theorem, and exact witness. `lake exe axiom-audit` checks that every
declaration in the library depends only on `propext`, `Classical.choice` and
`Quot.sound`, so it fails on any `sorry` or custom axiom. The finite
certificates of Sections 5.6, 10.2 and 13 are checked separately:

```sh
python3 scripts/check-hub-follows.py --fixture audits/hub_follows/counterexample.json
python3 scripts/check-preferred-fast0.py --fixture audits/preferred_fast0/counterexample.json
python3 scripts/check-preferred-fast0.py --fixture audits/preferred_fast0/quorum-counterexample.json
python3 scripts/check-own-compatible.py --fixture audits/own_compatible/recovery.json
python3 audits/crossed_fuses/check.py
python3 audits/crossed_fuses/expand.py
python3 tools/fuse_check/test_gen.py
```

These commands check fixed, complete certificates and regression cases; they
do not run random search. Only `tools/fuse_check/test_gen.py` needs the
optional `python-sat` package. [`verification.md`](verification.md) maps
every claim to its Lean declaration and lists the remaining example scripts.

Because there is no Mathlib, some familiar things are missing. There is no
`by_contra`, `push_neg`, `split_ifs` or `linarith`; use
`Classical.byContradiction`, `by_cases` and `omega`. `Set α` is the
repository's own `α → Prop` (`Core/Set.lean`).

Other documents: `README.md` gives an overview of the whole repository;
`PAPER_MAPPING.md` relates Lean names to the paper; `docs/hbb4c.tex`,
`docs/hbb4-stable.tex` and `docs/hbb4-local.tex` present `ThyHBB4C`, the
repaired theory and HBB4CLocal in the paper's style.
`LowerBound/FuseLowerBound/Theorem.lean` has a module comment on the form of the statements.

### 14.1 Names for the same thing

| This document | Lean | Paper |
|---|---|---|
| Happy Termination | `livenessOne`, `Protocol.LivenessOne` | `\LivenessOne` |
| Cascade Termination | `livenessTwo…`, `Protocol.LivenessTwo` | `\LivenessTwo` |
| `l ⋈ l'` | `σ.correlation l l'`, `Correlated M sym w l l'` | `\mnta` |
| `⋈seq` | `correlationSeq`, `EnvOK` | `\mnta\tf{seq}` |
| budget `B(l)` | `σ.depthBound l` | `\Budget(l)` in `hbb4c.tex` |
| row changes along a chain | `maxDepth`, `DepthChain` | `\MaxDepth` in `hbb4c.tex` |
| depth of an event | `worldDepth` | (not in the paper) |
| `u ≪ w` | `u ≪ w` (`World.accessible`) | `\accessible` |
| end of time, final world | `M.history.val`, `finalWorld M p` | end of time |
| learner, quorum system | `M.learner l : Semifilter P` | learner, semifilter |
| the fuse topology | `Params`, `Params.T`, `Params.κ`, `Params.Q` | (not in the paper) |

### 14.2 Where things are

| File | Contents |
|---|---|
| `Core/Prehistory.lean`, `Core/History.lean`, `Core/Model.lean` | Prehistories, histories, sequentiality, models |
| `Logic/Syntax.lean`, `Logic/Semantics.lean` | Formulas and satisfaction |
| `Examples/ThyLive.lean` | The theory of liveness |
| `Examples/ThyHBB4C/Axioms.lean` | HBB4 with a budget: the three groups of rules |
| `Examples/ThyHBB4C/VM.lean`, `Liveness.lean`, `LivenessTwo.lean`, `Safety.lean` | Its correctness theorems |
| `Examples/ThyHBB4/` | The specification variant |
| `Examples/ThyAgreement/`, `LowerBoundAgreement/` | Section 8: the correctness properties as axioms; the bound fails |
| `LowerBound/FuseLowerBound/Basic.lean` | Depth, `Q`-only deliveries, cones, the environment assumptions, `InjUpTo` |
| `LowerBound/FuseLowerBound/Depth.lean` | Depth of HBB4 events; `delivery_depth_of_usesOnly` |
| `LowerBound/FuseLowerBound/Witness.lean`, `LowerBound/FuseLowerBound/HBB4.lean` | The witness topology and model; `hbb4_depth_lower_bound` |
| `LowerBound/FuseLowerBound/Statement.lean` | The notion of protocol and of correctness |
| `LowerBound/FuseLowerBound/Topology.lean` | The fuse topology and its properties |
| `LowerBound/FuseLowerBound/Histories.lean` | Building histories: unions, cones, restrictions |
| `LowerBound/FuseLowerBound/Schedule.lean` | The stage schedule and the depth lemmas |
| `LowerBound/FuseLowerBound/Proof.lean` | The staged construction |
| `LowerBound/FuseLowerBound/Theorem.lean` | `fuse_depth_lower_bound`, `fuse_depth_lower_bound_proposal`, and their existential forms `depth_lower_bound`, `depth_lower_bound_proposal` |
| `LowerBound/FuseLowerBound/Vacuity.lean` | With infinitely many distinct learners no correct protocol exists; imported and audited |
| `LowerBound/HBB4Analysis/HBB4Protocol.lean` | Original conditional protocol instance; its completion premise is separately refuted |
| `LowerBound/FuseLowerBound/OneRound.lean` | Section 12.1: the extra closure property and the three-acceptor result |
| `LowerBound/HBB4Analysis/BudgetDepth.lean` | Budgeted depth bounds, exact finite `B + 4` witness, singleton impossibility |
| `LowerBound/HBB4Analysis/CompletionAnalysis.lean` | Ten-world finite counterexample to original completion |
| `LowerBound/FiniteHistories/ObservationClosure.lean` | Two null layers establish the exact restricted Knowledge schemes |
| `LowerBound/FiniteHistories/FiniteSaturation.lean` | Finite enabled-action saturation without monotone enabledness |
| `LowerBound/HBB4Analysis/StableFairness.lean` | Separate final-guard fairness theory and correctness |
| `LowerBound/HBB4Analysis/StableCompletion.lean`, `StableSaturation.lean` | Finite extension construction, completion, unconditional correct protocol |
| `LowerBound/HBB4Analysis/StableWitness.lean` | Fair exact `B + 4` witness with exactly `Q` live |
| `LowerBound/EarlyDelivery/EarlyLiveness.lean`, `EarlyDeliveryProtocol.lean` | Exact abstract fuse depth `B + 3`, full-observation completion, failure of hiding completion |
| `LowerBound/HBB4Analysis/CertificateSafety.lean` | Conflicting rank-`r` certificates force `r+2` row changes; backward-only safety wrapper |
| `LowerBound/HBB4Analysis/OwnCompatibility.lean` | Row exhaustion and exact terminal-local voting permission |
| `LowerBound/Recovery/FrozenRecovery.lean`, `FrozenRecoveryProtocol.lean`, `FrozenRecoverySafety.lean`, `FrozenRecoveryLiveness.lean` | General frozen-row recovery protocol, concrete agreement, both liveness properties |
| `LowerBound/Recovery/FrozenRecoveryCompletion.lean`, `FrozenRecoveryEnvironment.lean`, `FrozenRecoveryWitness.lean`, `FrozenRecoveryCrossed.lean` | Ordinary and hiding completion, transfer from exposure-based old stability, exact good-case witnesses and the depth-four witness with an actual row change |
| `LowerBound/Recovery/FrozenRecoveryTags.lean`, `FrozenRecoveryActions.lean` | Finite encoding of class tags and complete action enumeration |
| `LowerBound/Recovery/FrozenRecoveryOptimality.lean` | One fixed correct protocol before all good-case choices, exact environment equality, original communication and the paired crossed-fuse depth gap |
| `LowerBound/HBB4Analysis/CrossedFuseHiding.lean`, `CrossedFuseStable.lean` | Original crossed-fuse hiding obstruction; stable seven-learner repair and exact HBB4CLocal witness |
| `LowerBound/HBB4Analysis/OrderedCertificateDepth.lean` | Causal depth added by a same-rank voting predecessor, using only normal prerequisites |
| `LowerBound/Clocks/LocalMatchingClock.lean`, `MatchingClockStability.lean` | Checked local protocol, matching lower bound, generic stability and null invariance of the delivery-sensitive clock |
| `LowerBound/Recovery/HeterogeneousPooledRecovery.lean`, `HeterogeneousPooledCompletion.lean`, `HeterogeneousPooledWitness.lean` | Combined arbitrary-value, finite-learner, variable-budget protocol, hiding completion and exact witnesses |
| `LowerBound/Recovery/HeterogeneousPooledFast.lean`, `HeterogeneousPooledFastContracts.lean`, `HeterogeneousPooledAllLive.lean` | Original fast-path contracts and genuine fast-delivery executions in the combined construction |
| `LowerBound/Recovery/HeterogeneousPooledExample.lean` | One non-exposure, natural-valued, mixed-budget example of the full theorem |
| `LowerBound/Recovery/UniversalRecovery.lean` | Whole original-domain family with an explicit conditional improvement and original-protocol fallback |
| `LowerBound/TopologyOptimum/TopologyDepthSynthesis.lean`, `TopologyDepthZero.lean` | Exact finite-history criterion, attained per-instance minimum, and zero-budget classification |
| `LowerBound/TopologyOptimum/TopologyDepth.lean`, `ZeroBudgetStar.lean`, `TopologyDepthSymmetry.lean`, `TopologyDepthExposure.lean` | Value-symmetric star, exact depths, exposure-based genuine-change separation and evaluated optimum two |
| `LowerBound/HBB4Analysis/B0Analysis.lean` | Vote and echo-certificate uniqueness at constant total correlation |
| `LowerBound/HBB4Analysis/ZeroBudgetBatch.lean` | Generic zero-budget row equality and certificate agreement across a prospective parallel batch |
| `LowerBound/FiniteHistories/GlobalCausalEnvironment.lean` | `EnvOK` for globally honest histories under globally causally monotone correlation |
| `LowerBound/Clocks/EnvironmentFilter.lean` | Arbitrary-depth exclusion under per-model coherence, and checked failure of global causal monotonicity |
| `LowerBound/Clocks/HidingClock.lean`, `HidingClockExclusion.lean` | Globally causal, coherent, depth-one correlation and the universal arbitrary-depth bound under hiding completion |
| `LowerBound/BallotRecovery/BallotRecovery.lean`, `BallotRecoveryModel.lean` | Section 15.7: the BR rules for budget one, Agreement, and the statement for a model |
| `LowerBound/BallotRecovery/BallotRecoveryLiveness.lean`, `BallotRecoveryCompletion.lean`, `BallotRecoveryWitness.lean` | Section 15.8: obligations at the last tuple, fairness, both liveness properties; fair completion with a hidden part; a history satisfying everything |
| `LowerBound/BallotRecovery/BallotRecoveryProtocol.lean`, `BallotRecoveryFuse.lean` | Section 15.9: the BR rules as a `Protocol`, correct, with hiding completion; on two fuses the lower bound applies and depth `4` is attained |
| `LowerBound/BallotRecovery/BallotRecoveryFree.lean`, `BallotRecoveryFreeLiveness.lean`, `BallotRecoveryFreeCompletion.lean`, `BallotRecoveryFreeWitness.lean`, `BallotRecoveryFreeProtocol.lean`, `BallotRecoveryFreeFuse.lean` | Section 15.10: the same for exposures that change no row, with two recovery rounds and death on a certificate |
| `LowerBound/BallotRecovery/BallotRecoveryRounds.lean`, `BallotRecoveryRoundsLiveness.lean`, `BallotRecoveryRoundsCompletion.lean`, `BallotRecoveryRoundsProtocol.lean`, `BallotRecoveryRoundsFuse.lean` | Section 15.12: the same for `B` row changes, with `B` direct and `B + 1` recovery rounds; depth `B + 3` attained on the fuse topology for every `B` |
| `LowerBound/BallotRecovery/BallotRecoveryQuorums.lean`, `BallotRecoveryQuorumsLiveness.lean`, `BallotRecoveryQuorumsCompletion.lean`, `BallotRecoveryQuorumsProtocol.lean`, `BallotRecoveryQuorumsThreshold.lean` | Section 15.13: several quorums per learner, one row change; the threshold topology `TH1` |
| `LowerBound/BallotRecovery/BallotRecoveryDepth.lean` | Section 15.14: the rank of Section 15.12 is not a parameter; the assumptions imply `DepthLE`; the depth of `TH1` is one |
| `audits/crossed_fuses/` | All-order static voting counterexamples, independent verification, explicit deliveries and restricted communication |
| `audits/own_compatible/`, `scripts/check-own-compatible.py` | Fixed 55-world recovery regression under exact local voting permission |
| `audits/hub_follows/`, `scripts/check-hub-follows.py` | Fixed 38-world counterexample and verifier |
| `audits/preferred_fast0/`, `scripts/check-preferred-fast0.py` | Fixed preferred-fast0 counterexamples and verifier |
| `tools/fuse_check/` | SAT bounded model checker for HBB4 variants on the fuse topology (needs `python-sat`); bounded execution evidence; driver completion is separately refuted in Lean |

The detailed notes are listed in Section 1 next to the results they prove.
Paths beginning `LowerBound/`, `Core/`, `Logic/`, or `Examples/` are relative to
`ModalDistribution/`; other paths are relative to the repository root.

## 15. The EA and BR rules: an earlier route to `B + 3`

This section was Sections 11.7 to 11.19 of the version of this document on the
`impossibility` branch, with the summary that stood at its head. It records work
done before, and independently of, the constructions of Section 10: an attempt
at a lower bound on the crossed-fuse topology `T_X` of Section 13.3, a fast path
with firm promises (the EA rules), and a ballot-style recovery (the BR rules)
with its Lean proofs. The Lean files are in `LowerBound/BallotRecovery/`. They
are built by `lake build` and covered by `lake exe axiom-audit` like the rest of
the library; the bounded checks use `tools/fuse_check/ea.py`, `br.py` and
`brk.py`.

Read it as a record. Where it says "open", "unknown" or "not in Lean", it
describes these rules when it was written, not the question as a whole:
Section 1 states what is now proved, and the protocols of Section 10 cover
topologies that the BR rules do not. That version put the question as two
outcomes, and the text below uses the names. *Outcome 1*: HBB4CLocal is
optimal, and a lower bound proves it. *Outcome 2*: a faster protocol with the
same guarantees and the same assumptions on the network exists.

Two things from that version's account of voting orders are used below and are
not in Section 13.3. `T_A` is the topology with learners `a = {f, pab, pac}`,
`b = {pab, pbc}`, `c = {pac, pbc}` and `cc = {f, pbc}`, where exposing `f`
removes `cc` from the common row. The *copied-vote problem* is how voting
orders fail on `T_X`: a rank-`0` vote for a learner that then leaves the row
(`cc2`, when `f2` is exposed) is copied by the transfer rule into learners that
stay in the row (`a1` and `c`) before anyone can know of the exposure, and goes
on blocking whoever holds a copy.

**Two ways on from the voting orders,** both followed up below.

*Towards outcome 1: a lower bound on `T_X`.* The executions the checker finds
use steps that only this family of rules allows (the copied votes just described), so
they are not an argument about every protocol. A proof would have to show that
any protocol which delivers at depth `4` in runs with one proposal can be driven
to a state in which a live quorum cannot tell which of two learners correlated
with it has delivered: a live quorum `Q_b`, learners `a` and `a'` correlated
with `b`, one live member of `Q_b` committed to each, and `Q_a ∩ Q_a'` outside
`Q_b`, so that the participant who decides between them is hidden. Section 15.2
looks for such a state and does not find one.

*Towards outcome 2: a fast path that needs no order.* Keep a slow path, and add
delivery at depth `4` only from votes that rest on an echo quorum of the same
learner, not on a copied vote. Two such certificates for learners correlated at
the end cannot carry different values, and live participants holding such votes
for different values together see the exposure that separates the two learners.
What remains is exactly the copied votes, which outlive the learner they
started in. Section 15.3 works this out as a concrete rule set and tests it.

### 15.1 Summary

*What the BR rules establish.*

| Setting | Best possible depth | HBB4CLocal | Status |
|---|---|---|---|
| One quorum per learner, one common row that changes at most `B ≥ 1` times, any number of exposures that change no row (the assumptions `BRK.EnvK`) | `B + 3` on the fuse topologies; not known to be forced elsewhere | `B + 4` | **A faster protocol for the whole class, kernel-checked.** The rules name no hub and no fuse: `B` direct rounds, `B + 1` recovery rounds. They are a `Protocol`, correct, with hiding completion (`BRK.brkProtocol_correctOn`, `brkProtocol_hidingCompletion`). On the fuse topology with `B + 1` fuses they deliver at depth `B + 3`, which no correct protocol beats (`BRK.Fuse.finite_optimal`). Section 15.12. One row change is the case `B = 1` (`BRF`, Section 15.10; `BRK.EnvK.of_envF`); the simpler BR rules do the same when at most one participant is ever exposed (`BR.EnvC`, Section 15.9) |
| Several quorums per learner, for learners that stay in the common row; a least quorum for a learner that can leave it; the common row changes at most once (the assumptions `BRM.EnvM`) | `4` on the threshold topology `TH1`; not known to be forced | `5` | **A faster protocol for the class, kernel-checked.** The same idea, with recovery votes that are in order for a quorum. A `Protocol`, correct, with hiding completion (`BRM.brmProtocol_correctOn`, `brmProtocol_hidingCompletion`). On `TH1` (a learner with any three of four acceptors, and a row change) the assumptions are exactly the standard ones and a delivery has depth `4` (`BRM.Threshold.summary`). Section 15.13 |

*How this line of work went* (Sections 13.3 and 15.2 to 15.4). Four things have been tried
since the question was put this way. The fourth is, at budget one, a
kernel-checked protocol (item 7).

1. *Generalising own-vote recovery by voting orders* (Section 13.3). Early
   delivery, the own-vote side condition, and a voting order inside each quorum
   in place of "the hub follows the fuse". It works, in bounded checks, on a
   topology that is not a fuse topology (`T_A`). It fails on another (`T_X`,
   "crossed fuses", five learners, six participants, one exposure): for every
   voting order the checker has an explicit execution that violates Liveness 2.
2. *A lower bound on `T_X`* (Section 15.2). Not obtained. The splice of
   `OneRound.lean` cannot be applied to two depth-`4` deliveries on `T_X` (hand
   argument): with two rounds, a live quorum that could confuse two fast
   deliveries sees the exposure that separates them.
3. *A fast path that needs no voting order, with firm promises* (Section 15.3,
   the EA rules). Safe and fast in the checker, but not live: a 25-event
   execution on `T_X` violates Liveness 2, by a race between two participants
   that commit to different values after the row has changed.
4. *The same fast path with a ballot-style recovery* (Section 15.4, the BR
   rules). Each participant has one current promise, and the causal order of its
   promises serves as the ballot. A decisive vote is tied to the promises it was
   cast on and dies when a member of its quorum promises again. A participant
   promises the one value that still has a decisive vote that is not dead.
   Nobody is told in what order to act. There are hand arguments for Agreement
   and for both liveness properties, for budget one with at most one exposed
   participant and one quorum per learner. The checker finds no violation on
   `T_X`, `T_A` or the two-fuse topology within its bounds (14, 18 and 19
   events), nor in any continuation up to 20 to 26 events of nine prefixes
   chosen to be dangerous, among them the race that defeats EA. In every fair
   run with one proposal the delivery has depth `4`.

5. *Two tests of whether that idea reaches further* (Section 15.5). Budget two
   on the three-fuse topology, where the kernel-checked bound is depth `5`: the
   rules as stated fail, as they must, and so does every variant with one direct
   round; with two direct rounds on the fast path (depth `5 = B + 3`) the checker
   finds no violation. And a participant that can be exposed without changing
   any row: the rules as stated fail; with two changes that leave the fast path
   at depth `4` the checker finds no violation. In both cases the failure and
   the repair have the same shape: a participant that has not yet been exposed
   says one thing in view and does another on a hidden branch, and a round in
   which every member's commitment enters the past of the votes that count
   makes that impossible without the branch showing.

6. *Learners with several quorums* (Section 15.6). The checker and the rules
   were extended to them, and two threshold systems were run: any three of four
   acceptors, one of which may be exposed, alone and together with a
   row-changing fuse. No violation, up to 27 events in the first and up to 15
   events, or 26 to 30 from prefixes, in the second, for the rules as stated and
   for the modified ones. With the fuse the fast path has depth `4` where
   HBB4CLocal needs `5`.

7. *Lean proofs for budget one* (Sections 15.7 to 15.9). The rules of BR for
   budget one, one quorum per learner, are stated in Lean on a history, and the
   following are **kernel-checked**: Agreement (`BR.agreement`); both liveness
   properties for histories that are fair and meet the obligations, the
   obligations being asked at a participant's last tuple (`BR.livenessOne`,
   `BR.livenessTwo`); the existence of such histories above every history that
   follows the rules, with a prescribed set of live participants and a
   prescribed visible part of the past (`BR.completion`); and, built on these,
   **a `Protocol` of the framework** (`BR.brProtocol`) that is correct and has
   hiding completion, for any quorums, common row and topology that meet the
   assumptions. On the fuse topology with two fuses its environment assumptions
   follow from the standard ones, so the lower bound applies to it, and it has a
   fair execution with a delivery of depth `4`: **the bound is attained**
   (`BR.Fuse.finite_optimal`). HBB4CLocal needs `5` there.

8. *Lean proofs for exposures that change no row* (Section 15.10). The modified
   rules that passed the second test of item 5 (two recovery rounds, and a
   direct vote that dies on a certificate) are in Lean, with **everything of
   item 7 kernel-checked for them**: Agreement, both liveness properties, fair
   completion with a hidden part, the `Protocol`, its correctness and hiding
   completion (`BRF.agreement`, `BRF.livenessOne`, `BRF.livenessTwo`,
   `BRF.completion`, `BRF.brfProtocol_correct`). The assumption "at most one
   participant is ever exposed" is gone. What remains of budget one is that the
   common row changes at most once: every view has the row of the end or the
   largest row. Any number of participants may be exposed without changing it,
   inside quorums or outside. The fast path is unchanged, and on two fuses the
   bound `4` is attained again, now with a participant outside the quorums that
   may equivocate (`BRF.Fuse.finite_optimal`).
   What is not in Lean: several quorums per learner, and more than one row
   change.

9. *Two row changes again* (Section 15.11). Budget two was run together with a
   free exposure, and the argument of item 8 was redone by hand for `B` row
   changes. It goes through with `B` direct rounds and `B + 1` recovery rounds,
   so with a fast path of depth `B + 3`; for `B = 1` these are the rules of
   item 8. The checker agrees as far as it reaches: on three fuses with a free
   participant, one direct round breaks at 16 events and two do not up to 17.
   It cannot tell how many recovery rounds are needed. None of this is
   kernel-checked.

10. *Lean proofs for `B` row changes* (Section 15.12). The argument of item 9
   is kernel-checked, and with it **everything of items 7 and 8 for every
   `B ≥ 1`**: Agreement, both liveness properties, fair completion with a
   hidden part, the `Protocol`, its correctness and hiding completion
   (`BRK.agreement`, `BRK.livenessOne`, `BRK.livenessTwo`, `BRK.completion`,
   `BRK.brkProtocol_correct`). On the fuse topology with `B + 1` fuses the
   environment assumptions follow from the standard ones, the lower bound
   applies, and a delivery of depth `B + 3` exists: **the bound is attained for
   every `B`** (`BRK.Fuse.finite_optimal`), by rules that name no hub and no
   fuse.
   What is not in Lean: several quorums per learner, and more than one common
   row.

11. *Several quorums per learner* (Section 15.13). For one row change the
   argument was redone by hand for learners with any number of quorums, checked
   again with the bounded checker, and then **kernel-checked**: Agreement, both
   liveness properties, fair completion, the `Protocol`, its correctness and
   hiding completion (`BRM.agreement`, `BRM.livenessTwo`, `BRM.completion`,
   `BRM.brmProtocol_correct`). The instance is the threshold topology `TH1`:
   the assumptions of the rules are exactly the standard ones there, and a fair
   execution delivers at depth `4` (`BRM.Threshold.summary`).
   **There is one restriction, and the checker shows it is needed**: a learner
   that can leave the common row must have a least quorum. On a topology where
   a learner with three of four acceptors leaves the row, the rules violate
   Cascade Termination within 14 events, and HBB4CLocal shows no violation up
   to 15. Outside the row a learner has no recovery path of its own; this is
   the first appearance of the problem of more than one row.
12. *The rank and `MaxDepth`* (Section 15.14). Kernel-checked. The rank of item
   10 is not a parameter: its conditions hold for some rank exactly when the
   common row changes at most `B` times along chains of views that expose no
   more than the history (`BRK.EnvK.steps_bound`, `BRK.EnvK.of_steps`). The
   assumptions of the rules imply the depth assumption of HBB4 with budget `B`
   (`BRK.depthLE_of_envK`, `BRM.depthLE_of_envM`). The converse does not hold
   execution by execution: the rules bound the changes along all such views,
   HBB4 along those that occur. On `TH1` the depth of the framework is exactly
   one (`BRM.Threshold.depthLE_one`, `not_depthLE_zero`).

Apart from items 7, 8, 10, 11 and 12 none of this is kernel-checked, and the tests are bounded
checks on small topologies with hand analysis behind them, not proofs. The
reading they support: outcome 2, with optimal depth `B + 3` whenever rows can change, where
`B` counts row changes only, reached by a fast path of `B` direct rounds after
the echo and a ballot-style recovery. Item 10 proves that reading for every
`B ≥ 1` with one quorum per learner and one common row, and item 11 for
`B = 1` with several quorums for the learners that stay. What these rules do not cover:

* a learner with several quorums that leaves the row, and with it correlation
  relations with more than one common row. Here the rules as they stand fail
  (item 11), so this is a question about the protocol, not only about proofs;
* several quorums together with more than one row change (the two
  developments, items 10 and 11, are separate);
* environments in which the row changes more often along views that do not
  occur than along those that do (item 12);
* a lower bound off the fuse family (on `T_X` and on `TH1` depth `4` is attained
  but not known to be forced);
* whether `B + 1` recovery rounds are needed, which does not affect the latency.

### 15.2 A lower bound on `T_X`: the attempt

*Status: no lower bound was obtained. Everything here is hand analysis.*

**The tool.** The only technique in this development for a bound that does not
come from an exposure is the splice of `OneRound.lean` (Section 12.1): put the
cone of a delivery of `v₀` together with part of the cone of a delivery of
`v₁`; complete with a chosen live set while hiding the rest (hiding
completion); Liveness 2 makes the live participants deliver `v₀` without having
seen the hidden events; forget the hidden events, which local closure allows
because no remaining tuple has them in its past; add the rest of the second
cone. If both learners are still correlated, Agreement fails. On three
acceptors this works against one-round deliveries because the acknowledgement of
the deciding acceptor can be hidden and then replaced.

**Why it cannot be applied to two depth-`4` deliveries on `T_X`.** Take the
natural depth-`4` cone for `(l, u)`: every member of `Q_l` acknowledges `u`
having seen only the proposal, every member then acts having seen all those
acknowledgements, and the delivery sees those actions.

1. A participant that is never exposed acknowledges once. So cones for
   different values at learners `a` and `a'` need every member of `Q_a ∩ Q_a'`
   exposed. On `T_X` that leaves `{a, a'} = {a1, cc1}` or `{a2, cc2}`, the fuse
   as the common member, and one of the two learners leaves the row.
2. The second-round tuple of a member of `Q_a` has the fuse's acknowledgement
   of `u` in its past, and likewise for `a'` and `u'`. A live quorum that
   contains a second-round voter of each cone therefore sees the exposure. So a
   live quorum is never unable to tell which of two fast deliveries happened:
   only one of them is in its row.
3. The splice would add, at the end, the second-round tuple of the live
   participant common to the second cone and the live quorum. That tuple is not
   comparable with the tuples the participant produced in the completion, so
   the participant would be exposed; where the environment of `T_X` allows that
   at all, it removes one of the two learners from the row.

Point 2 does not depend on `T_X`: two echo quorums for different values, for
learners correlated in a view that contains both, cannot exist.

**What is left, and what was tried.** A proof would have to use deliveries that
are not depth-`4` cones: those that Liveness 2 forces on the slow path in other
worlds. For example, with `f2` showing only `v`: `cc2` delivers `v` fast and
hidden, `a1 = {f1, x, t}` is live with `t` having acknowledged `w`, and
Liveness 2 forces `f1`, `x`, `t` to deliver `(a1, v)` among themselves. Forget
the hidden part. One would now like to add a fast delivery of `(a2, w)`, which
needs `t`'s second-round tuple for `a2`. That tuple can only come before `t`'s
part in the forced delivery, and then the live quorum of the forcing world saw
`f2`'s other acknowledgement, and nothing was forced. The other chains tried
end the same way.

The general obstacle: a protocol can make its decisive steps exclusive (no
participant takes decisive steps for two values for learners correlated in its
view). Agreement is then immune to splicing, and the adversary can only attack
Liveness 2, for which it needs a live quorum that must deliver and cannot know
what. In every case examined, the quorum's joint view does determine the value:
if a value was really delivered, the member the quorum shares with that learner
holds a decisive vote for it, and for each rival vote that was never completed
the evidence that it never will be (a member of its learner that has promised
the other value) is in the past of one of the two votes.

**Reading.** This is evidence against a lower bound on `T_X`, not a proof that
there is none. What Section 13.3 found is a limit of voting orders. What
Section 15.3 finds is that the remaining difficulty is not an ambiguity in what
a live quorum can eventually know, but the timing of its commitments.

### 15.3 A fast path that needs no voting order: the EA rules

*Status: a candidate that is safe and fast in the checker and not live. Checker
results are from `tools/fuse_check/ea.py`; the 25-event execution is checked by
`ea_exec.py`. Budget one, two values. Nothing here is kernel-checked.*

**The rules** ("echo-anchored"). Votes for a learner `l` are cast by members of
`Q_l` only.

* `D(l, x)`, direct: the voter sees an echo quorum of `l` for `x`.
* `S(l, x)`, a promise: the voter sees a decisive vote (`D` or `T`) for `x` for
  a learner correlated with `l`, cast by a participant that is not exposed in
  its view, and not void.
* `T(l, x)`, decisive: the voter sees current promises or direct votes for
  `(l, x)` from all of `Q_l`.
* `l` delivers `x` from a quorum of `D(l, x)` (depth `4`), or from a quorum of
  `T(l, x)` cast in the same epoch.

A view is in *epoch 1* when it shows an exposure. A promise cast in epoch 0 is
void in epoch 1, and so is a `T` vote cast in epoch 0 once some other member of
its learner has acted in epoch 1 without having cast it. A `T` vote cast in
epoch 1 is void once another member of its learner has promised the other value
in epoch 1. In epoch 1 a participant promises for `l` only after every other
member of `Q_l` has acted in epoch 1, so that it sees what they did before, and
nobody promises or casts `T` for a learner whose quorum contains the exposed
participant. The side conditions: `D(l, x)`
needs no own vote of any kind for the other value in the row of `l`; `S` and
`T` need no own decisive vote for the other value that is not void, and no own
promise for it that is not void. A `D` vote for `(l', x')` is void, in epoch 1,
once another member of `l'` has any vote for `x` in the row of `l'`: that member
can never cast `D(l', x')`. The header of `ea.py` has the exact statement.

A simpler repair was considered first and rejected by hand: keep HBB4-style
ranks with outranking, and let a participant disregard a copied rank-`0` vote
once its source has left the row. With one exposure that admits a fast delivery
of one value and a slow delivery of the other, because a vote of the top rank
built on copies that have since been disregarded still outranks. In EA nothing
outranks: a decisive vote yields only to evidence that its learner cannot
deliver.

**Why Agreement and the depth are not the issue.** In a run with one proposal
every live quorum casts `D` votes, so the delivery has depth `4`. Agreement
rests on exclusivity alone: learners correlated at the end share a participant
that is not exposed, and it does not hold decisive votes for both values unless
one is void, and a vote is void only on evidence that its learner cannot
deliver. The checker agrees:

| Check | `T_X` | `T_A` | two fuses |
|---|---|---|---|
| Agreement | none up to 17 events | none up to 20 | (in the full check) |
| Liveness 1 | none up to 16 | none up to 20 | (in the full check) |
| every run with one proposal delivers from `D` votes | none up to 13 | none up to 13 | none up to 13 |
| all three guarantees | none up to 15 | none up to 23 | none up to 18 |

"None up to `N`" means no violating execution with at most `N` events. The
search on `T_X` does not finish for 16 events within ten minutes.

**What each rule is for.** Without the voiding rules, `T_X` has a Liveness 2
violation with at most 16 events (the copied-vote problem of Section 13.3).
Without the rule that a promise in epoch 1 waits for the other members, `T_A`
has one with at most 17. With `T` votes of different epochs allowed to add up,
or with promises allowed for a learner whose quorum contains the exposed
participant, `T_A` has one with at most 19 (`--opts novoidS,novoidD,novoidT`,
`nowait`, `mixT`, `deadok`).

**The failure.** `ea_exec.py race` checks this execution on `T_X`: it satisfies
every rule, it is fair with `x` and `y` live, it is within the environment, and
it violates Liveness 2.

1. `f2` echoes `v` towards `x` and `s`, and `w` towards `y` and `t`.
2. `x` casts `D(cc2, v)`. `f1`, `x` and `t` promise `v` for `a1`, and `x` casts
   `T(a1, v)`. Nobody else does: `x` holds a *lone* decisive vote for `v`.
3. `y` casts `D(a2, w)`. This vote is lone too, and it can never be completed,
   because `t` has promised `v`. `y` cannot see that.
4. The row changes: `cc2` leaves. `y`, `f1` and `s` see `y`'s vote for `w`, and
   nothing against it. They promise `w` for `cc1`, vote, and deliver `w`.
5. Meanwhile `x` sees its own lone vote for `v`, and nothing against it, since
   `f1` has not yet been heard from in epoch 1. It promises `v` for `c`.
6. `c = {x, y}` must now deliver `w`, and `x` has promised `v`.

Each of `x` and `y` acted correctly on what it saw: had `f1` and `t` completed
`x`'s vote, `c` would have had to deliver `v`; had `t` and `f2` completed `y`'s,
`cc1` would have had to deliver `w`. Together they see that neither happened and
that `w` is now delivered. The damage is `x`'s promise, made alone and too
early.

**What the failure says.** It is not the ambiguity that defeats one-round
protocols. Once `x` and `y` have told each other everything, the value is
determined. The problem is that a participant has to commit before it knows
that it has heard everything, and that it belongs to two learners which may
settle in different orders. The obvious repair is to make promises revocable and
only `T` votes firm. Then a `T` vote can be left stranded when a member of its
learner moves on, and needs evidence to be withdrawn; that evidence is a later
promise of that member, which is permanent only if promises are ordered (a
counter that increases with each change, as ballots do). Whether such a recovery
path terminates whenever Liveness 2 requires a delivery, and how it extends to
`B ≥ 2`, where the kernel-checked bound on fuse topologies says the fast path
must have `B + 1` rounds, was open when this was written. Section 15.4 does it
for budget one. The bounded checker is of limited use for it: the race above
needs 25 events and the search on `T_X` reaches 15.

### 15.4 Ballot-style recovery: the BR rules

*Status: a candidate for a protocol at depth `4` with budget one that uses no
topology-specific ingredient. Hand arguments for the three guarantees, bounded
checks in `tools/fuse_check/br.py`. Agreement has since been proved in Lean
(Section 15.7); the liveness arguments have not. Fair completion and hiding
completion have not been examined beyond a sketch.*

**Assumptions.** (A1) At most one participant is ever exposed. (A2) Every
learner has one minimal quorum. (A3) The learners of the common row meet
pairwise, and two learners correlated at the end share a participant that is not
exposed. (A4) A learner outside the common row is correlated with itself only.
`T_X`, `T_A` and the two-fuse topology satisfy them.

**The rules.** Echo is as in HBB4. Beyond it a participant `p` has three kinds
of event.

* `D(l, x)`, a direct vote, for `p ∈ Q_l`: `p` sees an echo quorum of `l` for
  `x`, and has never promised another value.
* `R(x)`, a promise. A participant has one *current* promise, its latest. It
  stands for every learner of `p` in the common row. The causal order of `p`'s
  promises is the ballot: no numbers are needed, because every event carries its
  past.
* `T(l, x)`, a decisive vote, for `p ∈ Q_l` and `l` in the common row: in `p`'s
  view no member of `Q_l` is exposed and each has current promise `x`. Those
  promises are the *basis* of the vote.

`l` delivers `x` from a quorum of `D(l, x)`, which has depth `4`, or from
`T(l, x)` votes of all of `Q_l` cast on the same basis.

In a view, a `D(l, x)` vote is *dead* when a member of `Q_l` that is not exposed
has promised another value: that member will never cast `D(l, x)`. A `T(l, x)`
vote is dead when a member of `Q_l` that is not exposed has a promise later than
the one in the basis: that basis can no longer be completed. A value is
*supported* in a view when some participant that is not exposed has a decisive
vote for it (`D` or `T`), for a learner in the common row, that is not dead.

`p` promises `x` when `x` is the only supported value in its view and its
current promise is not `x`. A live participant casts every `D`, `R` and `T` the
rules allow at its final view, and for `T` that means a vote on the promises
then current. That is all. (Two details of `br.py`: it counts a vote as dead
only in views that show an exposure, which by the first observation below
changes nothing, and `--opts evid0` drops it; and it does not oblige a `D` vote
for a learner whose quorum contains the exposed participant.)

**How it handles the race of Section 15.3.** `x`'s lone `T(a1, v)` rests on the
promises of `f1`, `x` and `t`. `y`'s lone `D(a2, w)` is dead in any view that
contains `t`'s promise of `v`, and `y`, `f1` and `s` do not have that view. They
see `w` supported and nothing else, so each promises `w`, and `cc1` delivers
`w`. `f1`'s new promise is later than the one in the basis of `x`'s vote, which
kills it. `x` has made no new commitment in the meantime: its promise of `v` is
the one it already had. When `x` sees `f1`'s promise, `v` has no support left
and `w` has `cc1`'s votes, so `x` promises `w`, and `c` delivers `w`.

**Two observations** (hand arguments, as is everything up to the table).

*(O1) A view with decisive votes for two values, for learners in the common
row, shows the exposure.* Every promise and every `T` vote for `x` has a
`D(d, x)` in its past, hence an echo quorum of some row learner `d` for `x`. Two
such learners meet (A3), and the common member has echoed both values.
Consequently, in a view that shows no exposure nothing is dead and nobody
changes a promise; and in a view that shows one, every other participant is
honest (A1), so evidence taken from a participant that is not exposed in the
view is reliable.

*(O2) At most one value is supported in a view.* Take alive votes for `x` at
`l₁` and for `y` at `l₂`, and the honest `k ∈ Q_{l₁} ∩ Q_{l₂}`. Two `T` votes:
both bases contain a promise of `k`, the two promises are ordered, and the later
one kills the earlier vote. A `D` and a `T`: the basis of the `T` contains a
promise of `k` for the other value, which kills the `D`. Two `D`s: `k` would
have echoed twice. So the promise rule never has to choose.

**Agreement.** Let `(a, u)` and `(b, u')` be delivered, `a` and `b` correlated
at the end, `u ≠ u'`, and `n` a member of both quorums that is not exposed. Two
`D` quorums are impossible: `n` echoed once. Otherwise one of `n`'s two parts
came first; call that delivery `(a, u)`. The other is then from `T` votes, since
`n` casts no `D` vote after promising another value. Call an honest member of
`Q_a` a *mover* if, after its part in the delivery of `(a, u)` (its `D(a, u)`,
or its promise in the basis), it promises a value other than `u`. `n` is a
mover: its `T(b, u')` is cast on a later promise of `u'`. A mover promises only
when `u` is not supported in its view. So at that moment either `a` has left the
row, or the mover's own decisive vote for `(a, u)` is dead. If `a` has left the
row then `b = a`, and `n` could not cast `T(a, u')` afterwards. If the vote is
dead, the evidence is a promise by another honest member of `Q_a` that lies in
the mover's past, and that member is a mover too: for a `D` quorum because the
promise is for another value, for a `T` quorum because all the votes have the
same basis, so a promise outside the past of one of them is later than the
basis, and the first such promise is for another value. Every mover thus has a
mover that moved causally before it, which is impossible. So nobody moves, and
no second value is delivered.

**Liveness 1.** With one proposal nobody promises another value, and a live
quorum casts its `D` votes: depth `4`.

**Liveness 2.** Let `(a, u)` be delivered, `b` correlated with `a` at the end,
`Q_b` live, `V` the final view its members share, and `m` the member of both
quorums that is not exposed, which is live. If `a = b` has left the row, all of
`Q_a` is live and its votes are in `V`. Otherwise:

1. `m`'s decisive vote for `(a, u)` is alive in `V`, by the argument for
   Agreement: no honest member of `Q_a` moves. So `u` is supported.
2. No other value `y` is supported. If `V` shows no exposure this is (O1).
   Otherwise take a decisive vote for `(l, y)`, `l` in the row, and the honest
   `k ∈ Q_l ∩ Q_a`. If `(a, u)` was delivered from `D` votes, `k` echoed `u`, so
   there is no echo quorum of `l` for `y`; and `k` never promised `y` (before
   `D(a, u)` that would have barred the vote, after it `k` would be a mover), so
   there is no `T(l, y)`. If it was delivered from `T` votes, `k`'s promise in that
   basis is in the past of `m`'s vote, hence in `V`; it kills every `D(l, y)`,
   and every `T(l, y)`, whose basis can only contain an earlier promise of `k`.
3. So every member of `Q_b` ends with current promise `u`, and
4. each casts `T(b, u)` on those final promises: the same basis.

**Termination** (sketch). Once the live participants share a view, those whose
promise differs from the one supported value change it, which kills nothing that
is alive and may create new votes for the same value. One more round and nothing
is owed.

**Checker results** (`br.py`, two values, at most one exposure, common final
view).

| Check | `T_X` | `T_A` | two fuses |
|---|---|---|---|
| all three guarantees, full search | none up to 14 events | none up to 18 | none up to 19 |
| Agreement alone | none up to 17 | none up to 21 | |
| every run with one proposal delivers from `D` votes | none up to 13 | none up to 13 | none up to 13 |

The full search does not reach the length of the interesting executions. So the
search was also started from nine prefixes written out by hand, with the
continuation, the live set and the violation left free:

| Prefix | Topology | Events fixed | No violation up to |
|---|---|---|---|
| `race`: the start of the execution that defeats EA | `T_X` | 14 | 26 |
| `split`: the same, and `y` promises `w` on its dead vote | `T_X` | 15 | 24 |
| `slowv`: `a1` delivered `v` on promises copied from `cc2`, before the exposure is seen | `T_X` | 16 | 26 |
| `fastw`: `a2` delivered `w` fast, `x`, `f1`, `s` have promised `v` | `T_X` | 16 | 26 |
| `fastv`: no exposure yet, `cc2` delivered `v` fast, three participants echoed `w` | `T_X` | 11 | 22 |
| `ta-lone`: a lone `T(b, v)` against a dead `D(a, w)` | `T_A` | 14 | 24 |
| `ta-slowv`: `b` delivered `v` on copied promises, then `D(a, w)` | `T_A` | 15 | 24 |
| `ta-fastw`: `a` delivered `w` fast, `pbc` has promised `v` | `T_A` | 12 | 22 |
| `f2-fastv`: `L2` delivered `v` fast, the other fuse voted for `w` | two fuses | 9 | 20 |

Each prefix is accepted by the rules and extends to a fair execution
(`--viol none`). The checker does find violations when a rule is removed: with
`T` votes that never die (`race`, 24 events), with `D` votes that never die
(`T_A`, 16 events), and with `D` allowed after a promise of another value (two
fuses, 13 events: Agreement fails).

**What is not established.**

* Of the arguments above only Agreement is a Lean theorem (Section 15.7). The
  liveness arguments are the proof plan for the rest.
* Fair completion and hiding completion for these rules. The rules refer to
  views only, which is what hiding completion needs, but this has not been
  worked through.
* Learners with several quorums (A2), and participants that can be exposed
  without changing any row, which (A1) excludes. With such participants a single
  member's promise is no longer reliable evidence.
* More than two values. The arguments do not use the number of values; the
  checker has two.
* Budgets above one. (O1) is what makes evidence reliable: one visible exposure
  means everybody else is honest. With a second exposure still to come that
  fails, and the fuse bound (`fuse_depth_lower_bound_proposal`) says a depth-`4`
  fast path cannot exist for `B ≥ 2`. The natural conjecture is a fast path of
  `B + 1` rounds, each resting on the learner's own certificate of the round
  before, with the same recovery. Not attempted.

**What it would mean.** For budget one, on topologies satisfying (A1) to (A4),
a protocol with the three guarantees would deliver at depth `4 = B + 3` in runs
with one proposal, where HBB4CLocal needs `5`. `T_X` would not be an adversarial
topology, and the voting orders of own-vote recovery would turn out to be a
convenience of the fuse topologies, not a necessity.

### 15.5 Two tests of the BR idea: budget two, and an exposure that changes no row

*Status: bounded checks with `tools/fuse_check/brk.py`, and hand analysis where
marked. Test 2, the exposure that changes no row, has since been proved in Lean
for one quorum per learner (Section 15.10). Test 1, budget two, is still a
bounded check only.*

Section 15.4 argues the BR rules under four assumptions. Two of them are the
ones most likely to hide a lower bound: budget one, and no participant that can
be exposed without changing a row. Each was tested on the smallest topology that
violates it.

**The generalised rules.** `brk.py` has three parameters beyond `br.py`.

* *Direct rounds on the fast path*, `kf`. `F₁(l, x)` needs an echo quorum of
  `l` for `x`. `Fᵢ(l, x)` needs `Fᵢ₋₁(l, x)` from all of `Q_l`. A quorum of
  `F_kf` delivers, at depth `kf + 3`. Only `F_kf` is decisive. With `kf = 1`
  this is the `D` vote of BR.
* *Rounds on the recovery path*, `ks`. `S₁(l, x)` needs current promise `x` from
  all of `Q_l`. `Sⱼ(l, x)` needs `Sⱼ₋₁(l, x)`, cast on the promises still
  current, from all of `Q_l`. `S_ks` votes of the quorum on the same promises
  deliver. Only `S_ks` is decisive. With `ks = 1` this is the `T` vote of BR.
* *When a decisive direct vote is dead.* `member`, the rule of BR: a member of
  the quorum that is not exposed has promised another value. `cert`: somebody
  not exposed has cast a recovery vote `Sⱼ` for another value, for a learner in
  the common row. Such a vote carries, in its past, a promise of the other value
  by every member of that learner's quorum, one of whom is an honest member of
  `Q_l`. One member's word is replaced by a certificate.

With `kf = ks = 1` and `member`, `brk.py` gives the same answers as `br.py` on
the runs compared.

**Test 1: budget two, three fuses.** Two fuses may be exposed. The kernel-checked
bound is depth `5` (`fuse_depth_lower_bound_proposal`), and own-vote recovery
attains it using "the hub follows the fuse".

| Rules | Result |
|---|---|
| BR as stated (`kf = 1`, `ks = 1`) | Liveness 2 violated, 14 events |
| one direct round, two recovery rounds | violated, at most 16 events |
| one direct round, `cert` | violated, at most 16 events |
| one direct round, two recovery rounds, `cert` | violated, at most 17 events |
| two direct rounds, one recovery round | none up to 17 events; Agreement alone, none up to 20 |
| two direct rounds, two recovery rounds | none up to 17 events (16 with `cert`) |
| two direct rounds: runs with one proposal deliver from `F₂` votes, depth `5` | none up to 14 events |
| two direct rounds, from four hand-written prefixes (`f3-fast`, `f3-lone`, `f3-slow1`, `f3-slow2`) | none up to 24 to 26 events |

So the checker reproduces the lower bound from the protocol's side: no variant
with a depth-`4` fast path survives. And the idea survives at the bound: two
direct rounds, depth `5 = B + 3`, no voting order.

How the rules as stated fail (the 14-event execution): `q1` echoes both values.
`q2` promises `w` in view of everybody, and on another branch casts its direct
vote for `(L, v)`. `L` is delivered `v` by `q1`, `q2` and `q3`. `q3` and the hub
are live. They see `q2`'s promise and not its vote, so `q3`'s vote for `(L, v)`
looks dead, nothing is supported, and `L3` never delivers `v`. With two direct
rounds, `q3`'s second-round vote has `q2`'s first-round vote in its past. `q2`'s
promise of `w` cannot have that vote in its past (the rules forbid a promise
there, because nothing supports `w` in such a view), so the two lie on different
branches, and anyone who sees `q3`'s vote and the promise sees `q2` exposed.

**Test 2: an exposure that changes no row.** `T_A` with one more participant
`g`, which may be exposed in addition to the fuse `f`. Exposing `g` changes no
row, because every pair of quorums that contains `g` has another common member:

```
TGA:  a = {f, pab, pac, g}   b = {pab, pbc}      c = {pac, pbc}      cc = {f, pbc}
TGB:  a = {f, pab, pac}      b = {pab, pbc, g}   c = {pac, pbc}      cc = {f, pbc}
TGC:  a = {f, pab, pac}      b = {pab, pbc, g}   c = {pac, pbc, g}   cc = {f, pbc}
TGD:  a = {f, pab, pac, g}   b = {pab, pbc, g}   c = {pac, pbc}      cc = {f, pbc}
```

| Rules | Result |
|---|---|
| BR as stated | Liveness 2 violated on `TGA` (15 events) and `TGD` (14 events): `g` promises one value in view and casts its direct vote for the other on a hidden branch |
| BR as stated | Liveness 2 violated on `TGB` by a 16-event execution written out by hand (`tgb-slow`): the same lie on the recovery path. The search itself finds nothing up to 15 events on `TGB` and 14 on `TGC` |
| `cert` alone | repairs the first failure (`tga-fast`: none up to 24 events), not the second (`tgb-slow` is still accepted) |
| two recovery rounds alone | repairs the second (`tgb-pre`: none up to 24), not the first (`tga-fast`: violated) |
| `cert` and two recovery rounds, **one direct round** | none: `TGA`, `TGB` up to 15 events, `TGC`, `TGD` up to 14; `tga-fast`, `tgb-pre` up to 24; Agreement alone up to 17; runs with one proposal deliver from direct votes, depth `4` |
| the same rules on the topologies of Section 15.4 | none: `T_X` up to 13, `T_A` and two fuses up to 16, the nine prefixes up to 20 to 26 |
| HBB4CLocal (`gen.py`) on `TGA`, `TGB` | none up to 14 events |

So with a free exposure the idea survives, modified, and the fast path stays at
depth `4`: the extra round is on the recovery path, which does not count towards
the latency. The same modified rules with one direct round still fail on three
fuses with budget two (table of Test 1), as the bound requires. An exposure that
changes a row costs a round on the fast path. One that does not, in these
checks, costs nothing there.

**The mechanism** (hand analysis). In every failure a participant that is not
yet exposed says one thing in view and does another on a hidden branch, and
somebody honest treats what it says as evidence. Two things stop that. A round
in which every member's commitment enters the past of the votes that count: a
later contradiction then has to lie on another branch, and whoever sees both
sees the exposure. And evidence that is a certificate, carrying the promises of
a whole quorum, of which one member is honest. On the fast path a row-changing
exposure defeats the certificate, because the learner the certificate speaks for
may be the one that leaves; a free exposure does not, because every learner that
stays keeps an honest member in common with every other. That is, from the
protocol's side, why the bound counts row changes.

**What these tests do not show.**

* The bounds are short and the topologies tiny. Each violation found is a real
  violation in the model. Each "none" is a bounded search plus a few prefixes.
* The classic free-exposure systems, thresholds such as `2f + 1` of `3f + 1`,
  need learners with several quorums. Section 15.6 adds them.
* Not run: budget two together with a free exposure; budgets above two; more
  than one free participant beyond a 13-event search that is too short to mean
  anything; how many recovery rounds are needed in general.
* The Agreement and Liveness arguments of Section 15.4 use "one visible exposure
  means everybody else is honest". For the generalised rules that has to be
  replaced by the mechanism above, and this has been done only as the informal
  analysis that predicted the failures and the repairs before the checker
  confirmed them.

**What they mean for the goal.** Both places where a `B + 4` lower bound could
most plausibly have been hiding gave way to the same idea, at depth `B + 3`. That
is evidence for outcome 2 and for a definite conjecture: for `B ≥ 1` the optimal
depth is `B + 3`, where `B` counts row changes only, attained by `B` direct
rounds after the echo and a ballot-style recovery, with no topology-specific
ingredient. It is still only evidence. The next step that would change its
status is a Lean proof for budget one.

### 15.6 Several quorums per learner: threshold systems

*Status: bounded checks with `brk.py`, extended to learners with several
quorums. Hand analysis where marked. Nothing is kernel-checked.*

**How the rules extend.** A learner now has a set of quorums. Nothing changes
on the fast path: `F₁(l, x)` needs an echo quorum, `Fᵢ` needs `Fᵢ₋₁` from a
quorum, and `F_kf` votes of any quorum deliver. A member may cast `F₁(l, x)`
on an echo quorum it does not belong to, as in Bracha's protocol. On the
recovery path a vote is cast *for a quorum*: `Sⱼ(l, x)` is in order for a quorum
`Q` containing the voter when every member of `Q` has current promise `x` and,
for `j > 1`, has cast `Sⱼ₋₁(l, x)` for `Q` on those promises. One event may
serve several quorums. A decisive vote is dead when no quorum it was cast for
can still complete: each has a member, not exposed, with a later promise. `l`
delivers `x` from `S_ks` votes of all of a quorum `Q`, each cast for `Q`, on the
same promises. For learners with one quorum this is the rule set of Section
15.5, and the extended checker gives the same answers on the eight runs
compared.

**The systems.** In a topology `3@c1,c2,c3,c4` stands for every three of the
four.

```
TH0:  M = any three of {c1, c2, c3, c4}
TH1:  M as above,   du = {z, c1, c2},   dy = {z, c3, c4}
```

In `TH0` any one acceptor may be exposed and no row ever changes, so
`MaxDepth = 0`: this is the classic system with `n = 3f + 1`, `f = 1`. In `TH1`
exposing `z` removes `dy`, so `MaxDepth = 1`, and once that has happened `c3` or
`c4` may be exposed as well without changing a row. The checker enforces the
order: `c3` and `c4` may be exposed only in a history that already shows `z`
exposed (`--after`), which is what the environment rule at every time requires.

**Results.**

| System | Rules | Result |
|---|---|---|
| `TH0` | BR as stated | none up to 27 events |
| `TH0` | modified (`cert`, two recovery rounds) | none up to 27 events; Agreement alone up to 26; from the prefix `th0-fast` up to 28; runs with one proposal deliver from direct votes, depth `4` |
| `TH0` | HBB4CLocal, budget `0` | none up to 15 events (depth `4` as well) |
| `TH1` | BR as stated | none up to 14 events; from three prefixes up to 26 to 28 |
| `TH1` | modified | none up to 15 events; Agreement alone up to 18; from three prefixes (`th1-anchors`, `th1-fastM`, `th1-slowM`) up to 28 to 30; runs with one proposal deliver at depth `4` |
| `TH1` | HBB4CLocal, budget `1` | none up to 13 events (depth `5`) |

A warning about the bounds. Under these rules a live participant goes on to
promise and to cast recovery votes whenever a value is supported, also after a
fast delivery. With quorums of three and two recovery rounds a fair run in which
anything is delivered needs about 18 to 22 events, so searches much shorter than
that say little; that is why the runs on `TH0` go to 27 and the runs on `TH1`
rely on prefixes. For each prefix a fair continuation with the exposures and a
delivery exists within the bound (`--viol none`), so those searches are not
empty.

**Reading.** On a threshold system with a row-changing fuse the idea gives depth
`4` where HBB4CLocal needs `5`, and on the plain threshold system it gives the
`4` that is known to be optimal there. Neither system separates the rules as
stated from the modified ones. The reason (hand analysis) is that the failure of
Section 15.5 needs a participant that lies without echoing twice, inside a
learner that stays and can be delivered on the fast path. A threshold learner
leaves no room for that. `z` can give `du` and `dy` echo quorums for different
values, but any echo quorum of `M` shares an acceptor with each of them, so `M`
gets an echo quorum of its own in that situation only if the free acceptor
echoes twice, and then everyone who sees both quorums sees it exposed. The
topologies that need the modified rules are those of Section 15.5, where a free
participant sits in a quorum that meets the departing learner in the fuse
alone.

**Not covered.** Thresholds that tolerate two or more free exposures (the
smallest has seven acceptors, beyond what the search reaches). Learners with
different thresholds over the same acceptors. A threshold system with budget
two. The hand arguments of Section 15.4 for several quorums: these are now done,
and kernel-checked, for one row change (Section 15.13).

### 15.7 Lean: Agreement for the BR rules with budget one

*Status: kernel-checked. `lake build` succeeds and the axiom audit
allows only `propext`, `Classical.choice` and `Quot.sound`. This section covers
Agreement; liveness and completion are in Section 15.8.*

**What is proved.**
[`BallotRecovery.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecovery.lean)
states the backward rules of Section 15.4 and proves:

> `BR.agreement`. Let a history satisfy `BR.Rules` and `BR.Env`. If two learners
> are equal, or both in the common row at the end, and each has a delivery
> certificate, the two certificates are for the same value.

`BR.agreement_events` is the same for delivery events.
[`BallotRecoveryModel.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryModel.lean)
restates it for a model in the shape of `Protocol.Agreement`
(`BR.agreement_model`): learners correlated at every final world do not both
have delivery events for different values.
[`BallotRecoveryWitness.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryWitness.lean)
gives a history that satisfies the rules and the assumptions and in which a
learner has a certificate of direct votes, a certificate of decisive votes, and
a delivery event (`BR.Witness.nonvacuous`), so the theorem is not about an empty
class. (The witness now has seven layers and also serves Section 15.8.)

**How the statement is set up.** Everything is said about a history, not about
formulas: a quorum `Q l` for each learner, a predicate `row V l` (the learner is
in the common row at the view `V`), and five event symbols. The definitions
follow Section 15.4 and `br.py`:

| Section 15.4 | Lean (`BR.`) |
|---|---|
| current promise | `Cur` |
| the view shows an exposure | `Shows` |
| a direct, a decisive vote is dead | `DeadD`, `DeadT` |
| supported | `AliveD`, `AliveT`, `Sup` |
| decisive votes of the quorum on one basis | `TData`, `TQuorum` |
| delivery certificate | `DQuorum`, `TQuorum`, `Delivered` |
| the rules for `D`, `R`, `T`, delivery, and one echo per participant | `Rules.direct?`, `promise?`, `decisive?`, `deliver?`, `echoNE` |
| (A1) at most one exposure; (A3) correlated learners share a participant that is never exposed; the row only shrinks | `Env.one`, `Env.meet`, `Env.rowAnti` |

(A2), one quorum per learner, is built in: the rules speak of `Q l`. (A4) is the
form of the hypothesis: "equal, or both in the common row". As in `br.py`, a
vote is dead only in a view that shows an exposure. `BallotRecoveryModel.lean`
derives `Env` from properties of a model (`ModelEnv`): `Q l` is a quorum of `l`,
correlation at the end is "equal or both in the row", and the framework's
`⋈seq` holds at the end.

**The proof** is the argument of Section 15.4. `MoverD` and `MoverT` say what a
mover is after a delivery from direct, respectively decisive, votes. `stepD` and
`stepT` show that a mover has a mover in its past: its own vote must be dead in
its view, and the evidence is a promise by another member, which is honest
because the view shows the one exposure. `no_moverD` and `no_moverT` follow by
induction on the height of the mover's past. `agreement` then takes the
participant common to the two quorums and shows that it would be a mover. The
case where the first learner has left the row is `row_of_corr`.

Liveness and completion are the subject of Section 15.8.

### 15.8 Lean: liveness and fair completion for the BR rules with budget one

*Status: kernel-checked. `lake build` succeeds and the axiom audit
allows only `propext`, `Classical.choice` and `Quot.sound`. The statements are
about histories, with the quorums `Q` and the common row `row` as parameters.
Section 15.9 packages them as a `Protocol`.*

The route is the one taken for `HBB4.Local`: obligations asked at a
participant's last tuple, liveness for a fairness notion strong enough for the
argument, and then completions that provide it.

**Obligations and fairness.**
[`BallotRecoveryLiveness.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryLiveness.lean)
defines, for a history, a set `Live` of participants and a set `Λ` of learners:

* `BR.Fair`: live participants are sequential; each has a last tuple; and the
  last tuple of a live participant has in its past every tuple of a live
  participant that carries an event. So a live participant ends with an
  observation, and what it sees then includes whatever the live participants
  did, each event with its own past. This is stronger than
  `Protocol.fair_observes`, which speaks of event types; the argument needs the
  promises of the others together with their pasts.
* `BR.Forward`: at its last tuple, about what it sees there, a live participant
  has echoed if a proposal is in view; has cast `D(l, x)` for `l ∈ Λ` if it is
  in the quorum, an echo quorum is in view and it has promised no other value;
  has as current promise the supported value, if there is exactly one; has cast
  `T(l, x)` for `l ∈ Λ`, with all promises of the quorum in view in the past of
  the vote, if `l` is in the common row and the whole quorum has current promise
  `x`; and has delivered for `l ∈ Λ` on a certificate.
* `BR.EnvL`, two more assumptions on the environment: learners in the common row
  of a view share a participant sequential in that view (the framework's `⋈seq`
  at every time), and the common row does not change while no exposure shows.

**Liveness.**

> `BR.livenessTwo`. Let a history satisfy `Rules`, `Env` and `EnvL`, be fair for
> `Live`, and meet the obligations for `Live` and `Λ`. If `a` has a delivery
> certificate for `u`, `b ∈ Λ` is equal to `a` or both are in the common row at
> the end, and the quorum of `b` is live, then every live participant has a
> delivery event for `(b, u)`.

> `BR.livenessOne`. Let a history satisfy `Rules` and `Env`, be fair and meet the
> obligations. Suppose every echo has its proposal in its past, every proposal
> is for `x`, and some tuple of a live participant has a proposal of `x` in its
> past. If `l ∈ Λ` and the quorum of `l` is live, every live participant has a
> delivery event for `(l, x)`.

The proof follows Section 15.4. `direct_of_sup`: behind every supported value
there is a direct vote, hence an echo quorum of a learner that was in the common
row. `sup_unique`: at most one value is supported in the view of a tuple; if the
view shows no exposure, two supported values give two echo quorums sharing a
participant that echoed once; if it shows one, everybody else is honest, and of
two votes that are not dead the promises of the common member kill one.
`sup_of_delivered`: a delivered value is supported in the last view of every
live participant, because nobody moved (`no_moverD`, `no_moverT` of Section
15.7). So every live participant comes to promise the delivered value, the
quorum casts decisive votes on those promises, and everybody delivers.

**Completion.**
[`BallotRecoveryCompletion.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryCompletion.lean):

> `BR.completion`. Let the six event symbols be distinct and let `H₀` satisfy
> `Rules` and `EnvC`. For every list `ps` of participants that are sequential in
> `H₀`, every list `ls` of learners, and every set `Vis` of tuples that is closed
> under "in the past of" and contains the tuples of `ps`, there is a history
> `H' ⊇ H₀` that satisfies `Rules` and `EnvC`, is fair for `ps`, and meets the
> obligations for `ps` and `ls`. The same participants are exposed in `H'` as in
> `H₀`. Every new tuple is by a member of `ps`, is not a proposal, has its
> proposal in its past if it is an echo, and has in its past no tuple of `H₀`
> outside `Vis`.

With `Vis` everything this is fair completion. With a smaller `Vis` it is the
content of hiding completion: the live participants finish without seeing the
rest, which may contain the second branch of an exposed participant.

`EnvC` is the form of the assumptions that survives the extension. It implies
`Env` and `EnvL` (`EnvC.toEnv`, `EnvC.toEnvL`) and passes to any history with
the same exposed participants (`EnvC.transfer`):

| `EnvC` | says |
|---|---|
| `one` | at most one participant is ever exposed (A1) |
| `self` | every quorum has a member that is never exposed |
| `meetS` | in any view that exposes nobody beyond those exposed in the history, learners in the common row share a participant sequential in the view (A3) |
| `rowExp` | if a view exposes no more than another, its common row is at least as large: the row depends only on who is exposed |

On `T_A` and `T_X`, with only fuses exposed, these hold by inspection of the
quorums; that is a hand check, not a Lean statement.

*The construction.* Above the visible part of `H₀`, live participants take one
owed action at a time (`Enabled`), each new tuple seeing everything visible so
far (`Good.step`). When nothing is owed, every live participant makes one
observation. The obligations at the end hold because whatever would be owed in
the last view was owed in the visible history.

*Why it stops.* Echoes, direct votes and deliveries are made once. Promises and
decisive votes could repeat, and the checker cannot rule that out, since it
looks at runs of bounded length. In the completion they do not:

> `BR.sup_step`. A value supported in the visible history is still supported
> after a step.

A step is by a live participant. The only way to kill a vote is a promise, and a
promise is for the one supported value. So it kills no direct vote for that
value. It kills no decisive vote for it either: if the vote is not dead, every
honest member of its quorum has all its promises in the past of the vote, so its
current promise is still the value the vote was cast on, and the rule forbids
promising the current promise again. Hence the supported value never changes,
every live participant makes at most one new promise (`Good.prom`), and a
decisive vote is repeated only after a new promise. The measure `rank` counts
the new promises, weighted, then the decisive votes that have every promise of
their quorum in their past, then the actions made once; every step increases it
(`rank_lt`) and it is bounded (`rank_le`).

**End to end.**

> `BR.completion_delivers`. Let `H₀` satisfy `Rules` and `EnvC`, and let `ps` be
> sequential in `H₀`. If `a` has a delivery certificate for `u` in `H₀`, `b` is
> equal to `a` or both are in the common row, and the quorum of `b` is within
> `ps`, then `H₀` extends, by members of `ps` only and without a new proposal or
> a new exposure, to a history that satisfies `Rules` and `EnvC` and in which
> every member of `ps` has a delivery event for `(b, u)`.

`BR.completion_delivers_proposal` is the same for Liveness 1.
[`BallotRecoveryWitness.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryWitness.lean)
has a history that satisfies `Rules`, `Env`, `EnvL`, `EnvC`, `Fair` and `Forward`
together (`Witness.nonvacuous`, `Witness.envC`), and an instance of the
completion at work: from proposals and echoes alone, the history extends to one
in which everybody has delivered (`Witness.delivers_from_echoes`).

**What this does and does not say.**

* Liveness here has the meaning it has everywhere in the framework: histories
  are finite, a fair history is a finished one, and fair histories exist above
  every history. Nothing is said about schedules that never come to rest.
* The supported value is unique only in views of tuples and of visible
  histories; `sup_unique` is not a statement about arbitrary sets of tuples.

**What is not in Lean.**

* A witness with an exposure in which a participant changes its promise and a
  learner is delivered afterwards. The witness is the run in which nothing goes
  wrong; `completion` covers the other runs, but none is exhibited.
* Budget two and several quorums per learner (Sections 15.5 and 15.6).
  Exposures that change no row are treated in Section 15.10.

### 15.9 Lean: the BR rules as a `Protocol`; depth four on two fuses

*Status: kernel-checked. `lake build` succeeds and the axiom audit
allows only `propext`, `Classical.choice` and `Quot.sound`.*

**The protocol.**
[`BallotRecoveryProtocol.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryProtocol.lean)
defines `BR.brProtocol`, a `Protocol` in the sense of `Statement.lean`
(Section 4), from quorums `Q`, a common row `row`, a topology `T`, a list of
all participants and a list `ls` of learners:

| Field | For the BR rules |
|---|---|
| `executions` | the models whose history satisfies `Rules` and `EchoRule` (an echo has its proposal in its past) |
| `env` | `EnvC Q row` for the history (Section 15.8); the topology is `T`; the correlation relation is `rowCorr row`: two learners are correlated when they are equal or both in the common row |
| `fair` | `FairModel`: who is marked live at some time is marked live at the end; the history is `Fair` for those participants; they meet the obligations `Forward` for the learners in `ls` |
| `local_closure` | the rules ask something of each tuple and its own past only (`Ok`, `rules_of_ok`) |
| `propose_free` | the rules ask nothing of a proposal (`ok_propose`) |
| `fair_sequential`, `fair_observes` | from `Fair`: the last tuple of a live participant has every event of a live participant in its past |
| `fair_completion` | from `BR.completion` (`fair_extension`) |

`brProtocol_hidingCompletion`: the protocol has the scheduling property of
`OneRound.lean`, by the same extension with a prescribed visible part.

The vocabulary of the framework is read off the BR symbols (`Symbols.toBase`);
its `voteSymb`, which `Protocol` does not use, lists the direct vote, the
promise and the decisive vote. The participants are given as a list, as in the
other protocol constructions here: a fair history has an observation by every
live participant.

**Correctness.**

> `BR.brProtocol_correctOn`. If every quorum of `l` in `T` contains `Q l`, the
> protocol has Agreement, and Liveness 1 and 2 for the learners in `ls`
> (`Local.CorrectOn`). `BR.brProtocol_correct`: if `ls` has every value, it is
> `Protocol.Correct`.

This is for every `Q`, `row` and `T`. Nothing in the rules or in the proof names
a hub or a fuse. What restricts the protocol is its environment: `EnvC`, one
quorum per learner, and a correlation relation with one common row.

**Two fuses.**
[`BallotRecoveryFuse.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryFuse.lean)
takes the fuse topology of Section 9 with `D = 2`: the hub `f 0`, the fuses
`f 1`, `f 2`, `L = g 0` with quorum `{f 1, f 2}`, `g i` with quorum
`{f i, f 0}`, and learners with quorum `{f 0}`. The standard assumptions allow
one fuse to be exposed: budget one. The quorums are `π.base`, the common row is
`π.fuseOk`, and `rowCorr π.fuseOk` is `π.κ` by definition.

* `Fuse.protocol_covers`. If every participant is the hub or a fuse, the
  environment assumptions of the protocol follow from `EnvOK` alone. This is the
  hypothesis of the lower bound. Conversely they imply `EnvOK`
  (`Fuse.envOK_of_envC`).
* `Fuse.depth_bound`. So `fuse_depth_lower_bound_proposal` applies: in every
  execution of the protocol on this topology, a delivery for `L` by its quorum
  alone, with an honest cone and after a proposal, has depth at least `4`.
* `Fuse.exact_witness`. There is a fair execution, within the environment
  assumptions, with exactly the quorum of `L` live, in which such a delivery has
  depth exactly `4`: `f 1` proposes, both fuses echo, both cast the direct vote,
  `f 2` delivers; the rest is `fair_completion`.

Over three participants and four values, every value a learner
(`Fuse.finiteProtocol`):

> `BR.Fuse.finite_optimal`. (1) The protocol is `Correct`, has
> `HidingCompletion`, its environment assumptions hold in every model on the
> topology that satisfies `EnvOK`, and they imply `EnvOK`. (2) It has a fair
> execution with exactly the quorum of `L` live in which a delivery for `L` by
> its quorum alone, with an honest cone and after a proposal, has depth `4`.
> (3) For every correct protocol over this vocabulary whose environment
> assumptions cover the topology and imply `EnvOK`, every such delivery has
> depth at least `4`.

For comparison, on the topology of the same shape: every delivery of the HBB4C
rules by the quorum alone has depth at least `5`
(`BudgetDepth.delivery_depth_of_usesOnly` with budget one), and HBB4CLocal
attains `5` (`Local.finite_live_exact_witness`). The own-vote recovery protocol
also reaches `4` there (`Local.fuse_gap`), with rules written for fuse
topologies.

**What this does and does not say.**

* Optimality is in the measure of the lower bound, on the topology with two
  fuses: deliveries for `L` by its quorum alone, in an honest cone, after a
  proposal.
* On other topologies of the class, `T_A` and `T_X` among them, the protocol is
  correct as soon as `EnvC` holds, which there is a hand check (Section 15.8).
  That its fast path has depth `4` there too is plain from the rules (the same
  four layers) but is not stated in Lean, and no lower bound of `4` is known
  there.
* Liveness is for the learners of a finite list, and the participants are
  finitely many.

**What is not in Lean.**

* A witness with an exposure in which a participant changes its promise and a
  learner is delivered afterwards. The theorems cover such runs; none is
  exhibited.
* Budget two and several quorums per learner (Sections 15.5 and 15.6).
  Exposures that change no row are treated in Section 15.10, with modified
  rules.

### 15.10 Lean: exposures that change no row

*Status: kernel-checked. `lake build` succeeds and the axiom audit
allows only `propext`, `Classical.choice` and `Quot.sound`.*

Sections 15.7 to 15.9 assume that at most one participant is ever exposed.
The rules fail without that (Section 15.5, Test 2), and the proofs use it in
one place: a view that shows an exposure shows the only one, so everybody else
in it is honest. This section removes the assumption. The namespace is `BRF`.

**The rules** are those the checker passed in Test 2
(`brk.py --slow 2 --ddeath cert`), for one quorum per learner
([`BallotRecoveryFree.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryFree.lean)).
Echo, direct vote, promise and delivery are as in BR. Two things differ.

* *Two recovery rounds.* The **preliminary vote** `S₁(l, x)` is cast when `l` is
  in the common row and every member of the quorum is sequential in the view
  with current promise `x` (this was the decisive vote of BR). The **decisive
  vote** `S₂(l, x)` needs in addition, from every member, a preliminary vote
  that has every promise of the quorum in view in its past (`Fresh`).
* *A direct vote dies on a certificate.* A direct vote for `x` is dead in a view
  when a participant sequential in it has a recovery vote, of either round, for
  another value and for a learner in the common row (`DeadD`). There is no
  condition that the view show an exposure.

The fast path is untouched: echo, direct vote, delivery, depth `4`.

**The assumptions** (`BRF.EnvF`):

| `EnvF` | says |
|---|---|
| `self` | every quorum has a member that is never exposed |
| `meetS` | in any view that exposes nobody beyond those exposed in the history, learners in the common row share a participant sequential in the view |
| `rowExp` | the common row depends only on who is exposed, and shrinks with exposures |
| `two` | **the row changes at most once**: such a view has the row of the end, or the largest row there is |

Nothing bounds the number of exposed participants. `two` is what is left of
budget one. The assumptions of the earlier sections are a special case
(`EnvF.of_envC`).

**What is proved**, in the same shape as before:

| | Theorems | File |
|---|---|---|
| Agreement | `BRF.agreement`, `agreement_events`; `sup_unique` | `BallotRecoveryFree.lean` |
| Liveness | `BRF.Forward` (obligations at the last tuple, now with both recovery votes), `livenessOne`, `livenessTwo` | [`BallotRecoveryFreeLiveness.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryFreeLiveness.lean) |
| Completion | `BRF.completion` (with a hidden part), `completion_delivers`, `completion_delivers_proposal` | [`BallotRecoveryFreeCompletion.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryFreeCompletion.lean) |
| Protocol | `BRF.brfProtocol`, `brfProtocol_hidingCompletion`, `brfProtocol_correctOn`, `brfProtocol_correct` | [`BallotRecoveryFreeProtocol.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryFreeProtocol.lean) |
| Non-vacuity | `BRF.Witness.nonvacuous`: a history with both recovery votes that satisfies everything; `delivers_from_echoes` | [`BallotRecoveryFreeWitness.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryFreeWitness.lean) |
| Instances | below | [`BallotRecoveryFreeFuse.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryFreeFuse.lean) |

**The argument.** A participant can now be sequential in a view and exposed
later: it says one thing in view and does another on a branch the view does not
show. Two facts replace "everybody else is honest".

* *A view with the largest row has one value* (`full_unique`). Any two learners
  that were in a row meet in a participant sequential in the view, and it echoed
  once. So all direct votes in the view, and with them all promises and recovery
  votes, are for one value.
* *A view with the row of the end has honest witnesses.* Two learners in its row
  are in the row at the end, so their quorums share a participant that is never
  exposed.

By `two` every view is of one kind or the other. The mover lemmas become:

> `BRF.stepD`. If a direct vote for `(a, u)` is dead in a view where `a` is in
> the row, some member of the quorum of `a` that is never exposed promised
> another value in that view.

The certificate that kills the vote carries a promise of the other value by
every member of the quorum of some learner `c` in the row. With the largest row
that contradicts the first fact. With the row of the end, `c` stays, and the
honest member common to the quorums of `a` and `c` is the one that promised.
This is where the certificate is needed: one member's promise, as in BR, could
be a liar's.

> `BRF.stepS`. If a decisive vote of the certificate for `(a, u)` is dead in a
> view where `a` is in the row, some member of the quorum of `a` that is never
> exposed promised after its own decisive vote, in that view.

The member `r'` whose promise kills the vote is only known to be sequential in
the view. Its preliminary vote is in the past of the dead vote, so its promise,
which is not, comes after that preliminary vote on the branch the view shows.
This is where the second round is needed. Take the first such promise. It needs
another value `y` to be supported. Direct votes for `y` are dead, by the
preliminary vote of `r'`. So the support is a decisive vote for a learner `c`
in the row. With the largest row that contradicts the first fact. With the row
of the end, the honest member `k` common to the quorums of `a` and `c` has its
promise of `u` in the past of the vote for `c` (which is not dead) and has
promised `y` after it: `k` moved.

`no_moverD` and `no_moverT` follow by induction on height, and Agreement and
"a delivered value stays supported" (`sup_of_delivered`) follow as before.
`sup_unique` does not need `two`: a decisive vote for a learner in the row kills
every direct vote for another value.

*The completion.* A recovery vote for another value now kills direct votes, so
in the extension a participant casts a recovery vote for `x` only while no other
value is supported (`Enabled`). The rules do not ask for this. At the end it
costs nothing: a participant whose current promise is `x` while another value is
supported still owes a promise. With that, `sup_step` holds as before, and the
measure counts both recovery votes.

**Instances.**

* *Two fuses, any participants.* `BRF.Fuse.protocol_covers` no longer asks that
  every participant be the hub or a fuse: the others are in no quorum and may
  equivocate, as a proposer would. `BRF.Fuse.finite_optimal` is the statement
  of Section 15.9 over four participants, one outside every quorum, and four
  values: correct, hiding completion, covers every environment the standard
  assumptions allow, a delivery of depth `4`, and no correct protocol does
  better.
* *A free member inside a quorum.* `baseX` adds a participant `x` to the quorum
  of `L`; `TX` is the topology. `envF_X`: the assumptions hold in every history
  in which the hub and one fuse are sequential, whatever `x` does.
  `protocolX_correct`, `protocolX_hidingCompletion`. `two_exposed`: a history in
  which `x` and a fuse are both exposed satisfies the rules and `EnvF`, and does
  not satisfy `BR.EnvC`.

**Relation to the checker.** The Lean rules are the checker's rules for one
quorum per learner, with any number of values. `TGA` to `TGD` with the budget of
Test 2 satisfy `EnvF` (a hand check). Three fuses with two of them exposed do
not: a view that shows one of the two exposures has a third row. That is the
configuration on which the checker breaks these rules (Test 1), so the theorem
and the counterexample do not meet.

**What this does and does not say.**

* "Budget one" is now: the row changes at most once. That is the reading of `B`
  as the number of row changes, proved for `B = 1`.
* An exposure is free when every quorum keeps an honest member and learners in
  the row keep a common participant that is sequential (`self`, `meetS`). The
  theorem does not say that every exposure is harmless.
* One quorum per learner, one common row, finitely many participants and
  learners, as before. The threshold systems of Section 15.6 are not covered.
* A delivery of depth `4` is exhibited on the fuse topology only, and the lower
  bound is known there only.

**What is not in Lean.**

* A run in which a participant actually lies, such as the 15-event execution on
  `TGA` that breaks BR. The theorems cover such runs; none is exhibited.
* Several quorums per learner; two or more row changes; more than one common
  row.

### 15.11 Two row changes: further checks, and the argument for `B` row changes

*Status: bounded checks with `tools/fuse_check/brk.py`, and a hand argument.
The argument has since been kernel-checked (Section 15.12). The checks are
bounded checks.*

Section 15.10 proves the case of one row change. For two there was only Test 1
of Section 15.5: three fuses, nobody else exposed. Two things were done here.
Budget two was run together with a free exposure. And the argument of Section
15.10 was redone for `B` row changes, to see what rules it needs.

**The rules for `B` row changes** are those the argument below asks for:

* `B` direct rounds, as in Section 15.5: `F₁(l, x)` on an echo quorum,
  `Fᵢ(l, x)` on `Fᵢ₋₁(l, x)` from the whole quorum, never after a promise of
  another value. `F_B` is decisive and a quorum of it delivers, at depth
  `B + 3`.
* `B + 1` recovery rounds: `S₁(l, x)` on current promises `x` of the whole
  quorum, `Sⱼ(l, x)` on `Sⱼ₋₁(l, x)` from the whole quorum, each with every
  promise of the quorum in view in its past. `S_{B+1}` is decisive.
* A direct vote dies on a recovery vote of any round for another value, for a
  learner in the row, by somebody sequential in the view.

For `B = 1` these are the rules of Section 15.10. In `brk.py`:
`--fast B --slow B+1 --ddeath cert`.

**The checks.** Topologies: three fuses (`fuse3`), and three fuses with a
participant `g` that can be exposed without changing a row, in the quorum of
the first fuse learner, of the learner that stays, or of `L`:

```
F3G1:  L = {q1, q2, q3}      L1 = {q1, c, g}   L2 = {q2, c}   L3 = {q3, c}
F3G3:  L = {q1, q2, q3}      L1 = {q1, c}      L2 = {q2, c}   L3 = {q3, c, g}
F3GA:  L = {q1, q2, q3, g}   L1 = {q1, c}      L2 = {q2, c}   L3 = {q3, c}
```

Two fuses and `g` may be exposed. `T_X` was also run with both of its fuses
exposable.

| Rules | Topology | Result |
|---|---|---|
| one direct round, two recovery rounds, `cert` (the rules of Section 15.10) | `F3G1`, `F3G3` | Liveness 2 violated, 16 events, two fuses exposed. As the bound requires |
| the same | `F3GA` | none up to 14: the bound is too short for a quorum of four |
| two direct rounds, two recovery rounds, `cert` | `F3G1`, `F3G3` | none up to 17 |
| the same | `F3GA` | none up to 16 |
| two direct rounds, three recovery rounds, `cert` | `fuse3` | none up to 17; Agreement alone up to 19; from the prefixes `f3-fast` (26), `f3-lone`, `f3-slow1`, `f3-slow2` (24) |
| the same | `F3G1`, `F3G3`, `F3GA` | none up to 17; Agreement alone up to 18 (`F3G1`) and 20 (`F3G3`); on `F3G1` and `F3G3`, runs with one proposal deliver from `F₂` votes, depth `5` (up to 15) |
| two direct rounds, with the `member` rule, or with one recovery round | `F3G1`, `F3G3` | none up to 16 |
| one direct round, two recovery rounds, `cert` | `T_X`, both fuses exposable | none up to 14 |
| two direct rounds, three recovery rounds, `cert` | `T_X`, both fuses exposable | none up to 15 |

What this shows, and what it does not. The number of direct rounds is
calibrated: with a free exposure present, one round breaks within the bound and
two do not. The recovery path is not calibrated. Within reach the checker does
not separate one, two or three recovery rounds, nor the `member` rule from
`cert`, when there are two direct rounds: every vote costs more events, and the
runs that would matter are longer than the search. The `T_X` rows say nothing
about whether two row changes on `T_X` need two direct rounds.

**The argument** (by hand). Assume, in place of `EnvF.two`: along nested views
the row changes at most `B` times. Say that a view *shows `j` changes* if `j` is
the largest number of changes along a chain of views inside it. Then a view that
shows no change has the largest row; a view with the row of the end is *final*;
a view that is not final shows at most `B − 1` changes; and a sub-view with a
different row shows fewer changes. The facts of Section 15.10 remain: a view
with the largest row has one value; in a final view, learners in the row share
an honest member; in any view, learners in the row share a member sequential in
it (`meetS`). One more is used:

> *Echo fact.* In a view that contains an echo quorum of `a` for `u`, with `a`
> in the row, no direct vote for another value, for a learner in the row, exists.

(The two echo quorums would meet in a member sequential in the view.)

*Pinning.* A vote of round `i` has the votes of round `i − 1` of the whole
quorum in its past. If a member is sequential in a view that contains its vote
of round `i − 1` for `u` and a promise of its own for another value, the promise
came after the vote: for a direct vote the rules forbid the other order, and for
a recovery vote the promise would be part of the basis. So the promise was made
in a view that contains the votes of round `i − 2` of the whole quorum. This is
the only way the argument learns anything about a participant that is
sequential in a view and exposed later. Each use costs one round.

*Direct votes* (generalising `stepD`). Let a view `W` contain `F_r(a, u)` from
every member of the quorum of `a` (`F₀` is the echo), with `a` in its row, and a
recovery vote for `(c, y)`, `c` in its row, `y ≠ u`. Suppose `W` is final, or
`r` is at least the number of changes `W` shows. Then an honest member of the
quorum of `a` promised `y` in `W`.

* `W` shows no change: impossible, one value.
* `W` is final: the honest member common to the quorums of `a` and `c`.
* Otherwise `r ≥ 1`. Take `k` common to the two quorums and sequential in `W`.
  It promised `y`, after its `F_r(a, u)` by pinning. If `k` is honest we are
  done. Its promise was made in a view `W'` with `F_{r−1}(a, u)` from everybody,
  in which `y` was supported. By the echo fact the support is not a direct
  vote. So it is a decisive recovery vote for some `(c', y)` with `c'` in the
  row of `W'`. If `W'` has the row of `W`, then `c'` is in the row of `W`:
  repeat in `W` with `c'`; the promise found is earlier than the last. If not,
  `W'` shows fewer changes and has one round fewer: repeat in `W'` with `r − 1`.

An honest member that promises another value after an `F_B` quorum has its own
`F_B` vote dead in its view. That vote brings `F_{B−1}` from everybody, and the
view is final or shows at most `B − 1` changes. So there is an earlier honest
mover, and by induction none. **`B` direct rounds suffice**, and by the lower
bound fewer do not.

*Recovery votes* (generalising `stepS`). Let a decisive vote `S_K(a, u)` of the
certificate be dead in a view `W` with `a` in its row: a member `r'`, sequential
in `W`, has a promise outside the past of the vote. Its `S_{K−1}` vote is in
that past, so the promise came after it. The first such promise is for another
value `y`, made in a view `W₁` that contains `S_{K−2}(a, u)` from everybody.
Direct votes for `y` are dead there, by the vote of `r'`. So `y` is supported by
a decisive vote for `(c, y)`, `c` in the row of `W₁`.

* `W₁` shows no change: impossible.
* `W₁` is final: the honest member `k` common to the quorums of `a` and `c`
  promised `y` after its promise of `u`, because the vote for `c` is not dead.
  It moved.
* Otherwise a common member `k` sequential in `W₁` did the same, and, by
  pinning on its `S_{K−2}` vote, after its own recovery vote for `(a, u)`.
  Repeat from `k` as from `r'`: in the same view while the row stays the same,
  in the smaller view, with one round fewer, when it does not.

`W₁` shows at most `B − 1` changes when it is not final, so `K − 2 ≥ B − 1`:
**`B + 1` recovery rounds suffice**. For `B = 1` the last case does not occur,
which is why Section 15.10 needs no pinning below `W₁`.

The rest of Section 15.10 does not depend on the number of rounds: uniqueness of
the supported value, the obligations, the two liveness proofs from the mover
lemmas, and the completion with its measure (direct votes of each round are made
once; recovery votes of each round are counted when up to date).

**What is open.**

* Whether `B + 1` recovery rounds are needed. The argument uses them; the
  checker cannot tell; no execution that breaks two recovery rounds at `B = 2`
  has been constructed. It does not matter for the latency, which is that of
  the fast path.
* Budgets above two in the checker. Four fuses with three direct rounds is
  beyond the search.

### 15.12 Lean: `B` row changes

*Status: kernel-checked. `lake build` succeeds and the axiom audit
allows only `propext`, `Classical.choice` and `Quot.sound`.*

The argument of Section 15.11 is in Lean, in the namespace `BRK`, and with it
everything that Sections 15.7 to 15.10 prove for one row change.

**The rules**
([`BallotRecoveryRounds.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryRounds.lean)).
The parameter is `b = B − 1`. There is a symbol for each round.

| Event | Rule (`BRK.Rules`) |
|---|---|
| `dir 0 l x` | an echo quorum of `l` for `x` (`dir0?`) |
| `dir (i + 1) l x` | `dir i l x` from the whole quorum (`dirS?`) |
| any `dir i l x` | by a member of the quorum, never after a promise of another value (`dirNP`) |
| promise of `x` | `x` is the one supported value and not the current promise (`promise?`) |
| any `rcv j l x` | by a member, `l` in the row, every member sequential in the view with current promise `x` (`rcvAll`) |
| `rcv (j + 1) l x` | from every member, `rcv j l x` with every promise of the quorum in view in its past (`rcvS?`) |
| delivery | `dir b` from the whole quorum, or `rcv (b + 1)` from the whole quorum on one basis (`deliver?`) |

`dir b` and `rcv (b + 1)` are decisive. A direct vote is dead when somebody
sequential in the view has a recovery vote of any round for another value, for a
learner in the row. A delivery from direct votes has depth `b + 4 = B + 3`. For
`b = 0` these are the rules of Section 15.10.

**The assumptions** (`BRK.EnvK`). `self`, `meetS` and `rowExp` are as in `EnvF`.
In place of `two` there is a **rank** `rk` of views, which counts the row
changes a view shows:

| `EnvK` | says |
|---|---|
| `rkMono` | a view that exposes more has at least the rank |
| `rkRow` | views with nested exposures and the same rank have the same row |
| `rkZero` | a view of rank `0` has the largest row |
| `rkBound` | the history has rank at most `b + 1` |

One row change is the case `b = 0`: `EnvK.of_envF` derives `EnvK 0` from `EnvF`,
with the rank that is `0` on the views with the largest row and `1` elsewhere.

**What is proved.**

| | Theorems | File |
|---|---|---|
| Agreement | `BRK.agreement`, `agreement_events`; `sup_unique` | `BallotRecoveryRounds.lean` |
| Liveness | `BRK.Forward` (obligations round by round), `livenessOne`, `livenessTwo` | [`BallotRecoveryRoundsLiveness.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryRoundsLiveness.lean) |
| Completion | `BRK.completion` (with a hidden part), `completion_delivers`, `completion_delivers_proposal` | [`BallotRecoveryRoundsCompletion.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryRoundsCompletion.lean) |
| Protocol | `BRK.brkProtocol`, `brkProtocol_hidingCompletion`, `brkProtocol_correctOn`, `brkProtocol_correct` | [`BallotRecoveryRoundsProtocol.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryRoundsProtocol.lean) |
| The fuse topology, every `B` | below | [`BallotRecoveryRoundsFuse.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryRoundsFuse.lean) |

**The two descents, as formalised.** `Pin V a u r` says that the view has, from
the whole quorum of `a`, the direct vote for `(a, u)` of the round below `r`
(the echo, if `r = 0`).

> `BRK.stepD`. Let a view `W` satisfy `Pin W a u r`, have `a` and `c` in its
> row, and contain a recovery vote of round `0` for `(c, y)` with `y ≠ u`. If
> `W` has the rank of the end, or rank at most `r`, then some member of the
> quorum of `a` that is never exposed promised another value in `W`.

The proof is the one of Section 15.11, by induction on the height of the
recovery vote: rank `0`, the echo fact; the rank of the end, an honest common
member; otherwise pinning (`dir_before_promise`), then the same view with an
earlier recovery vote if the rank is unchanged, or the view of the promise, with
`r − 1`, if it is smaller.

`PinS e₀ V a u j` says that the view has, from the whole quorum, recovery votes
of round `j` for `(a, u)` that lie in the past of the decisive vote `e₀` and
have its promises in their past.

> `BRK.descS`. Fix the decisive vote `e r₀` of a certificate for `(a, u)`. Let a
> view `T` of rank at most `j + 1` satisfy `PinS (e r₀) T a u j`, with `a` in
> its row. If a member of the quorum, sequential in `T`, has in `T` a promise
> that is not in the past of `e r₀`, then some member that is never exposed
> promised after its own decisive vote, in `T`.

By induction on the height of the promise. `stepS` applies it to a view in
which a decisive vote of the certificate is dead, with `j = b`: this is where
`b + 2 = B + 1` recovery rounds are used.

**The fuse topology, for every `B`.** With `D = b + 2` fuses, `B = b + 1` of
which may be exposed, the rank of a view is the number of fuses it shows exposed
(`Params.exposed`).

* `BRK.Fuse.envK_of`: `EnvK` holds in every history in which the hub and one
  fuse are sequential, for any quorums that contain the hub for every learner
  but `L` and each fuse for `L` and for its own learner.
* `BRK.Fuse.protocol_covers`: so the environment assumptions follow from
  `EnvOK`, over any participants.
* `BRK.Fuse.depth_bound`: the lower bound applies: depth at least `b + 4`.
* `BRK.Fuse.exact_witness`: a fair execution with a delivery of depth exactly
  `b + 4`: the first fuse proposes, then all fuses echo, cast the direct votes
  of rounds `0` to `b`, and deliver.

> `BRK.Fuse.finite_optimal b`. Over `b + 4` participants, one of them outside
> every quorum, and `b + 4` values: (1) the protocol is `Correct`, has
> `HidingCompletion`, its environment assumptions hold in every model on the
> topology that satisfies `EnvOK`, and they imply `EnvOK`; (2) it has a fair
> execution with exactly the quorum of `L` live in which a delivery for `L` by
> its quorum alone, with an honest cone and after a proposal, has depth `b + 4`;
> (3) for every correct protocol over this vocabulary whose environment
> assumptions cover the topology and imply `EnvOK`, every such delivery has
> depth at least `b + 4`.

So for every `B ≥ 1` the bound `B + 3` is attained on the fuse topology by rules
that name no hub and no fuse. HBB4CLocal needs `B + 4` there (`Local.fuse_gap`).
The own-vote recovery protocol also reaches `B + 3`, with rules written for fuse
topologies.

**What this does and does not say.**

* There is one family of rules, with the parameter `B`, that is a correct
  protocol on every topology with one quorum per learner whose common row
  changes at most `B` times in the sense of `EnvK`, and whose fast path has
  depth `B + 3`. It is optimal on the fuse family. Elsewhere no lower bound is
  known.
* The rank is a function given with the topology. On fuse topologies it is the
  number of exposed fuses. Section 15.14 shows that it need not be given, and
  how the bound relates to `MaxDepth` of the framework.
* `B + 1` recovery rounds are used. Whether fewer suffice is open (Section
  15.11) and does not affect the latency.
* A delivery of depth `B + 3` is exhibited on the fuse topologies only. A run
  that takes the recovery path is exhibited only for `B = 1`
  (`BRF.Witness.nonvacuous`).
* `Fuse.envK_of` covers quorums with free members, as in Section 15.10, but the
  instance with a free member is not spelled out for `B > 1`.

**What is not in Lean.** Several quorums per learner together with more than one
row change (Section 15.13 has several quorums with one row change); more than
one common row.

### 15.13 Several quorums per learner: the argument, a limit, and the Lean proof

*Status: the rules and theorems of this section are kernel-checked (`lake build`;
the axiom audit allows only `propext`, `Classical.choice` and
`Quot.sound`). The failure reported under "The limit" is a bounded check with
`brk.py`.*

The setting is that of Section 15.10, one row change and any number of
exposures, with a family of quorums `Qs l` for each learner in place of one
quorum. The namespace is `BRM`.

**The rules**
([`BallotRecoveryQuorums.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryQuorums.lean)).
They are the rules of Section 15.6, with two things made precise.

| Event | Rule (`BRM.Rules`) |
|---|---|
| `D(l, x)` | some quorum of `l` has echoed `x`; the voter has not promised another value (`direct?`). Any participant may cast it |
| `R(x)` | `x` is the one supported value and not the current promise (`promise?`) |
| `S₁(l, x)` | in order for some quorum `O` of `l`: the voter is in `O`, `l` is in the row, every member of `O` is sequential in the view with current promise `x` (`RecOK`) |
| `S₂(l, x)` | in order for some quorum `O`: as `S₁`, and every member of `O` has an `S₁(l, x)` with every promise of `O` in view in its past (`DecOK`) |
| delivery | `D(l, x)` from all of some quorum; or `S₂(l, x)` from all of some quorum `O`, each in order for `O`, on the same promises of `O` (`Delivered`) |

*The event does not name the quorum.* What a recovery vote is in order for can be
read off its past, so one vote serves every quorum for which the conditions
hold. A decisive vote that is in order for a quorum is in order for every
smaller quorum containing the voter (`DecOK.restrict`).

*Death.* A direct vote dies as in Section 15.10, on a recovery vote for another
value. A decisive vote is dead, in a view that shows an exposure, when **every**
quorum it is in order for has a member, sequential in the view, with a promise
outside the past of the vote (`DeadT`). So a vote that is not dead is in order
for a quorum without newer promises (`alive_quorum`), and that quorum is what
the argument compares.

**The assumptions** (`BRM.EnvM`).

| `EnvM` | says |
|---|---|
| `ne` | quorums are not empty |
| `meetS` | in a view that exposes no more than the history, **any two quorums** of learners in the row share a participant sequential in the view |
| `rowExp`, `two` | as in `EnvF`: the row depends only on who is exposed and shrinks; every such view has the row of the end or the largest row |
| `least` | a learner outside the row at the end has a least quorum, with a member that is never exposed |

The correlation relation is the one used throughout: two learners are correlated
when they are equal or both in the row. One quorum per learner is a special
case: `EnvM.of_envF` derives `EnvM` for the families of supersets from `EnvF`.

**The argument** is that of Section 15.10, with the quorum of the certificate in
the place of "the quorum of the learner". A *mover* is a member of that quorum.
Where the old argument takes the participant common to the quorums of two
learners, the two quorums are now the quorum of the certificate and a quorum
that the other vote is in order for.

* `stepD`: if a direct vote for `(a, u)` is dead in a view with `a` in the row,
  then for **any** quorum `O` of `a` some honest member of `O` promised another
  value there. The recovery vote that kills it is in order for a quorum `O'` of
  a learner that stays, and `O` and `O'` share an honest member.
* `stepS`: if a decisive vote of the certificate on `O` is dead, it is so for
  `O` in particular, since it is in order for `O`. The first later promise of
  the member concerned is supported by a decisive vote that is not dead, hence
  in order for a quorum `O'` without newer promises; an honest member of `O`
  and `O'` is the mover.
* `agreement`, `sup_unique`: as before. Two certificates from direct votes
  agree because their echo quorums share an honest member.

**Liveness and completion**
([`BallotRecoveryQuorumsLiveness.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryQuorumsLiveness.lean),
[`BallotRecoveryQuorumsCompletion.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryQuorumsCompletion.lean)).
Liveness is for a learner with *some* live quorum, as `Protocol.Correct` states
it. A certificate on a quorum that is not live is carried to the live quorum by
the recovery path, also when the two learners are the same (`livenessTwo`). For
a learner outside the row the certificate restricts to the least quorum, which
is inside every live quorum.

The obligations (`BRM.Forward`) ask, for every quorum a recovery vote is in
order for, for such a vote with every promise of that quorum in its past. For
the decisive vote the vote must itself be in order for that quorum: **a
participant casts the vote again when a further quorum becomes ready**. In the
completion it does so only after a new promise or a new preliminary vote, and
the measure has three levels accordingly (`rank`, `rank_lt`).

**The protocol and the instance**
([`BallotRecoveryQuorumsProtocol.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryQuorumsProtocol.lean),
[`BallotRecoveryQuorumsThreshold.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryQuorumsThreshold.lean)).
`brmProtocol` takes the quorums of the topology itself; `brmProtocol_correctOn`,
`brmProtocol_correct` and `brmProtocol_hidingCompletion` are as before, and
`envOK_of_envM` shows that the assumptions imply the standard `EnvOK`.

The instance is `TH1` of Section 15.6: participants `z, c1, c2, c3, c4`;
`M` has every set with three of the `c`'s, `du = {z, c1, c2}`, `dy = {z, c3, c4}`.
`dy` is in the row while `z`, `c3` and `c4` are sequential.

> `BRM.Threshold.summary`. (1) The protocol is `Correct`, has `HidingCompletion`,
> its environment assumptions hold in every model on `TH1` that satisfies
> `EnvOK`, and they imply `EnvOK`. (2) It has a fair execution, with exactly the
> quorum `{c1, c2, c3}` of `M` live, in which a delivery for `M` by that quorum,
> with an honest cone and after a proposal, has depth `4`. (3) Its assumptions
> admit a history in which `z` and `c3` are both exposed and `dy` has left the
> row.

For (1), `safe_of_envOK` shows that `EnvOK` forces `c1` and `c2` to be
sequential and one of `c3`, `c4`: each is the only participant common to two
quorums of correlated learners. No lower bound for `TH1` is proved. HBB4CLocal
needs budget one there (`not_depthLE_zero`, Section 15.14), and with budget one
its slow deliveries have depth at least `5` on every topology
(`BudgetDepth.slow_delivery_depth`); the two statements are not combined in
Lean.

**The limit.** Without `least` the rules are not correct. The topology

```
TL:  A = any three of {c1, c2, c3, c4}   (leaves the row when c1 or c2 is exposed)
     C = {c1, c2, d}
```

has the two learners in one row until `c1` is exposed; afterwards `A` is
correlated only with itself, and any two of its quorums still share an honest
acceptor. `brk.py` finds, with 14 events, a fair execution in which `A`
delivers `v` from `{c1, c3, c4}`, `c2` has promised `w`, which `C` supports, and
the live quorum `{c2, c3, c4}` of `A` never delivers: `c2` may not cast a direct
vote after its promise, and outside the row `A` has no recovery votes. Cascade
Termination fails for `A` with itself. HBB4CLocal with budget one shows no
violation on `TL` up to 15 events.

A learner outside the common row is a row of its own. With one quorum its
certificate is seen by everybody who must deliver; with several it needs a
recovery path, and promises that are shared by the whole common row do not give
it one. This is the problem of more than one common row.

**Bounded checks.** `--opts anyF` lets every participant cast direct votes, as
the Lean rules do.

| Command | Result |
|---|---|
| `brk.py --topo "$TL" -N 14 --budget 1 --mayexpose c1 $C --viol cascade` | SAT: the execution above |
| `gen.py --topo "$TL" -R 2 --dr 1 -N n --guard uoo --trig dec --all-vote --budget 1 --common-view`, `n = 13, 14, 15` | UNSAT: `HBB4.Local` |
| `brk.py --topo "$TH1" -N 13 $X1 $C`, and with `--opts anyF` at `13`, `14` | UNSAT |
| `brk.py --topo "$TH1" -N 13 $X1 $C --opts anyF --viol fast` | UNSAT: delivery from direct votes |
| `brk.py --topo "$TH1" -N 17 $X1 $C --opts anyF --viol agree` | UNSAT |
| `brk.py --prefix P $X1 $C --opts anyF -N 28` for `th1-anchors`, `th1-fastM`, `th1-slowM` | UNSAT |

Here `TL='A=3@c1,c2,c3,c4!c1.c2; C=c1.c2.d'`, and `TH1`, `X1`, `C` are as in
`tools/fuse_check/README.md`.

**What is not covered.** A learner with several quorums that leaves the row
(the rules fail). More than one row change with several quorums: the
development of Section 15.12 has one quorum per learner. Lower bounds.

### 15.14 The rank and `MaxDepth`

*Status: kernel-checked
([`BallotRecoveryDepth.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryDepth.lean)).
The example in "The converse" is a hand argument.*

Section 15.12 bounds the row changes by a rank of views given with the
environment. HBB4 bounds them by `MaxDepth`, counted along causal chains of the
execution (`DepthLE`). Three facts relate them.

**The rank is not a parameter.** Say that a view `V` is *reached by `n` steps*
when there are views `U₀, …, Uₙ = V`, each exposing no more than the next, along
which the common row gets strictly smaller `n` times (`BRK.Steps`).

> `BRK.EnvK.steps_bound`. Under `EnvK` with parameter `b`, for any rank, no view
> that exposes no more than the history is reached by more than `b + 1` steps.
>
> `BRK.EnvK.of_steps`. Conversely, if `self`, `meetS` and `rowExp` hold and the
> history is reached by at most `b + 1` steps, then `EnvK` holds with the
> canonical rank `rkC`: the largest number of steps by which a view is reached.

So the assumption of Section 15.12 is: *the common row changes at most `B` times
along any chain of views that expose no more than the history does*.

**The assumptions of the rules imply the depth assumption of HBB4.** In a model
with the correlation relation of one common row, the times of a depth chain of
the framework form a chain of steps (`steps_of_depthChain`).

> `BRK.depthLE_of_envK`, `brkProtocol_depthLE`. Every environment of the protocol
> for `B = b + 1` row changes satisfies `DepthLE` with budget `B`.
>
> `BRM.depthLE_of_envM`, `brmProtocol_depthLE`. Every environment of the protocol
> for several quorums satisfies `DepthLE` with budget `1`.

So these protocols assume at least what HBB4CLocal with budget `B` assumes about
depth.

**The converse** is not a statement about one execution. `Steps` ranges over all
views that expose no more than the history, `MaxDepth` over the views that occur
in it. On three fuses, an execution in which two fuses are exposed and every
world sees neither exposure or both has depth one, and the history is reached
by two steps. The depth assumption of HBB4 with budget one holds in that
execution; the assumptions of Section 15.12 hold only with `B = 2`. Whether the
rules for `B = 1` are in fact correct there is not known: the proofs use the
assumptions at views of tuples of the history, and at the views of the tuples a
completion adds.

The two bounds agree when the bound is a property of the topology. On the fuse
topology with `B + 1` fuses the standard assumption gives `EnvK`
(`BRK.Fuse.envK_of`). On `TH1` it gives `EnvM` (`BRM.Threshold.envM_of_safe`),
and there the depth is exactly one:

> `BRM.Threshold.depthLE_one`. On `TH1`, `EnvOK` gives `DepthLE` with budget `1`.
>
> `BRM.Threshold.not_depthLE_zero`. Some model on `TH1` within `EnvOK` does not
> satisfy `DepthLE` with budget `0`.

**Not done.** A statement for classes of executions: that on a topology where
every execution within the standard assumption has depth at most `B`, every
history is reached by at most `B` steps. It needs, for a chain of views, an
execution in which they occur in that order.
