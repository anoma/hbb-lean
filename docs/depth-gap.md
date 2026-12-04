# How deep must a delivery be? The depth gap for heterogeneous broadcast

## Update 10: exact quorum formula and infinite payloads under constant correlation

The questions are stated in [`final-optimality-questions.md`](final-optimality-questions.md).

Both questions are answered for constant total correlation with one quorum
system used by every learner. With at least two values and a nonempty target
family, the best depth is 2 when some participant is in every quorum and two
quorums meet only there, or when there are exactly two participants and every
quorum is both of them. Otherwise it is 3 when every three quorums share at
least two participants, and 4 otherwise. The test takes `O(b³ n)` bit
operations for a normalized basis of `b` quorums on `n` participants. The same
answer holds for `Nat` payloads and for every finite payload type with at
least two values. One executable selector returns optimal rules with all
original guarantees and a depth-three fast run.

Outside that subclass the questions remain open: correlation that changes
with exposure, constant correlation that is not total, and learners with
different quorum systems. No complexity lower bound is claimed. Two obstructions are
checked: restricting the joint learner/payload type can change the optimum,
and rules for an arbitrary infinite payload type cannot have computably
enumerable permitted histories.

[Results and remaining scope](remaining-questions-results.md) ·
[Classification](constant-total-classification.md) ·
[Depth-four lower bound](triple-quorum-lower.md) ·
[Countable compiler](countable-constant-total-compiler.md) ·
[Infinite-payload results](infinite-payload-results.md) ·
[Review of the classification proofs](constant-depth-review.md)

## Update 09: finite payload-target cutoff

The questions are stated in [`exposure-depth-questions.md`](exposure-depth-questions.md).

For each candidate depth, a computable number of distinct scored payloads
suffices for full-target feasibility in the same finite exposure instance.
The reduced depth search computes the original optimum and returns exactly
the preceding optimal fast protocol. Correctness, allowed proposals,
learner identifiers and the original environment still range over the full
ambient value type. Two-payload sufficiency and the exact infinite-payload
compiler remain open.
[Formula, runnable search, checked proofs and remaining questions](payload-target-cutoff.md)

The following update sections retain their historical scopes.

## Update 08: exact optimum and an actual depth-three fast path

The questions are stated in [`exposure-depth-questions.md`](exposure-depth-questions.md).

The finite-exposure optimizer now returns one protocol with both the exact
original slow optimum and an honest all-live fast delivery at depth three
with exactly one proposal world. The transformation preserves the original
correctness, hiding completion, `ThyLive`, environment, individual budgets
and all five fast contracts. The remaining open issue is the exposure-only
two-value/infinite-value reduction.
[Construction, proof and remaining issue](optimal-fast-witness.md)

The update sections below record their historical scopes. Update 08 closes
the general fast-witness issue stated in update 07.

## Update 07: exact computation for every finite exposure table

The questions are stated in [`exposure-depth-questions.md`](exposure-depth-questions.md).

Changing protected correlation rows are now covered. A terminating finite
search computes the original optimum for finite participants and values,
with individual budgets and a finite protected learner list. Its actual
compiled protocol retains the original environment, correctness, hiding
completion, `ThyLive` and all five `FastGuarantees`; necessity gives the
matching lower bound against every original protocol. The exposure-only
two-value/infinite-value reduction and a general one-proposal depth-three
fast witness remain open.
[Finite formula, compiler, proof and remaining issues](changing-exposure-depth.md)

Updates 03–06 below record earlier scopes; their open finite-exposure
questions are superseded by update 07.

## Update 06: exact synthesis with fixed protected exposure rows

The questions are stated in [`exposure-depth-questions.md`](exposure-depth-questions.md).

The exact finite optimizer now permits changing unprotected rows. Zero
budgets on protected learners suffice even when other budgets are positive.
A finite scope check recognizes the more general case of fixed protected
rows and fixed rows related to them. The actual returned protocol attains
the original protected optimum with the original environment, hiding,
`ThyLive`, `FastGuarantees` and depth-three fast witnesses. General changing
protected rows and exposure-only binary sufficiency remain open.
[Algorithm, strict extension example and proofs](protected-exposure-depth.md)

## Update 05: exact synthesis for fixed admitted exposure rows

The questions are stated in [`exposure-depth-questions.md`](exposure-depth-questions.md).

A finite profile check now selects every exposure instance whose admitted
correlation rows are fixed, including every zero-budget instance. The exact
optimizer handles non-total relations and empty rows, retains the entire
original environment and individual budgets, and returns one runnable
protocol attaining the original protected optimum with hiding completion,
`ThyLive`, `FastGuarantees` and a depth-three fast witness. The answer is two,
three or four for a nonempty target family, and zero otherwise.
`StaticExposureSynthesis.checked_rows` and `zero_budget` are the checked
endpoints. Changing admitted rows and exposure-only binary sufficiency remain
open. [Finite check, algorithm, proof and scope](static-exposure-depth.md)

## Update 04: exact finite synthesis for constant total correlation

The questions are stated in [`exposure-depth-questions.md`](exposure-depth-questions.md).

The original optimum is now computed by a terminating finite search on the
constant-total-correlation subclass. The search returns runnable local rules
that attain the optimum for every target of a finite protected learner list,
with individual budgets, the exact original environment, `Local.CorrectOn`,
hiding completion, `ThyLive` and `FastGuarantees`. The checked endpoint is
`FiniteExposureSynthesis.constant_total`. The optimum is two, three or four
when the target family is nonempty, and zero otherwise.

The finite syntax cutoff and the completeness proof are established; the
algorithm has no test over unbounded histories. The general problem for
changing exposure rows and exposure-only binary-payload sufficiency remain
open. The same compiled protocol has an all-live, one-proposal honest fast
delivery at depth three using initial startup announcements. The slow target
convention is unchanged; the separate fast witness does not impose slow
`AfterProposal`. [Algorithm, proof, size bounds and remaining issues](finite-exposure-depth.md)

## Update 03: computation within the delivery-invariant class

The questions are stated in [`exposure-depth-questions.md`](exposure-depth-questions.md).

The new follow-up result stays within `DeliveryInvariant.Invariant` on **both**
branches of a halting reduction. Four participants, six fixed learner/value
names, fixed principal quorums and budget one give exact original slow optimum
**three for nonhalting and four for halting**. A separate two-prefix argument
excludes a uniform optimal compiler with computably enumerable finite
permissions, including one additionally required to preserve the fast contracts.

A second computable delivery-invariant instance has unrestricted optimum four,
while every binary payload restriction admits all its targets within three.
The comparison retains all learner names and quorums; it explicitly restricts
admissible proposal payloads. This counterexample is proved not exposure-based.

The finite exposure-table questions remain open here: neither a general exact
optimum algorithm nor an optimal executable compiler is proved, and binary
sufficiency in that narrower class is unresolved. The new executable finite
profile test decides the original environment under its stability premise;
it does not decide protocol feasibility.
[Question-by-question results, proofs and remaining gap](delivery-invariant-depth.md)

## Further result: effective optimality on individual instances

The questions are stated in [`instance-optimality-questions.md`](instance-optimality-questions.md).

The subsequent request for a computable instance formula and one effective
protocol compiler optimal throughout the original domain has a negative answer
for history-dependent correlation programs. A checked family fixes five
participants, two protected learners/values, the quorums and budget one, while
varying only a total computable correlation rule. Its exact original slow
minimax depth is **three when an encoded machine does not halt and five when it
halts**. All instances satisfy the original generic stability and null-invariance
premises. The reduction rules out a computable exact formula and a decidable
strict-speedup test. A separate finite-prefix enumeration argument rules out an
optimal compiler whose finite execution permissions are uniformly computably
enumerable; it does not assume a fairness decider.

There are also new positive exact results: the repaired crossed-fuse instance
has optimum four; a three-participant principal-quorum instance has optimum
three; and the star now has an explicit depth-two protocol with arbitrary
values, individual budgets, the original fast contracts, executable permission
checks and trace replay. The full-domain impossibility theorem does not classify
every finite exposure truth table. That narrower algorithmic question is not
proved here. [Complete answer, proofs and scope](effective-topology-depth.md)

## Resolution of the six follow-up questions

The questions are stated in [`follow-up-questions.md`](follow-up-questions.md).

The replacement headline theorem is
`HBB4.HeterogeneousRecovery.Pooled.Run.exists_protocol_of_deliveryInvariant` in
[HeterogeneousPooledRecovery.lean](../ModalDistribution/LowerBound/HeterogeneousPooledRecovery.lean).
It supplies **one protocol combining separate learner budgets, arbitrary proposable
values, a finite protected learner pool, the original fast path, and hiding
completion**. For each protected learner `a`, its existential good-case slow
delivery depth is

\[
\max(1,B(a))+3
=\begin{cases}B(a)+3 & B(a)\ge1,\\4 & B(a)=0.\end{cases}
\]

The original environment is unchanged: it uses the original topology and
correlation, the original `EnvOK` and coherence conditions, and each learner's
own budget. The protocol is chosen before the learner, proposed value, quorum,
or deliverer. For every protected learner, every value, every nonsingleton
quorum and every designated member of that quorum, there is a fair execution
with exactly that quorum live, exactly one actual proposal, the Happy
Termination antecedent, and an external `DeliverSlow` at the stated depth.
Its causal cone is honest, uses only that quorum, and satisfies `AfterProposal`.
This remains an existential good-schedule statement. It is not a bound on all
asynchronous schedules. [Exact witness](../ModalDistribution/LowerBound/HeterogeneousPooledWitness.lean)

The theorem requires finite participants and a finite list of protected
learners; the value type can be infinite. It assumes the original
backward-rule-dependent environment stability, null-observation invariance,
nonemptiness of the standard environment, and the delivery invariance described
below. `Local.CorrectOn` asks both termination properties for protected
learners and Agreement for every actual pair of slow deliveries whose learners
are finally correlated at every observer. The additional
`FastGuarantees` states the original fast-path contracts explicitly.
[Combined construction and proof](combined-recovery.md)

### 1. Stable correlations beyond exposure

**Yes, `B+3` is attainable for positive budgets when correlation does not read
delivery events.** Exposure dependence is unnecessary. The sufficient
property actually used is invariance under this one injective recoding:
in a protocol execution, replace a slow-delivery label with arguments `[a,v]`
by the same symbol with arguments `[a,v,v]`, recursively throughout the history.
On arbitrary prehistories the injection pads every slow-symbol payload of length
at least two by duplicating its second entry. It fixes all other event symbols,
participants, predecessor lists and causal depth. The
correlation relation at every observer must be identical before and after this
recoding. `FrozenRecovery.Concrete.DeliveryInvariant.Invariant` is the exact
predicate. `invariant_of_mask` covers every correlation factoring through the
history with slow-delivery arguments erased. It therefore includes correlations
which inspect non-delivery events, their authors, their order and their causal
relations. It even permits some dependence on the presence of a delivery
symbol, provided its arguments are ignored.
[Recoding and transfer](../ModalDistribution/LowerBound/FrozenRecoveryDeliveryInvariant.lean)

A concrete example has participants `Fin 2`, arbitrary natural-number proposal
values, protected learners `[0,1]`, and budgets `B(a)=a+1`. Its correlation is
total before a visible proposal of `0` and equality afterwards. It is proved
not exposure-based, while satisfying recoding invariance and both stability
hypotheses. One protocol gives learners `0` and `1` depths four and five for
every natural-number input, including inputs outside the learner pool.
[Explicit joint example](../ModalDistribution/LowerBound/HeterogeneousPooledExample.lean)

The ordinary echo/vote rules of the new protocol already satisfy the old
backward constraints. The recoding makes an early slow decision an inert old
label. The original stability premise then establishes the environment of the
recoded execution, and injectivity plus correlation invariance transfers that
environment back. This replaces the old action-independent stability assumption
by the original HBB4CLocal assumption. The proof preserves the fast labels and
their original guards as well.
[Joint environment transfer](../ModalDistribution/LowerBound/HeterogeneousPooledCorrectness.lean)

Here “delivery-independent” concerns the entire delivery-symbol label,
including malformed argument lists, at every prehistory. Merely ignoring one
well-formed delivery formula does not by itself establish invariance. The
criterion can also fail because of behavior outside admissible executions;
such failure alone is not a lower bound.

The distinction used by the proof is **whether the interpretation can detect
the changed decision permission**, not whether it depends only on participant exposure or how many
row changes a particular witness happens to realize. Recoding invariance is a
sufficient property, not a claimed necessary characterization of every topology
which admits an earlier protocol. When arbitrary delivery-sensitive
correlations are admitted, the matching clock gives the opposite answer:
it requires depth `B+4` for the specified honest quorum-only delivery after a
proposal, even from a competitor with hiding completion and the exact standard
environment. The original local protocol attains the bound. Moreover this
clock satisfies both original generic hypotheses, `EnvStable` and
`TickInvariant`, and fails the actual recoding-invariance test.
`Local.MatchingClock.genericEnvStable`, `tickInvariant`, `no_goodCase`, and
`not_deliveryInvariant` establish these facts.
[Clock stability and exclusion](../ModalDistribution/LowerBound/MatchingClockStability.lean)

Thus no non-delivery-reading counterexample forces `B+4` under these hypotheses.
A single protocol family can nevertheless work on the entire original domain:
choose the combined recovery rules on the invariant class and retain
HBB4CLocal elsewhere. This choice is fixed for the topology and correlation;
it never mixes the two protocols within an execution.
`UniversalRecovery.exists_protocol_everywhere` proves this for every original
local instance with completion and hiding completion. Its improvement clause
requires the stated invariance, stability, null invariance and nonempty
environment; outside that clause it returns the original protocol.
`exists_protocol_constant` derives those original properties directly from the generic hypotheses at a
constant budget. This is a mathematical selection of a rule set from the fixed
interpretation; no algorithm deciding correlation invariance is asserted. It
satisfies “works everywhere HBB4CLocal works and improves its slow path on the stated class.” If the intended alternative instead demands
`B+3` on **every** original topology, that alternative is false by the clock.
[Entire-domain protocol family](../ModalDistribution/LowerBound/UniversalRecovery.lean)

### 2. Separate learner budgets

**Under the invariance hypotheses above, a positive-budget learner gets
`B(a)+3` independently of larger budgets in its correlation row.** Set its direct rank to `d(a)=B(a)-1`, with natural subtraction,
and its high rank to `d(a)+1`. A trigger anchored at `a` is justified by two
conflicting votes of ranks at least `d(a)`. That conflict exhausts the possible
changes of `a`'s row. Symmetry and transitivity then freeze the complete
protected correlation class, including protected members with larger advertised
budgets.
[Unequal-budget safety](../ModalDistribution/LowerBound/HeterogeneousRecoverySafety.lean)

The handoff compares each learner's support at that learner's own rank. For
unequal ranks, either descend the higher vote's certificate chain to the lower
rank, or apply the conflict bound at the learner with the smaller threshold.
For cascade from a small-budget source to a large-budget target, a conflicting
vote at or above the observed source rank enables a trigger anchored at the
**source**. Otherwise the observed source vote outranks that conflict, and the
live target can ascend through its own ranks. No assumption orders budgets
along correlation edges.
[Progress proof](../ModalDistribution/LowerBound/HeterogeneousPooledLiveness.lean)

`HeterogeneousRecovery.Concrete.Crossed.paired_witnesses k` exhibits a single
correct protocol on a nonempty topology with two learners correlated at every
observer: budgets `1` and `k+2` admit depths `4` and `k+5`, for every value.
For every positive scalar budget, the fuse topology forces `B+3`; hence a
universal bound depending only on the learner's own budget cannot be smaller.
[Matching lower bound](../ModalDistribution/LowerBound/LocalFuseGap.lean)

The zero-budget boundary is different: the universal bound is four, not
`B(a)+3=3`, because the three-acceptor lower bound rules out depth three for
both values and the required crossing quorums. This is a worst-topology bound;
Question 6 gives a topology with a smaller optimum. Sharpness here concerns
a bound depending on `B(a)` alone over the topology class, not each prescribed
heterogeneous budget vector or every learner of the crossed example.
[Mixed-budget example](../ModalDistribution/LowerBound/HeterogeneousRecoveryCrossed.lean)
· [Detailed argument](heterogeneous-recovery.md)

### 3. Infinite value types

**Yes. The combined theorem quantifies over an arbitrary value type.** The
finite parameter is the protected learner set `Λ`, not a list covering all
proposable values. Local rules use the finite row
`{b ∈ Λ | κ(p,h,a,b)}` for a protected anchor `a ∈ Λ`; an unprotected anchor
has the empty projected row. Its code distinguishes every supported class tag from
all other tags. The internal correlation projection preserves coherence and
cannot increase any learner's row-change depth. The actual model, environment,
correlation and communication theory in the theorem remain the original ones.
[Projection](../ModalDistribution/LowerBound/PooledRecoveryProjection.lean)
· [Original-environment correctness](../ModalDistribution/LowerBound/HeterogeneousPooledCorrectness.lean)

Completion enumerates values proposed in the finite starting history. Normal
votes trace to proposals; handoff candidates trace to normal votes; recovery
echoes trace to candidates; ready relays trace to a recovery echo. An enabled
fast action at a live participant has an echo witness and hence proposal
provenance. These are proved, rather than assumed. Since the extension adds no
proposal, it needs only finitely many actor/action pairs: finite participants,
protected learners, class tags and rank ceiling, together with those finitely
many proposed values. A measured execution may propose any `v : V`, including a
value outside `Λ`.
[Provenance](../ModalDistribution/LowerBound/HeterogeneousPooledProvenance.lean)
· [Finite hiding construction](../ModalDistribution/LowerBound/HeterogeneousPooledCompletion.lean)

### 4. Retaining the fast path

**Yes, in the same combined protocol.** For a protected learner `a ∈ Λ`, its
`DeliverFast(a,v)` permission is exactly the original `seqEchoes(v)` test.
Terminal saturation implies the original historical fast-delivery obligation
for protected learners. Under the same original
`seqQuorum(a)` premise, a fast value agrees with both fast and slow deliveries
for finally correlated learners, and propagates to every live participant for
any protected correlated learner with a live quorum. All-live, unique-value
fast termination also follows from the original `ThyLive` Knowledge schemes.
[Fast proofs](../ModalDistribution/LowerBound/HeterogeneousPooledFast.lean)
· [Contracts on the original model](../ModalDistribution/LowerBound/HeterogeneousPooledFastContracts.lean)

The safety argument does not add ranks. Sequential-echo unanimity fixes every
normal vote value in the relevant final row. Hence no conflicting pair can
trigger recovery in that row. A recovery decision therefore cannot conflict
with the fast decision; a normal decision agrees through its supporting votes.
The slow witness and hiding construction are proved with fast actions enabled.
The original finite construction's `Concrete.no_fast` remains a fact about that
older construction, not a limitation of its replacement. `allLive_both` also
exhibits genuine fast events and the measured slow event in one fair execution.
[Nonvacuity](../ModalDistribution/LowerBound/HeterogeneousPooledAllLive.lean)

### 5. Worst-topology optimality and the optimum of one topology

The `B+3` headline uses **worst-topology optimality at a fixed positive budget**.
The upper bound holds throughout the invariant stable class and a fuse topology
forces that bound. It is not a claim that every topology needs that depth.
A compulsory sequential signer can give a smaller optimum: on the star with
minimal quorums `{0,1}` and `{0,2}`, the value-symmetric protocol below achieves
**two**, simultaneously for all values, quorums and designated deliverers.
`AfterProposal` itself excludes depth below two. This already refutes instance
optimality at any positive advertised budget, including in the exposure class.
[Exact star optimum](../ModalDistribution/LowerBound/ZeroBudgetStar.lean)

The stronger exposure-based example has `a ~ b` exactly when `a=b` or
participant `1` is sequential. The same star has exact original environment
equality at budget one and the original stability hypotheses. A hidden fork
of participant `1` produces exactly one actual change in every row while a
proper-quorum honest decision still has depth two and the fast echo test is
unavailable at every possible view. `Star.Exposure.exact_change` proves the
witness; `Star.Exposure.optimum_two` proves that the minimax criterion below
equals two for **all** eligible targets of this fixed instance.
[Exposure example and evaluated optimum](../ModalDistribution/LowerBound/TopologyDepthExposure.lean)

For a fixed topology and correlation, define the instance objective before
optimizing. Here one protocol is chosen before all targets `(a,v,Q,q)`, and a
target permits the proposal author to be chosen from `Q\{q}`. Each target must
have the same single-proposal, exact-live-set, honest-cone and `AfterProposal`
properties as above. Minimize the **maximum good-case depth over targets**.
This differs from optimizing an individual preferred value or from prescribing
the proposal author. `GoodCase` does not fix the proposal author in its result.
The star's depth-two assertion uses that convention.

There is now an exact characterization in terms of finite histories of the
fixed instance. For a candidate depth `n`, choose a table giving a finite
history for each target and each legal ordinary or hiding-completion request.
Generate permissible non-null tuples by the *least* inductive closure of these
replies and free proposals. Accept the table precisely when:

1. every admissible finite history assembled from generated tuples has Agreement;
2. every target reply is admissible, satisfies the original `ThyLive` and both
   termination implications, and has the required geometry and depth at most `n`;
3. every legal completion request on such a prefix has a reply preserving the
   original environment, required live set and extension restriction, satisfying
   the original `ThyLive` and both termination implications.

No protocol or unknown permission/fairness predicate is quantified in this
criterion. `Synthesis.iff_protocol` proves both directions: every accepted table
constructs a correct hiding-completable abstract protocol, and every such
protocol supplies an accepted table. Consequently, for the finite positive-
budget exposure class, the exact answer is

\[
D^*(T,\kappa,B)=
\min\{n\in\{0,\ldots,B+3\}:\text{the finite-history reply test passes at }n\}.
\]

`Synthesis.optimum_of_exposure` proves that the set is nonempty, that a single
protocol attains its minimum, and that no competing protocol has a smaller
uniform target bound. If at least one target exists, the minimum is at least
two. An empty target family has minimum zero. This is a semantic synthesis
characterization, not a closed-form quorum-graph invariant or a terminating
decision algorithm: each candidate requires a table over unbounded finite
histories. Its comparison class is the original abstract slow-correctness
interface; adding mandatory fast guarantees or fixing the source changes that
optimization problem. The construction theorem itself already provides the
fast guarantees.
[Exact criterion and minimum](../ModalDistribution/LowerBound/TopologyDepthSynthesis.lean)
· [Proof and optimization conventions](topology-depth.md)

### 6. Zero budget and value symmetry

**Four is a sharp worst-topology bound, not the optimum on every topology.**
On three acceptors with all two-member quorums, constant total correlation and
two values, `Local.ThreeAcceptors.tight` rules out simultaneously achieving
depth below four on the two crossing quorum/value targets. It does not say that
every individual value has depth at least four. The earlier asymmetric depth-
three construction is consistent with that statement.
[Three-acceptor theorem](../ModalDistribution/LowerBound/LocalThreeAcceptors.lean)

The exact instance criterion also covers every finite nonempty zero-budget
instance satisfying the original generic stability and null invariance. The
original local protocol supplies depth-four good cases on every eligible
quorum. Therefore a nonvacuous instance optimum is one of `2`, `3`, or `4`,
selected exactly by the finite-history reply criterion. `Synthesis.Zero.optimum`
proves that statement, and `tri_optimum_four` evaluates the criterion to four
for the full two-out-of-three target family with two distinct values. No claim
that some topology has minimum exactly three is required to establish a
value-symmetric depth-three witness.
[Zero-budget optimum and exact Tri evaluation](../ModalDistribution/LowerBound/TopologyDepthZero.lean)

On the different three-participant star with constant total correlation, every
quorum requires participant `0`, and `EnvOK` is equivalent to that participant
being sequential. The new protocol uses its first proposal, or a delivery it has issued, to certify a value. Later
proposals remain free and do not become competing initial certificates. The
compulsory signer is live whenever any quorum is live, which supports both
termination properties and hiding completion. The protocol distinguishes a
participant but **no value**. `Permutation.star` proves equivariance of
executions, environments and fairness under every permutation of application
values with learner identifiers fixed. `Star.exact` achieves depth two;
`Star.at_depth` gives every exact depth `n ≥ 2`, so it also supplies the requested
value-symmetric depth-three executions. These witnesses use the external slow
symbol; the original fast echo guard fails at every possible view.
[Protocol and completion](../ModalDistribution/LowerBound/TopologyDepth.lean)
· [Exact depths](../ModalDistribution/LowerBound/ZeroBudgetStar.lean)
· [Formal value symmetry](../ModalDistribution/LowerBound/TopologyDepthSymmetry.lean)

## 0. About this document

This document resolves the original questions and the six follow-up questions
above, records counterexamples to earlier proposed claims, and states the exact
scope of each result. The original finite uniform-budget construction in
Section 11.7 is retained as the base construction; the combined theorem above
supersedes its restrictions on values, budgets and fast delivery.
The resolution record is dated **2026-12-03**. Sections 2–4 give the framework;
Sections 5–9 state the bounds and their hypotheses; Sections 10–11 explain the
counterexamples and constructions; Section 12 gives the verification commands.

**Verification levels are explicit.** A named Lean theorem is kernel-checked.
The finite Python certificates are executable checks, not Lean theorems.
The full protocol constructions, completion proofs, correctness theorems, and
exact-depth witnesses are indexed in [`verification.md`](verification.md).
The driver candidate has a kernel-checked obstruction to fair completion. Paths
starting with `LowerBound/`, `Examples/`, `Core/`, or `Logic/` are relative to
`ModalDistribution/`.

| Issue | Result | Evidence |
|---|---|---|
| Correctness of models of the original HBB4 rules | Agreement and both termination theorems remain valid | `ThyHBB4C.VM` |
| Budgeted slow-delivery depth | At least `B(l) + 4`, assuming only the backward rules | `BudgetDepth.slow_delivery_depth` |
| Exact budgeted witness on the fuse topology | Exact depth `B + 4` for every `B ≥ 1`, with an honest `Q`-only cone and `AfterProposal` | `BudgetDepth.Rounds.finite_exact_witness` |
| Original HBB4 fair completion | **False** already at three participants, four values, two fuses, and budget one; also false for all larger budgets on that same topology | `CompletionCounterexample.not_completion`, `not_completion_of_budget` |
| Finite nonvacuity of the general lower bound | Established by a different, explicitly repaired fairness theory | `HBB4.Stable.finiteProtocol_correct` |
| Fair witness with a live quorum for the repaired theory | Exact depth `B + 4`, with exactly `Q` live, for `B ≥ 1` | `HBB4.Stable.finite_live_exact_witness` |
| Original voting obligations asked only at each participant's own last tuple | Implied by the original forward rules; Agreement and both termination theorems hold; fair completion holds on every finite fuse topology; a fair execution with exactly `Q` live attains `B + 4` | `HBB4.Local.ForwardRules.of_original`, `Local.livenessOne`, `Local.livenessTwo`, `Local.Construction.completion`, `Local.finiteProtocol_correct`, `Local.finite_live_exact_witness` |
| Is the depth of the last-tuple rules optimal? | **Yes when no row changes** (`MaxDepth(L) = 0`), on the three-acceptor class and for two values: no protocol with Agreement, self-cascade for `L` and hiding completion delivers two different values through the two side quorums both below depth 4, and the rules deliver at exactly 4. **No on the finite stable exposure-based class** with budget `B ≥ 1`: the rules need `B + 4`, while frozen-row recovery is correct with hiding completion and attains `B + 3` on every nonsingleton quorum. The label-sensitive matching clock separately forces `B + 4` | `Local.ThreeAcceptors.lower_bound`, `exact`, `tight`, `maxDepth_zero`; `Local.fuse_gap`; `FrozenRecovery.Concrete.protocol_correct`, `goodCase`; `Local.MatchingClock.lower_bound` |
| Hiding completion for those last-tuple obligations | **Yes**, for finitely many participants and learners and any number of proposable values, on every topology whose environment rules survive rule-respecting extensions that expose nobody new and whose correlation ignores null observations: all fuse topologies, and all topologies with constant total correlation. **No** on the threshold clock with threshold above `B + 4` | `Local.Hiding.hidingCompletion`, `fuse_hidingCompletion`, `finiteProtocol_hidingCompletion`, `top_hidingCompletion`, `Local.Hiding.Clock.not_hidingCompletion` |
| General fuse lower bound | `B + 3` after a proposal, for `B ≥ 1` | `fuse_depth_lower_bound_proposal` |
| Question A under the literal abstract `Protocol` definition | **Yes:** `B + 3` is attained by a correct protocol with unconditional finite completion and exactly `Q` live | `HBB4.Early.finite_depth_tight` |
| Question A with the original `ThyLive` communication schemes and `HidingCompletion` | **Yes:** a separate protocol with exact own-vote permission and one recovery rank attains `B + 3` | `HBB4.OwnVoteRecovery.finite_depth_tight`, `finiteProtocol_hidingCompletion` |
| Question B with globally causal correlation, finite sorts, and the original abstract interface | **No:** every such admissible topology has a correct protocol with a fair exact `B + 3` witness for every nonsingleton quorum and value | `EncodedCausal.Witness.exists_protocol`; see [`global-causal-early-delivery.md`](global-causal-early-delivery.md) |
| Question B with globally causal correlation and the additional `HidingCompletion` property | **Yes, for any prescribed depth `N ≥ 3` when `B ≥ 1`:** four participants and two learners suffice, with correlation depth at most one | `HidingClockExclusion.Finite.delivery_depth`, `PaddedEcho.Clock.attainable` |
| Original HBB4 on the clock topology at `N = B + 4` | Original historical forward rules have hiding completion and attain the bound | `HBB4.Clock.correct`, `hiding_completion`, `fair_exact` |
| Question B if global causal monotonicity is omitted and only admissible models must be coherent | **Yes, for any prescribed depth:** correlation can exclude shallow deliveries through `EnvOK` | `EnvironmentFilter.protocol_delivery_depth`, `PaddedEcho.Filter.correct`, `fair_exact` |
| Certificate safety at one rank below the vote threshold | Conflicting rank-`r` certificates force `r + 2` row changes | `CertificateSafety.conflict_certificates_strict_depth` |
| The proposed reduced-rank “hub follows” protocol | Cascade Termination fails with three fuses | Fixed 38-world certificate in `audits/hub_follows/` |
| Original HBB4 hiding completion on the zero-budget three-acceptor topology | Holds for finite sorts and the faithful vocabulary specified in the proof | `HBB4.ZeroBudget.CompletionConstruction.triProtocol_correct`, `triProtocol_hiding` |
| A single depth-three delivery on that zero-budget topology | Possible even with `HidingCompletion`; the protocol treats one value specially | `Asymmetric.protocol_correct`, `protocol_hiding`, `fair_depth_three` |
| The requested one-fuse `B = 0` witness with `AfterProposal` | Impossible at **every** depth, because `Q` is a singleton | `BudgetDepth.no_afterProposal_one_fuse` |

The original completion premise must not be used as an unproved but plausible
assumption: it has a finite counterexample. The revised fairness theory is a
separate definition; no original axiom was silently weakened. The exact fuse
bound is now `B + 3`, including a kernel-checked protocol with the original
communication axioms and hiding completion. The finite all-topology question
is answered separately under the original abstract interface. Its general
construction uses stronger dissemination and additional recovery environments;
its measured witness need not itself satisfy `Coherent ∧ DepthLE B`.
Sections 9.3 and 11.3 explain why those qualifications match the original
formal quantifiers and must not be omitted. Adding the proposed hiding closure
changes the answer: a globally coherent, depth-one correlation function can
force any chosen delivery depth. This answers the strengthened question, but
refutes the original inference that a positive answer alone establishes a
universal `B + 4` optimum.

## 1. The problem in brief

HBB4 delivers along a causal chain: a proposal, an echo, a vote at each rank
`0,…,B`, and a slow delivery. The parameter `B` bounds changes in a learner's
correlation row. An event with empty strict causal past has depth one.

For the finite fuse topology with `D = B + 1` and `B ≥ 1`, the proved comparison
is now:

| Protocol class or rules | Honest `Q`-only delivery after a proposal |
|---|---|
| Every correct abstract `Protocol` covering the fuse environment | Depth at least `B + 3` |
| `HBB4.Early.finiteProtocol B`, with observation of every actual non-null tuple | Exact depth `B + 3` is attained; kernel-checked full construction |
| The own-vote recovery protocol, with `ThyLive` and hiding completion | Exact depth `B + 3` is attained; kernel-checked protocol and hiding completion |
| Original budgeted HBB4 slow-delivery backward rules | Depth at least `B + 4`, attained |
| `HBB4.Stable.finiteProtocol B`, with revised retrospective voting guards | A fair execution with `Q` live attains `B + 4` |
| `HBB4.Local.finiteProtocol B`, original voting guards asked at the participant's last tuple | Slow-delivery depth at least `B + 4`; a fair execution with `Q` live attains `B + 4` |

The early protocol reads a rank-`B` vote as its abstract delivery. Such votes
already agree by the rank-conflict theorem. Its additional dissemination
requirement supplies the observation needed for Cascade Termination even when
the voter is silent. This is permitted by `Protocol`, whose fairness fields
specify minimum requirements without excluding stronger ones.

A separate construction answers the version without this stronger network
requirement. It delivers from rank `B−1` certificates, uses exact compatibility
with the participant's own votes, and permits one additional recovery rank.
The complete proof, including hiding completion, is in
[`own-vote-recovery.md`](own-vote-recovery.md). Its full protocol, correctness,
completion, and exact witness are checked in `OwnVoteRecovery.lean` and
`OwnVoteWitness.lean`.
The original forward-rule completion problem is separately resolved by the
finite counterexample in Section 11.1.

For other finite topologies, Section 11.3 gives a complete general construction
under globally causally monotone correlation. It covers every standard
budget-`B` environment and has a fair exact `B + 3` witness. It uses the
abstract definition's permission to accept additional environments and impose
full observation. Thus it answers the original universal `Protocol` question;
it does not assert the same result after requiring the measured execution
itself to be standard. With the additional hiding-completion property,
[`hiding-clock-bound.md`](hiding-clock-bound.md) instead gives a finite topology
and globally coherent correlation that force any prescribed threshold `N`.
Its attaining witness is standard and has realized correlation depth zero.

## 2. Background: reliable broadcast with heterogeneous trust

### 2.1 Reliable broadcast and Bracha's protocol

In reliable broadcast a designated proposer wants to get a value to everyone,
over an asynchronous network, while some participants are faulty. Participants
*deliver* values. Informally one wants three things: participants that follow
the protocol never deliver different values; if the proposer behaves, everyone
honest delivers its value; and if an honest participant delivers, all honest
participants do, even when the proposer misbehaved. The repository's stronger
Cascade premise is distinguished in Sections 2.5 and 10.4.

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

### 2.2 The fault model: the only fault is equivocation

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

### 2.3 Heterogeneous trust: learners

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

### 2.4 Correlation: which learners have to agree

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
equivocate. The general result and hiding-clock construction in Section 11.3
also allow dependence on the observer and the literal event history. Global
causal monotonicity constrains actual predecessor histories; it does not
require monotonicity under every inclusion of finite histories.

### 2.5 The three correctness properties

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

### 2.6 The HBB family

The paper ("Heterogeneous trust in reliable broadcast via modal logic and
history structures") presents three heterogeneous versions of Bracha's
protocol, HBB1 to HBB3. HBB3 is the one that uses `⋈`. It is safe only under an
extra assumption on quorums (`3twined`: any three quorums, of any three
learners, have a common member).

HBB4 is developed in this repository and is the protocol studied here. It drops
`3twined`. In its place, votes carry a *rank* `0, 1, 2, …`, and a learner
delivers from a quorum of votes at a *decision rank*. The decision rank has to
be at least the number of times the set of learners correlated with it can
change along a causal chain. Section 4 gives the rules.

## 3. The framework: how executions and protocols are represented

The framework comes from the paper and is formalised in `Core/` and `Logic/`.
It has no messages, no channels, no global clock and no transition system. An
execution is a single finite object, and a protocol is a set of axioms about
such objects. This section explains both, because the shape of the lower-bound
argument is dictated by them.

### 3.1 Histories: the time of an event is its causal past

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
histories. Transitivity is the full-information assumption of Section 2.2: if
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

### 3.2 Depth and sequentiality

The **height** of a prehistory is `1` plus the largest height of the times of
its members, and `1` if it is empty. The **depth** of an event tuple is the
height of its time (`worldDepth`, `LowerBound/Basic.lean`). So an event with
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

### 3.3 Models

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

### 3.4 The logic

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

### 3.5 A protocol is a theory, and a run is a model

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

### 3.6 Liveness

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

### 3.7 Points that tend to surprise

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

## 4. HBB4

The reference version is the theory `ThyHBB4C` (`Examples/ThyHBB4C/Axioms.lean`;
presented in the style of the paper in `docs/hbb4c.tex`). Section 4.5 says how
the other versions in the repository relate to it.

### 4.1 Vocabulary and the idea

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

### 4.2 The rules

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
| `Depth` | `maxDepth(l) ≤ B(l)` (Section 4.3) |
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
this mismatch can make fair completion impossible. Section 11.1 gives the
ten-world prefix and the contradiction.

Two asymmetries are deliberate. `Vote0?` *permits* a transfer from a vote at
any rank, while `Vote0V!` *obliges* one only from a decision-rank vote.
And the ranks `n`, `m` are natural numbers outside the logic's value sort, so
in Lean the rules are stated as semantic schemata over worlds, not as members of
a set of formulas.

### 4.3 Rows, `maxDepth`, and why there are ranks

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

### 4.4 What is proved about HBB4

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

### 4.5 The versions in the repository

| Theory | What it is |
|---|---|
| `ThyHBB1`, `ThyHBB2`, `ThyHBB3` | The paper's three protocols. Not used here. |
| `ThyHBB4` | The *specification* variant. The decision rank is `maxDepth(l)` itself, a property of the completed run that no participant can know. There is one delivery event, and the fast path is a disjunct of its backward rule. The exact-depth results of Section 6 are about this theory. |
| `ThyHBB4B` | A budgeted copy of `ThyHBB4`, superseded by `ThyHBB4C`. Unused. |
| `ThyHBB4C` | The reference version described above: static budget, grouped rules, two delivery events. |
| `ThyAgreement` | No event rules at all; the three correctness properties are taken as axioms. Used only in Section 7. |

In `ThyHBB4C` the three groups of rules were made separate structures on
purpose. Section 8 defines an abstract notion of protocol with three
components, and the three groups are those components.

## 5. The depth question, precisely

### 5.1 The deliveries being measured

Fix a learner `L` and one of its quorums `Q`. Let `d` be an event that delivers
some value for `L`. Its **cone** is `d` together with its causal past (`cone`,
`LowerBound/Basic.lean`). Three conditions on `d` describe the good case.

`d` is **`Q`-only** (`UsesOnly Q d`) when every event in its cone is by a member
of `Q`. The quorum has heard from nobody else.

`d` has an **honest cone** (`HonestCone d`) when every participant is sequential
in the cone. Nothing is assumed about what happens outside the cone; members of
`Q` may equivocate elsewhere in the execution.

`d` comes **after a proposal** (`AfterProposal σ d`) when every event of the
delivering participant in the cone, including `d`, has a proposal strictly in
its past. The deliverer does not act before it has heard a proposal.

The quantity of interest is the least possible depth of such a `d`.

### 5.2 Why these conditions

Without them there are shortcuts that say nothing about the cost of safety.

The fast path delivers at depth `3` (proposal, echo, delivery). But it needs an
echo from *every* participant not seen to equivocate. If some participant is
outside `Q`, then in a `Q`-only cone that participant has no events, is
trivially sequential there, and has echoed nothing, so the fast path is closed
(`no_fast_path_of_usesOnly`, for `ThyHBB4`). The `Q`-only condition is how the
question isolates what a single quorum can do alone.

The honesty condition cannot be dropped either; Section 8.4 ends with the
reason.

### 5.3 What a budget means for an arbitrary protocol

For HBB4 the budget is a parameter of the rules. For an arbitrary protocol we
say it has budget `B` when it promises its correctness properties in every
environment in which `⋈seq` holds, `⋈` is coherent (symmetric, transitive,
persistent along a participant's own past, causally monotone), and
`maxDepth(l) ≤ B` for all `l`. In Lean these three conditions on a model are
`EnvOK`, `Coherent` and `DepthLE` (`LowerBound/Basic.lean`). The lower bound
needs the promise on one topology only.

This is a **one-way coverage condition**: on the fixed topology and correlation,
`EnvOK ∧ Coherent ∧ DepthLE B → Proto.env`. The theorem separately requires
`Proto.env → EnvOK`; it does not require `Proto.env → Coherent ∧ DepthLE B`.
Its conclusion bounds deliveries in every `executionsOn T κ` model, meaning
an execution satisfying `Proto.env` on those interpretations. It does not add
a separate standard-environment premise to the measured model. This distinction
is used explicitly in the general construction of Section 11.3.

### 5.4 The current answer

For every `B ≥ 1`, the finite topology with `B + 1` fuses forces every correct
abstract protocol covering that environment to give an honest `Q`-only delivery
after a proposal depth at least `B + 3`. The class is nonempty, and the bound
is attained: `HBB4.Early.finite_depth_tight` proves correctness, the lower
bound, and a fair exact-depth witness with `Q` live. The separate complete
kernel-checked construction in `OwnVoteWitness.lean` attains the same depth using the
original communication axioms and hiding completion.

Budgeted HBB4's own backward rules require slow-delivery depth at least
`B + 4`, and that bound is also attained. Thus its explicit slow-delivery event
costs one more level than the optimum on this topology under the literal
abstract fairness interface. Section 9 states the limits of this comparison.

## 6. The upper bound: HBB4 needs `maxDepth + 4`, and attains it

These results are about the specification variant `ThyHBB4`, whose decision
rank is `maxDepth(l)`.

The chain of Section 4.3 is formalised in `LowerBound/Depth.lean`:
`echo_depth` (an echo has depth at least `2`), `vote_depth` (a rank-`n` vote has
depth at least `n + 3`), and

> `delivery_depth_of_usesOnly`: in every model of the HBB4 rules, if some
> participant lies outside `Q`, then a `Q`-only delivery for `l` has depth at
> least `maxDepth(l) + 4`.

The side condition closes the fast path, as explained in Section 5.2.

The bound is attained. `hbb4_depth_lower_bound` in `LowerBound/HBB4.lean`
exhibits, for every `D`, a causally monotone model of HBB4 in which
`maxDepth(L) = D` and `Q` delivers at depth exactly `D + 4`.

**The witness topology** (`LowerBound/Witness.lean`). Participants are the
natural numbers. Participant `0` is the only live one and `Q = {0}`. Learner `l`
has as quorums the sets containing both `0` and `l`, so participant `0` is in
every quorum. Learners `a, b ≤ D` are correlated when participants `a` and `b`
are both sequential in the view, and every learner is correlated with itself.
Participants `1, …, D` each make two incomparable proposals. Participant `0`
proposes, echoes, votes at ranks `0, …, D`, and delivers, seeing only its own
past; this is the delivery at depth `D + 4`. It then observes the `D`
equivocations one at a time. Each observation removes one learner from the row
of `L`, which is what makes `maxDepth(L) = D`.

For budgeted `ThyHBB4C`, `LowerBound/BudgetDepth.lean` now proves the complete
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

The qualification `B ≥ 1` is necessary for this witness shape. At `B = 0`,
the main quorum has one participant. Any proposal ancestor in a `Q`-only cone
is then by the deliverer; `AfterProposal` would require a still earlier proposal
ancestor of that world. Minimality in the finite history gives a contradiction.
`BudgetDepth.no_afterProposal_one_fuse` proves this at every depth, independently
of the HBB4 rules.

## 7. Why a theory of single executions cannot give a lower bound

Given Section 3.5, the natural way to say "every correct protocol" is "every
theory whose models satisfy the three correctness properties", or more simply:
take the correctness properties themselves as the axioms and prove the bound
from them. `ThyAgreement` (`Examples/ThyAgreement/`) does this. It keeps
`ThyLive` and the environment rules, takes Agreement, Happy Termination and
Cascade Termination as axioms, and has no event rules. Every model of HBB4 with
causal or vote monotonicity is a model of it (`FromHBB4.lean`).

The bound fails for it. On the witness topology of Section 6 there is a model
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

## 8. The general lower bound

### 8.1 What a protocol is

`LowerBound/Statement.lean` defines a `Protocol` over a fixed vocabulary. The
vocabulary names the symbols for `Propose`, `Deliver`, `live` and `⋈`; the
protocol may use any other events it likes. A protocol specifies a set of executions, an environment predicate on models,
and a fairness predicate on models, together with the five properties below.

These are the three groups of rules of Section 3.5, with the logic stripped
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
live. Section 3.6 distinguishes this property from the other `ThyLive`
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
satisfying `env` that is fair. The statements are those of Section 2.5
(`Protocol.Agreement`, `Protocol.LivenessOne`, `Protocol.LivenessTwo`).

Together the five properties give the adversary three moves: graft pieces of
executions together, inject a proposal, and choose who stays alive and let the
run finish. The lower bound uses nothing else.

### 8.2 The theorems

Both are in `LowerBound/Theorem.lean`, and both are stated on one particular
topology, the *fuse topology* of Section 8.3. It is determined by parameters
`π : Params S P`: a number `D`, a hub and `D` fuses, and `D + 2` learners, all
distinct. Let `D ≥ 2`. Assume that the protocol's `env` holds in every model
**on that topology** satisfying `EnvOK`, `Coherent` and `DepthLE (D − 1)` (the
protocol has budget `D − 1` there, in the sense of Section 5.3), and that `env`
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
Section 8.6 explains why.

The hypothesis on `env` is local to the fuse topology. Nothing is asked about
the protocol on other topologies or correlation functions. This makes the
hypothesis weaker and the theorem stronger. The unconditional repaired and
early-delivery instances satisfy exactly this local coverage requirement
(Section 8.5).

The protocol's notion of fairness is left abstract, apart from the two
consequences listed in Section 8.1.

The theorems bound whatever deliveries of the given kind exist. They have
content because protocols do deliver on the fuse topology: HBB4 does so at
depth `D + 3`. `BudgetDepth.Rounds.finite_exact_witness` now proves that
construction, and `Stable.finite_live_exact_witness` puts the same measured
delivery in a fair execution with `Q` live.

### 8.3 The fuse topology

The topology and correlation function are built in `LowerBound/Topology.lean`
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

### 8.4 The argument

Suppose an execution on the fuse topology contains a `Q`-only delivery `d` of a
value `v` for `L` with an honest cone, and let `X` be its cone. Choose a value
`v₁ ≠ v`. The adversary builds executions `E₁, E₂, …` in stages
(`LowerBound/Proof.lean`).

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
it. So the schedule (`LowerBound/Schedule.lean`) is: `Y₁` is empty, and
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

### 8.5 The original conditional instance and the repaired instance

`LowerBound/HBB4Protocol.lean` defines `hbb4Protocol` from the original
`ThyHBB4C` backward rules, environment rules, and forward rules, with the
abstract `Deliver` read as `DeliverSlow`. Locality, free proposals, the two
fairness projections, and conditional correctness are proved there. Its extra
parameter is `Completion σ T κ`.

That parameter is false on the finite two-fuse environment exhibited in
`CompletionAnalysis.lean`. The conditional theorem remains a valid implication,
but this environment cannot instantiate it. Finiteness and the bound
`maxDepth ≤ D − 1` do not fix the historical-guard problem.

`LowerBound/StableFairness.lean` defines a separate repair. Voting obligations
retain their actual observation or certificate trigger, but test `UoO` at the
final world. Transfers also test final correlation, replacing the historical
`⇕` condition. Echo and delivery obligations, backward rules, and environment
rules retain their original meaning. The definition is retrospective; no
online scheduling theorem is asserted for it.

`StableCompletion.lean` and `StableSaturation.lean` prove finite completion for
the canonical vocabulary on finite fuse topologies. The resulting
`HBB4.Stable.finiteProtocol B` is an unconditional `Protocol`, and
`finiteProtocol_correct` proves its three correctness properties.
`finiteProtocol_covers` verifies the environment hypothesis of the universal
lower bound. Thus `finiteProtocol_depth_bound_proposal` applies that bound
without leaving a completion premise to discharge.

### 8.6 Nonvacuity: both earlier problems are accounted for

The first lower-bound statement assumed infinitely many distinct learners.
That made its protocol class empty: complete a single proposal fairly with the
hub live; Happy Termination requires the hub to deliver for infinitely many
learners having quorum `{c}`, impossible in a finite history.
`correct_impossible` and `HBB4.completion_impossible` in `Vacuity.lean` prove
the obstruction.

The current `Params` asks for only `D + 1` distinct participants and `D + 2`
distinct values/learners. The environment-coverage hypothesis is restricted to
the chosen fuse topology. These changes remove the infinite-learner
contradiction, but did not prove finite nonvacuity. The new finite counterexample
shows why the original HBB4 completion premise still fails.

Finite nonvacuity is now proved directly by
`HBB4.Stable.finiteProtocol_correct`, for every budget, on
`Fin (B + 2)` participants and `Fin (B + 3)` values. For `B ≥ 1`,
`Stable.finite_live_exact_witness` also gives a fair execution with a live main
quorum and a measured delivery at `B + 4`. The lower-bound class is therefore
inhabited, and its measured executions exist. This does not depend on assuming
completion for the original forward rules.

A second unconditional instance, `HBB4.Early.finiteProtocol`, attains the
lower bound itself, under the stronger dissemination condition stated next.

## 9. The depth comparison and its exact scope

### 9.1 Question A under the existing abstract definition: yes

For every `B ≥ 1`, `HBB4.Early.finite_depth_tight` proves that a correct
protocol on the finite `B + 1`-fuse topology attains depth `B + 3`, with an
honest `Q`-only delivery cone satisfying `AfterProposal`, in a fair execution
with exactly `Q` live. Its environment covers all models required by the
universal fuse lower bound. Consequently **`B + 3` is the exact fuse bound
under the literal `Protocol` definition**.

The construction in `LowerBound/EarlyDeliveryProtocol.lean` is precise:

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

### 9.2 Question A with the original communication axioms and hiding completion: yes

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
certificates. Fast delivery is not part of this new protocol.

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

### 9.3 Question B: the answer depends on hiding completion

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

The additional `HidingCompletion` property proposed in the original Section
11.3 changes the answer. For every `B ≥ 1` and `N ≥ 3`, the construction in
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
addition to hiding completion. Question A's original network restriction is answered independently
by Section 9.2. The original claim that the `Tri` example alone ruled out all
`B + 4` lower bounds at budget zero was too broad; the general construction,
with its explicit hypotheses, is the needed argument.

### 9.4 Why the existing fuse schedule stops at `B + 3`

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
three-acceptor problem in Section 10.1 has non-singleton quorums and must be
analyzed independently.

## 10. Counterexamples and limits of the previous strategies

### 10.1 Hiding completion and the three-acceptor topology

`Protocol.HidingCompletion` in `LowerBound/OneRound.lean` lets the adversary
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

### 10.2 Combining the two arguments

The hope was a topology with both fuses and a two-out-of-three core on which
the costs add, giving `B + 4`. It did not work, and the obstruction was the
same each time.

The two arguments treat a participant shared between two quorums in opposite
ways. The three-acceptor argument *drops* the shared acceptor's events from one
side, which is possible only for events the re-delivering quorum has not seen.
After a second round every quorum member has seen every other member's
first-round event, so nothing can be dropped. The fuse argument *exposes* the
shared participant instead, and pays one row change per round for it.

Four designs were tried on paper.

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

### 10.3 The proposed “hub follows” protocol is refuted

The previous random-search evidence is superseded by a fixed finite certificate.
The exact candidate and all 38 worlds are documented in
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

#### The driver candidate cannot supply fair completion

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

### 10.4 Other topologies and the published round bounds

The topology sketches in Section 10.2 do not supply a stronger theorem.
For the literal abstract fairness interface, there is a broader upper-bound
construction: `ExposureProtocol.lean` and `ExposureWitness.lean`, explained in
[`early-delivery-scope.md`](early-delivery-scope.md), prove that every finite topology with participant-independent correlation determined
only by which participants are sequential admits the early-delivery construction.
Every nonsingleton quorum then has a fair honest `Q`-only `AfterProposal`
delivery at depth `B + 3`. Section 11.3 states the hypotheses precisely.
The general globally causal construction in that section removes the
exposure-only hypothesis while admitting additional recovery environments.
The separate hiding-clock result establishes an arbitrary prescribed delay
after adding hiding completion.

The previously cited papers have now been checked beyond their abstracts:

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

## 11. Resolution of the original issue list

### 11.1 Original fair completion is false; finite nonvacuity is proved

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

#### The repaired theory

`HBB4.Stable.ForwardRules` changes exactly the voting guards described in
Section 8.5. An old certificate alone does not impose a vote when its value
fails final `UoO`; transfer additionally needs final correlation. The original
`ForwardRules` and `Completion` definitions remain available and unchanged.
Theorems about the new theory are named under `HBB4.Stable`.

The repaired correctness proofs use the original backward-rule safety theorem.
Under a unique proposal, provenance makes its value final-uncontested. Under
a delivered decision certificate and final correlation, the rank-conflict
bound makes the delivered value final-uncontested-or-outranked. These facts
provide the revised voting guards for Happy and Cascade Termination.

#### A third placement of the guard: the participant's own last tuple

Testing `UoO` at the end of time is sufficient for fair completion but not
necessary. `LowerBound/LocalFairness.lean` states the forward rules with the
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
have the values `↕♢↓Vote_n(l', v')` and `⇕(l' ⋈ l)`. `LowerBound/LocalModal.lean`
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
(Section 8.6). The rules of `LocalFairness.lean` take a set `Λ` of learners:
votes and deliveries are owed only for `l ∈ Λ`, and the two termination theorems
are stated for learners in `Λ` (`CorrectOn`, `localProtocol_correctOn`). With
`Λ = Set.univ` every value is a learner and `CorrectOn` is `Protocol.Correct`
(`correct_of_correctOn_univ`). The values that may be proposed are unrestricted.
The signature itself is not split into two sorts; that would be a change to the
core definitions and to every module built on them.

*Hiding completion.* `LowerBound/LocalHiding.lean` proves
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

*Optimality of the depth.* `LowerBound/LocalThreeAcceptors.lean` settles the case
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
there. The general frozen-row recovery construction in Section 11.7 now
extends the `B + 3` upper bound to all finite stable exposure-based
environments. The matching clock separately forces `B + 4` because its
correlation relation reads delivery depth; it is outside that class.

The following explanation records why the two earlier lower-bound techniques
did not close the gap. It is historical proof analysis; the general positive
result is now the checked construction in Section 11.7. In the
fuse argument the given delivery `d`, with `R` rounds through a quorum `Q`, is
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

Two attempts to build a topology that excludes the faster protocol are recorded
here because they fail for instructive reasons (hand arguments).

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
row changes, and for such a protocol `B + 4` is the old bound `(B + 1) + 3`.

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

The first condition cannot be dropped. On the threshold clock of Section 11.3
with threshold `N > B + 4`, the ordinary run delivers at depth `B + 4`, which
`HidingClockExclusion.Finite.delivery_depth` forbids in any protocol with hiding
completion; `Local.Hiding.Clock.not_hidingCompletion` draws the conclusion. There
the environment rules themselves can be made to fail after a delivery below the
threshold, whatever the protocol does.

#### Finite completion, including the Knowledge schemes

The construction is split into independently checked steps:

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

### 11.2 Faster delivery: both versions of the fuse question are settled

Under the literal abstract interface, `Early.finite_depth_tight` is a complete
Lean result: correctness, finite completion, coverage, and exact fair depth
`B+3`. Its stronger communication requirement is explicit, and
`Early.finiteProtocol_not_hiding_completion` proves its boundary.

Under the original restricted `ThyLive` communication schemes, the separate
protocol in [`own-vote-recovery.md`](own-vote-recovery.md) gives the same depth
with `HidingCompletion`. It uses decision certificates at rank `B−1`, exact
own-vote permission at terminal local views, and one recovery rank. Its full
proof includes local closure, free proposals, both fairness projections,
finite hiding completion, Agreement, both termination properties, and a fair
honest `Q`-only `AfterProposal` witness for every `B ≥ 1`.

The supporting `CertificateSafety` and `OwnCompatibility` results are checked
in Lean. `OwnVoteRecovery.lean` and `OwnVoteWitness.lean` check the complete
second `Protocol`, its hiding completion, correctness, and exact witness.

The deterministic regression in
[`audits/own_compatible/RECOVERY.md`](../audits/own_compatible/RECOVERY.md)
checks the old 38-world trap after 13 permitted recovery actions and four null
worlds. Its 55-world execution satisfies the new local rules and all 1,838
Knowledge obligations; both live actors deliver the previously blocked value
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

### 11.3 Stronger topologies: the abstract and hiding-completion questions

The exact answers are:

| Fixed correlation and protocol hypotheses | Answer to a universal `B + 4` bound |
|---|---|
| Finite sorts, globally causally monotone `κ`, the original `Protocol` interface, and its original environment coverage and measured-execution conditions | **No:** a kernel-checked construction gives a correct protocol with exact `B + 3` good-case deliveries for every nonsingleton quorum and value |
| Globally causally monotone `κ` and the additional `HidingCompletion` property, for `B ≥ 1` | **Yes, for any prescribed threshold `N ≥ 3`:** a four-participant, two-learner construction of correlation depth at most one has a checked universal exclusion and a complete attaining protocol |
| Arbitrary `κ`, with coherence required only on admissible models | **Yes, for any prescribed threshold `N ≥ 3`:** a nonvacuous environment filter excludes every delivery below `N` |

The first two rows retain global causal monotonicity from the existential
theorem in `Theorem.lean`. Their different answers are due to the hiding
closure proposed in the original issue list. The third row uses only the
weaker per-model conditions named in Section 5.3. None of the positive answers
alone establishes a universal communication optimum.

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

#### The earlier exposure-based result retains a stronger environment guarantee

The separate proof in [`early-delivery-scope.md`](early-delivery-scope.md)
assumes `κ(p,h,a,b)=F(Seq(h),a,b)`, independently of `p`. Here full-history
appends preserve the complete sequentiality set, correlation, coherence, and
realized depth. Its fair witness therefore remains standard throughout.
It applies to every finite topology of that form, including static
correlation, and needs no recovery environment. The general construction is
checked in `ExposureProtocol.lean` and `ExposureWitness.lean`; the fuse
instance is checked in `EarlyDeliveryProtocol.lean`.

#### A globally causal arbitrary-depth bound with hiding completion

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

The original Section 11.3 also asked for HBB4 itself to have the proposed
closure. Section 9 of the note proves that for this topology at `N=B+4`,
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

#### Why per-model coherence alone permits an arbitrary delay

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

#### Scope of the answers

The general negative result allows full observation and the original
one-way coverage of standard environments. The hiding-clock construction
answers the added `HidingCompletion` question positively and also keeps every
admissible execution standard. It uses `B ≥ 1`; the original zero-budget
three-acceptor questions are answered separately in Section 11.4.
The original communication requirement on the **fuse** question is already
met by the independent construction in Section 11.2.

### 11.4 Zero budget

The original open items have the following answers at their stated scopes:

| Original item | Resolution |
|---|---|
| Strengthen the `Tri` theorem to forbid one shallow delivery | False under `Protocol` plus `HidingCompletion`; the distinguished-value protocol has a depth-three witness |
| Establish HBB4 hiding completion on `Tri` | `ZeroBudgetCompletion.lean`: checked completion, concrete protocol, correctness, and hiding completion |
| Compare the published good-case bounds | Their honest-deliverer termination premise and their all-participant latency measure differ; Section 10.4 gives the precise source comparison |
| Extend the one-fuse exact witness to `B = 0` | Impossible with `AfterProposal`, by the checked singleton theorem |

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
`LowerBound/AsymmetricProtocol.lean`. The earlier description of it as an
unformalized counterexample was incorrect.

### 11.5 Budgeted depth and exact witnesses

Both requested positive-budget formalization tasks are complete in
`LowerBound/BudgetDepth.lean`: `slow_delivery_depth` proves the lower bound
`B(l) + 4`, and `Rounds.finite_exact_witness` attains `B + 4` on the finite
fuse topology for every `B ≥ 1` with the requested cone properties.
`Stable.finite_live_exact_witness` additionally supplies a fair execution of an
unconditional correct protocol with exactly `Q` live.

The proposed `B = 0` extension had an impossible cone condition, now proved
impossible by `no_afterProposal_one_fuse`. There is no missing zero-budget
witness of that shape to construct.

### 11.6 Voting orders and crossed fuses: resolved

The previous subsection left two tasks: prove a general lower bound on the
five-learner crossed-fuse topology, or construct a faster protocol on it. That
choice was based on a false premise. At budget one this topology does not
admit the required hiding completion for **any** protocol with the original
communication theory and the stated environment coverage. A repaired topology
does admit hiding completion, and frozen-row recovery is faster there.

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

The corrected result is **498 saved counterexamples cover all 390,963 strict
partial orders**: three orders on the two-member quorum and nineteen on each
three-member quorum, hence `3 * 19**4`. This replaces the earlier run-dependent
counterexample count. Each stored trace uses at most seventeen proposal,
echo, or vote events, a strict global cap of one exposed quorum participant,
and the common live-view restriction. `audits/crossed_fuses/check.py`
independently verifies each trace and enumerates its excluded orders using only
Python's standard library. The order problem is unsatisfiable after replaying
all stored traces against the current SAT formula as well.

The checker was repaired in two material respects. Distinct indices cannot
stand for an identical `(participant, event label, strict-past set)` triplet.
The sequential quorum-intersection condition is checked at every represented
actual strict past and live final view, not just at the global final history.
For a canonical Lean realization, predecessor lists use increasing indices
without repetitions. Raw Lean prehistories are list-backed and may distinguish
reordered or repeated list entries; they are not quotients by set equality.
Saved search states now retain complete traces and parameters, and traces are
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

The earlier “no counterexample up to sixteen events” for topology `T_A` remains
only a bounded result. It is not a correctness or completion proof. None of the
SAT queries measures causal delivery depth.

#### Why a voting order also costs depth

Suppose a deciding rank-`r` vote `e` must observe another rank-`r` vote `f`, and
the decision `d` observes `e`. Normal echo/vote prerequisites give

`depth(f) ≥ r + 3`, `depth(e) ≥ r + 4`, `depth(d) ≥ r + 5`.

At `r = B − 1` this is `depth(d) ≥ B + 4`. The proof in
`LowerBound/OrderedCertificateDepth.lean` assumes only the normal echo and vote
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

`LowerBound/CrossedFuseStable.lean` adds two independent, self-only correlated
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

The earlier idea was to retain the old voting obligations and add early
delivery from direct rank-zero votes. A fixed ten-event regression now refutes
that exact change. A `cc1` echo quorum and direct vote quorum for `v` can be
completed by a hidden signer. The live central quorum has split echoes and sees
neither the full source certificate nor a rank-one vote. Its old rank-one-only
transfer obligation does not propagate the new decision. Cascade fails even
with no exposed quorum participant. The identical trace is permitted and has
no such violation when the new delivery permission is disabled.

`tools/fuse_check/test_gen.py` checks both the failure and that control. The new
`--direct-fast` option makes the changed rule explicit. Frozen-row recovery
therefore changes both recovery and transfer obligations; its termination proof
does not infer liveness from certificate safety alone.

### 11.7 The general faster protocol: frozen-row recovery

The complete construction is in `LowerBound/FrozenRecovery*.lean`. Its detailed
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

The old stability premise suffices for every exposure-based correlation.
`EnvironmentTransfer.of_exposure` proves this by an injective relabeling that
preserves exact tuple equality, past-list structure, accessibility and
sequentiality while making the old echo/vote/delivery backward antecedents
false. Exposure-based `κ` is unchanged, so the old rule-dependent stability
theorem applies and its standard-environment conclusion transports back.
The relabeling is an auxiliary proof operation, not a protocol action or a
change of the fixed correlation in the resulting protocol.

This closes the positive-budget gap for the stated finite stable class. The
fuse lower bound supplies `B + 3`; the general construction attains it under
the original communication restriction. Zero budget remains the separate
four-level, two-value theorem. Arbitrary label-sensitive correlations remain
outside this upper-bound theorem, and the checked matching clock refutes that
broader claim rather than leaving it as an assumed generalization.

## 12. Working in the repository

The project is plain Lean 4 without external dependencies or Mathlib. Its
`lean-toolchain` pins `leanprover/lean4:v4.24.0-rc1`.

From the repository root, run:

```sh
lake build
python3 scripts/check-hub-follows.py --fixture audits/hub_follows/counterexample.json
python3 scripts/check-preferred-fast0.py --fixture audits/preferred_fast0/counterexample.json
python3 scripts/check-preferred-fast0.py --fixture audits/preferred_fast0/quorum-counterexample.json
python3 scripts/check-own-compatible.py --fixture audits/own_compatible/recovery.json
python3 audits/crossed_fuses/check.py
python3 audits/crossed_fuses/expand.py
python3 tools/fuse_check/test_gen.py
```

The root module imports the new Lean proof files, including the finite
completion counterexample, both completed protocol constructions, the exact
witnesses, the zero-budget lemmas, the two arbitrary-depth exclusions, and the
former standalone `Vacuity` module.
The Python commands check fixed, complete certificates and regression cases;
they do not run random search. Only `tools/fuse_check/test_gen.py` requires
the optional `python-sat` dependency; the independent crossed-fuse audits use
only the standard library. A successful build checks the Lean protocol records, completion and
correctness proofs, exact witnesses, and guarded axiom audits.
[`verification.md`](verification.md) records the checked commands, proof
boundaries, and the original issue-to-result mapping.

Because there is no Mathlib, some familiar things are missing. There is no
`by_contra`, `push_neg`, `split_ifs` or `linarith`; use
`Classical.byContradiction`, `by_cases` and `omega`. `Set α` is the
repository's own `α → Prop` (`Core/Set.lean`). `ModalDistribution/AxiomAudit.lean`
prints the axioms of the headline theorems under `#guard_msgs`, so the build
fails if one of them comes to depend on anything beyond `propext`,
`Classical.choice` and `Quot.sound`.

Other documents: `README.md` gives an overview of the whole repository;
`LowerBound/PLAN.md` holds working notes on the lower bound, with more detail
on some points and some superseded material; `PAPER_MAPPING.md` relates Lean
names to the paper; `docs/hbb4c.tex` presents `ThyHBB4C` in the paper's style.
`LowerBound/Theorem.lean` has a module comment on the form of the statements.

### 12.1 Names for the same thing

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

### 12.2 Where things are

| File | Contents |
|---|---|
| `Core/Prehistory.lean`, `Core/History.lean`, `Core/Model.lean` | Prehistories, histories, sequentiality, models |
| `Logic/Syntax.lean`, `Logic/Semantics.lean` | Formulas and satisfaction |
| `Examples/ThyLive.lean` | The theory of liveness |
| `Examples/ThyHBB4C/Axioms.lean` | HBB4 with a budget: the three groups of rules |
| `Examples/ThyHBB4C/VM.lean`, `Liveness.lean`, `LivenessTwo.lean`, `Safety.lean` | Its correctness theorems |
| `Examples/ThyHBB4/` | The specification variant |
| `Examples/ThyAgreement/`, `LowerBoundAgreement/` | Section 7: the correctness properties as axioms; the bound fails |
| `LowerBound/Basic.lean` | Depth, `Q`-only deliveries, cones, the environment assumptions, `InjUpTo` |
| `LowerBound/Depth.lean` | Depth of HBB4 events; `delivery_depth_of_usesOnly` |
| `LowerBound/Witness.lean`, `LowerBound/HBB4.lean` | The witness topology and model; `hbb4_depth_lower_bound` |
| `LowerBound/Statement.lean` | The notion of protocol and of correctness |
| `LowerBound/Topology.lean` | The fuse topology and its properties |
| `LowerBound/Histories.lean` | Building histories: unions, cones, restrictions |
| `LowerBound/Schedule.lean` | The stage schedule and the depth lemmas |
| `LowerBound/Proof.lean` | The staged construction |
| `LowerBound/Theorem.lean` | `fuse_depth_lower_bound`, `fuse_depth_lower_bound_proposal`, and their existential forms `depth_lower_bound`, `depth_lower_bound_proposal` |
| `LowerBound/Vacuity.lean` | With infinitely many distinct learners no correct protocol exists; imported and audited |
| `LowerBound/HBB4Protocol.lean` | Original conditional protocol instance; its completion premise is separately refuted |
| `LowerBound/OneRound.lean` | Section 10.1: the extra closure property and the three-acceptor result |
| `LowerBound/BudgetDepth.lean` | Budgeted depth bounds, exact finite `B + 4` witness, singleton impossibility |
| `LowerBound/CompletionAnalysis.lean` | Ten-world finite counterexample to original completion |
| `LowerBound/ObservationClosure.lean` | Two null layers establish the exact restricted Knowledge schemes |
| `LowerBound/FiniteSaturation.lean` | Finite enabled-action saturation without monotone enabledness |
| `LowerBound/StableFairness.lean` | Separate final-guard fairness theory and correctness |
| `LowerBound/StableCompletion.lean`, `StableSaturation.lean` | Finite extension construction, completion, unconditional correct protocol |
| `LowerBound/StableWitness.lean` | Fair exact `B + 4` witness with exactly `Q` live |
| `LowerBound/EarlyLiveness.lean`, `EarlyDeliveryProtocol.lean` | Exact abstract fuse depth `B + 3`, full-observation completion, failure of hiding completion |
| `LowerBound/CertificateSafety.lean` | Conflicting rank-`r` certificates force `r+2` row changes; backward-only safety wrapper |
| `LowerBound/OwnCompatibility.lean` | Row exhaustion and exact terminal-local voting permission |
| `LowerBound/FrozenRecovery.lean`, `FrozenRecoveryProtocol.lean`, `FrozenRecoverySafety.lean`, `FrozenRecoveryLiveness.lean` | General frozen-row recovery protocol, concrete agreement, both liveness properties |
| `LowerBound/FrozenRecoveryCompletion.lean`, `FrozenRecoveryEnvironment.lean`, `FrozenRecoveryWitness.lean`, `FrozenRecoveryCrossed.lean` | Ordinary and hiding completion, transfer from exposure-based old stability, exact good-case witnesses and the depth-four witness with an actual row change |
| `LowerBound/FrozenRecoveryTags.lean`, `FrozenRecoveryActions.lean` | Finite encoding of class tags and complete action enumeration |
| `LowerBound/FrozenRecoveryOptimality.lean` | One fixed correct protocol before all good-case choices, exact environment equality, original communication and the paired crossed-fuse depth gap |
| `LowerBound/CrossedFuseHiding.lean`, `CrossedFuseStable.lean` | Original crossed-fuse hiding obstruction; stable seven-learner repair and exact HBB4CLocal witness |
| `LowerBound/OrderedCertificateDepth.lean` | Causal depth added by a same-rank voting predecessor, using only normal prerequisites |
| `LowerBound/LocalMatchingClock.lean`, `MatchingClockStability.lean` | Checked local protocol, matching lower bound, generic stability and null invariance of the delivery-sensitive clock |
| `LowerBound/HeterogeneousPooledRecovery.lean`, `HeterogeneousPooledCompletion.lean`, `HeterogeneousPooledWitness.lean` | Combined arbitrary-value, finite-learner, variable-budget protocol, hiding completion and exact witnesses |
| `LowerBound/HeterogeneousPooledFast.lean`, `HeterogeneousPooledFastContracts.lean`, `HeterogeneousPooledAllLive.lean` | Original fast-path contracts and genuine fast-delivery executions in the combined construction |
| `LowerBound/HeterogeneousPooledExample.lean` | One non-exposure, natural-valued, mixed-budget example of the full theorem |
| `LowerBound/UniversalRecovery.lean` | Whole original-domain family with an explicit conditional improvement and original-protocol fallback |
| `LowerBound/TopologyDepthSynthesis.lean`, `TopologyDepthZero.lean` | Exact finite-history criterion, attained per-instance minimum, and zero-budget classification |
| `LowerBound/TopologyDepth.lean`, `ZeroBudgetStar.lean`, `TopologyDepthSymmetry.lean`, `TopologyDepthExposure.lean` | Value-symmetric star, exact depths, exposure-based genuine-change separation and evaluated optimum two |
| `LowerBound/B0Analysis.lean` | Vote and echo-certificate uniqueness at constant total correlation |
| `LowerBound/ZeroBudgetBatch.lean` | Generic zero-budget row equality and certificate agreement across a prospective parallel batch |
| `LowerBound/GlobalCausalEnvironment.lean` | `EnvOK` for globally honest histories under globally causally monotone correlation |
| `LowerBound/EnvironmentFilter.lean` | Arbitrary-depth exclusion under per-model coherence, and checked failure of global causal monotonicity |
| `LowerBound/HidingClock.lean`, `HidingClockExclusion.lean` | Globally causal, coherent, depth-one correlation and the universal arbitrary-depth bound under hiding completion |
| `docs/own-vote-recovery.md` | Explanation of `OwnVoteRecovery` and `OwnVoteWitness` |
| `docs/frozen-row-recovery.md` | Base uniform-budget protocol and proof, plus checked generalization pointers |
| `docs/combined-recovery.md` | Combined positive result, infinite value support, separate budgets and fast contracts |
| `docs/topology-depth.md` | Per-instance minimax criterion, zero-budget answers and exact topology examples |
| `audits/crossed_fuses/` | All-order static voting counterexamples, independent verification, explicit deliveries and restricted communication |
| `docs/b0-analysis.md` | Explanation of `ZeroBudgetCompletion` and `AsymmetricProtocol` |
| `docs/early-delivery-scope.md` | Explanation of `ExposureProtocol` and `ExposureWitness` |
| `docs/global-causal-early-delivery.md` | Explanation of the globally causal compiler and fixed-signature encoding |
| `docs/environment-filter.md` | Complete attaining protocol and hiding completion for the per-model correlation filter |
| `docs/hiding-clock-bound.md` | Complete arbitrary-depth construction under globally causal correlation and hiding completion, with exact standard witnesses |
| `docs/verification.md` | Build, certificate verification, axiom audit, and issue-to-result map |
| `audits/own_compatible/`, `scripts/check-own-compatible.py` | Fixed 55-world recovery regression under exact local voting permission |
| `audits/hub_follows/`, `scripts/check-hub-follows.py` | Fixed 38-world counterexample and verifier |
| `audits/preferred_fast0/`, `scripts/check-preferred-fast0.py` | Fixed preferred-fast0 counterexamples and verifier |
| `tools/fuse_check/` | SAT bounded model checker for HBB4 variants on the fuse topology (needs `python-sat`); bounded execution evidence; driver completion is separately refuted in Lean |
| `docs/hbb4c.tex` | `ThyHBB4C` in the style of the paper |

Paths beginning `LowerBound/`, `Core/`, `Logic/`, or `Examples/` are relative to
`ModalDistribution/`; other paths are relative to the repository root.
