# An arbitrary causal-depth bound from hiding completion

For every `B≥1` and every prescribed threshold `N≥3`, there is a finite
topology and a **globally causally monotone, globally coherent** correlation
function on which every protocol with `HidingCompletion` must place an honest
quorum-only `AfterProposal` delivery at depth at least `N`. The protocol class
is nonempty: a finite protocol with the original `ThyLive` communication
guarantee and local progress rules has hiding completion and attains exact
depth `N`.

Taking `N=B+4` answers the stronger-topology question (whether some topology
forces every correct protocol to deliver at depth at least `B+4`) positively
once `HidingCompletion` is required. Taking larger `N`
shows that this answer alone does not establish optimality of HBB4. The
correlation function explicitly refers to delivery depth and the designated
delivery atom. Its behavior under hidden extensions imposes the chosen
threshold; the correlation-depth budget itself remains at most one.

The correlation construction and universal exclusion are kernel-checked in
[`HidingClock.lean`](../ModalDistribution/LowerBound/Clocks/HidingClock.lean) and
[`HidingClockExclusion.lean`](../ModalDistribution/LowerBound/Clocks/HidingClockExclusion.lean).
The relevant results are `HidingClock.causallyMonotone`,
`HidingClock.coherent`, `HidingClock.depthLE_one`, and
`HidingClockExclusion.delivery_depth`. The closed four-participant,
two-learner instance is
`HidingClockExclusion.Finite.delivery_depth`.
The attaining protocol is kernel-checked in
[`ClockProtocol.lean`](../ModalDistribution/LowerBound/Clocks/ClockProtocol.lean):
`PaddedEcho.Clock.correct`, `hiding_completion`, `fair_exact`, and `attainable`.
The original HBB4 instance is checked in
[`ClockHBB4Protocol.lean`](../ModalDistribution/LowerBound/Clocks/ClockHBB4Protocol.lean):
`HBB4.Clock.completion`, `correct`, `hiding_completion`, and `fair_exact`.

## 1. Exact setting and quantifiers

Use four distinct participants

\[
P=\{p,q,x,z\}
\]

and two distinct values/learners `V={L,O}`. A proposal or delivery value can
be either member of `V`; learner names and proposed values use the same sort,
as in the original development. Fix the abstract proposal, delivery, live,
and correlation vocabulary before defining the correlation function.

The quorum systems are principal:

| Learner | Minimal quorum | All quorums |
|---|---|---|
| `L` | `Q={p,q}` | Supersets of `Q` |
| `O` | `{x}` | Sets containing `x` |

For an arbitrary protocol on this vocabulary, assume:

1. Its environment covers every model on this fixed topology and correlation
   satisfying `EnvOK ∧ Coherent ∧ DepthLE B`.
2. Its environment implies `EnvOK`.
3. It has the five properties of `Protocol` and the additional
   `Protocol.HidingCompletion` property of
   [`OneRound.lean`](../ModalDistribution/LowerBound/FuseLowerBound/OneRound.lean).

Then every delivery for `L` with an honest cone, using only `Q`, and satisfying
`AfterProposal`, in an execution on this topology and correlation has depth
at least `N`. The contradiction below uses locality, free proposals,
`fair_observes`, and hiding completion. It does **not** need Agreement, Happy
Termination, or Cascade Termination. In particular, it applies to every
correct protocol satisfying those hypotheses.

The depth exclusion does not assume the protocol rejects environments above
its advertised budget. Its final contradiction is against `EnvOK`.

Sections 5–8 construct a correct protocol meeting all the hypotheses. Its
environment also stays within the budget: every model on this correlation
function is coherent and has realized correlation depth at most one.

## 2. The correlation function

For a prehistory `h`, let

\[
\begin{aligned}
\operatorname{Shallow}_{L,N}(h)
&\iff \exists d\in h,\quad
   d.\operatorname{event}=\operatorname{Deliver}(L,v)
   \text{ for some }v,
   \quad\operatorname{worldDepth}(d)<N,\\
\operatorname{HasZ}(h)
&\iff \exists t\in h,\quad t.\operatorname{place}=z.
\end{aligned}
\]

`HasZ` counts an actual tuple at `z`, including a null tuple. Define `K`
recursively on finite prehistories:

\[
\begin{split}
K(h)\iff {}&
\bigl(\operatorname{Seq}_x(h)
\ \lor\
  (\operatorname{Shallow}_{L,N}(h)\land\operatorname{HasZ}(h))\bigr)\\
&\land\ \forall t\in h,\ K(t.\operatorname{time}).
\tag{1}
\end{split}
\]

Each recursive argument is a strict stored sub-prehistory, so this defines a
predicate by structural recursion. The quantifier in the second line is over
the actual tuples of `h`, not over all arbitrary subsets or possible phantom
tuples.

Correlation is independent of the observer:

\[
\kappa_N(a,h,l,l')\iff
\bigl(l=L\land l'=L\bigr)
\ \lor\
\bigl(l=O\land l'=O\land K(h)\bigr).
\tag{2}
\]

There is no correlation between distinct learners. `L` is always correlated
with itself; `O` is correlated with itself exactly when `K` holds.

### 2.1 Global coherence and the budget

Every relation in (2) is diagonal, hence symmetric and transitive. If `K(h)`
holds and `t∈h`, its recursive conjunct gives `K(t.time)`. Thus correlation
at any world holds at every actual predecessor, in **every** model
interpreting `κ_N`. This is precisely the global `CausallyMonotone` condition;
own-past persistence follows as well. The function is therefore coherent in
every model on it, including models excluded by `EnvOK`.

The row of `L` is always `{L}`. The row of `O` is either `{O}` or the empty
set. A correlation-depth chain of index two would require three pairwise
distinct rows for its anchor, which is impossible. Consequently

\[
\operatorname{maxDepth}(L)=0,
\qquad \operatorname{maxDepth}(O)\le1
\tag{3}
\]

in every model. Thus every `EnvOK` model on this fixed pair is a standard
budget-`B` model whenever `B≥1`.

### 2.2 Two useful consequences of the recursion

For a hereditary prehistory, sequentiality of `x` implies `K`. Sequentiality
restricts to every stored tuple's past, so structural induction proves every
recursive conjunct in (1). In particular, a history with no tuple at `x`
satisfies `K`.

If the history has no shallow delivery for `L`, the other disjunct in (1)
is false. Therefore, on hereditary histories with no shallow delivery,

\[
K(h)\iff \operatorname{Seq}_x(h).
\tag{4}
\]

The distinction between actual and phantom worlds matters. A final history
may have `K=false` while every actual tuple's strict past has `K=true`.
Appending a tuple that observes that entire final history preserves the
false value as an actual predecessor constraint. An extension that observes
only a smaller visible history need not preserve it. This does not violate
causal monotonicity: the old final history was not the strict past of any
actual tuple in the latter extension.

## 3. Extracting the live proposal

Suppose `d` satisfies `AfterProposal` and uses only `Q`. There is a proposal
strictly before `d`, by applying `AfterProposal` to `d` itself.

Choose a causally minimal proposal tuple `s` among the proposals strictly
before `d`. If `s` were authored by the deliverer, `AfterProposal` applied
to `s` would supply another proposal strictly before `s`. Hereditary
transitivity would place that proposal strictly before `d`, contradicting
minimality. Hence

\[
s\ll d,
\qquad s.\operatorname{event}=\operatorname{Propose}(v),
\qquad s.\operatorname{place}\ne d.\operatorname{place}.
\tag{5}
\]

Both authors belong to the two-element set `Q`. Write `a` for the author
of `s` and `b` for the deliverer. Then `{a,b}=Q` and `a≠b`.

This supplies an actual non-null event at the participant to be made live.
Merely finding another participant's null tuple would not suffice for the
`fair_observes` argument.

## 4. Universal exclusion of shallow deliveries

Assume, for a contradiction, that `d` is an honest `Q`-only `AfterProposal`
delivery for `L` with depth below `N`.

### 4.1 The environment-valid hidden prefix

First restrict the execution to the exact cone of `d`. Every non-null tuple
is copied from the original execution with the same author, atom, and strict
past. `local_closure` makes this restricted history an execution on the same
topology and correlation. Every participant is sequential in it by
`HonestCone`, and only `p,q` act.

Use `propose_free` twice to add two different proposal atoms at `x`, both
with empty strict past. Call these tuples `f₀,f₁`. Their values are the two
different members of `V`; therefore the tuples are distinct. Neither is
strictly before the other. Let

\[
H=\operatorname{cone}(d)\cup\{f_0,f_1\}.
\tag{6}
\]

The union notation preserves every stored tuple and its exact strict past;
no tuple is edited. The new finite history is hereditary and is an
execution by free proposals.

Every actual tuple in `H` has an `x`-free strict past: the old cone uses only
`Q`, and both new proposals have empty past. Thus `K` is true at every actual
tuple's strict past. At the final history, `x` is nonsequential and there is
no tuple at `z`. Equation (1) consequently gives `K(H)=false`.

`EnvOK` holds. At every possible time, self-correlation of `L` has a
sequential witness in its base `Q`: both `p,q` remain globally sequential.
At an actual tuple's strict past, self-correlation of `O` has witness `x`,
which is sequential there. At the final history `O` is uncorrelated, so
there is no final `O` obligation. There are no off-diagonal obligations.
Together with (3), this proves that `H` is standard for every `B≥1`.
The environment coverage hypothesis therefore gives `Proto.env(H)`.

### 4.2 The prescribed hidden completion

Apply hiding completion with

\[
\operatorname{Live}=\{a,z\},
\qquad \operatorname{Vis}=\{t:t\ll d\}.
\tag{7}
\]

`Vis` is downward closed. It includes every old tuple of `a`, because the
only old cone tuple omitted from `d.time` is `d` itself, whose author is
`b≠a`. There is no old tuple at `z`. Both chosen live participants are
globally sequential in `H`. Thus these are valid hiding-completion
parameters. The delivery `d` and both `x` proposals are hidden.

The resulting fair extension retains `s`, marks its author `a` live at
every prehistory, and marks `z` live. The `fair_observes` field therefore
requires an actual tuple at `z` observing the proposal atom of `s`.
There was no old `z` tuple, so the extension has added one. Only the
existence of that tuple is needed; the proof does not assume its event is
non-null or that it observes the exact original proposal tuple.

Every new tuple's author is in `{a,z}`. Its old predecessors are restricted
to `Vis`, which has no tuple at `x`. Its new predecessors also have authors
in `{a,z}`. Hence every new tuple's strict past is `x`-free. All old
actual strict pasts were already `x`-free. Consequently

\[
\forall t\in H',\quad K(t.\operatorname{time}).
\tag{8}
\]

The shallow delivery `d` remains in the final history `H'`, with its causal
depth unchanged, and an actual `z` tuple now exists. The second disjunct of
(1), together with (8), gives `K(H')=true`.

`EnvOK` at the final world now applies to the two copies of `O`'s quorum
`{x}`. It requires `x` to be sequential in `H'`. But `f₀,f₁` remain
distinct incomparable actual tuples at `x`, with their original empty
pasts. This is a contradiction.

The argument does not use a no-new-proposals condition on the hiding
extension. The formal `HidingCompletion` definition does not include that
condition; new proposals at `a` or `z` would still have `x`-free pasts and
would not affect the contradiction.

Thus every delivery of the stated kind has depth at least `N`.

## 5. A complete finite protocol attaining the bound

Use distinct, well-formed proposal, echo, and delivery atoms. The following
local rules define executions on every model; certificates use that model's
learner interpretation.

* `Propose(v)` is unrestricted.
* `Echo(v)` requires a proposal of `v` in the strict past. Every own-past
  echo must have value `v`.
* `Deliver(l,v)` requires an `l`-quorum of `Echo(v)` tuples in the strict
  past, and its causal depth must be at least `N`.
* Every other non-null label, including a malformed argument list, is
  forbidden. Null tuples are unrestricted.

The fixed canonical signature in the checked finite instance already has
these distinct symbols. Alternatively, the extra echo atom can be encoded
as `⟨σ.proposeSymb,[v,v,v]⟩` in an arbitrary fixed abstract signature.
Its argument length three distinguishes it from a proposal of length one
and a delivery of length two, even if the two abstract symbols coincide.
This introduces no new event type and does not alter the domain of `κ_N`.
The HBB4 instance in Section 9 uses its original canonical echo symbol.

Every test depends only on the acting tuple, its strict past, and the
topology. Therefore `local_closure` holds. The proposal rule and the
preservation of all old strict pasts give `propose_free`.

Set

\[
\operatorname{env}(M):=
M.\operatorname{learner}=T\ \land\
\operatorname{corrOf}(M)=\kappa_N\ \land\ \operatorname{EnvOK}(M).
\tag{9}
\]

This covers every standard budget-`B` model on the fixed pair and implies
`EnvOK`. By (3) and global coherence, it also implies the standard conditions
for every `B≥1`.

Every permitted delivery has depth at least `N`. Thus every actual possible
time of a permitted execution has no shallow `L` delivery. Equation (4)
applies throughout such an execution: `O` is self-correlated exactly when
`x` is sequential in the observer's time.

Define fairness as the original restricted `ThyLive`, together with two
positive progress requirements:

1. If an actual live tuple of a participant observes a proposal, that
   participant has performed an echo of some value.
2. If an actual live tuple observes an `l`-echo certificate for `v`, its
   participant has performed `Deliver(l,v)`.

The required performances are existential over actual tuples of the same
participant, as in the original forward rules. These requirements do not
promise observation of silent participants' events. Section 7 proves
hiding completion for them.

## 6. Correctness of the padded protocol

### 6.1 Agreement

Finally correlated learners must be equal. Consider two deliveries for that
learner and their echo certificates. Each certificate supplies an echo at
every participant in the learner's minimal base.

`EnvOK` at the final history, applied twice to that base, supplies a base
participant sequential in the whole history. The two certificate echoes at
that participant are identical or strictly ordered. In the first case their
atoms have the same value. In the second case echo non-equivocation at the
later tuple equates their values. Therefore the deliveries agree.

For `O`, this argument is required only when its final self-correlation
holds. If `x` is globally nonsequential, `O` is finally uncorrelated and
Agreement imposes no comparison on its deliveries. The proof uses no
fairness assumption.

### 6.2 Happy Termination

Every echo has a same-valued proposal ancestor. Under the unique-proposal
premise, all echoes therefore have the required value `v`.

An observed proposal at a live participant disseminates to all live
participants by the original diamond Knowledge scheme with body `K E`,
followed by hereditary transitivity. Echo progress supplies an echo at
every live participant, necessarily of `v`. A live quorum includes the
learner's entire minimal base. Box Knowledge with event body `Echo(v)`
makes every live participant observe the corresponding certificate.
Delivery progress gives the required delivery at every live participant.
The completion construction supplies enough null padding to meet the
delivery-depth permission.

### 6.3 Cascade Termination

Final correlation makes source and target learners equal. A source delivery
has an echo certificate for `v`. If that learner has a live quorum, every
participant in its minimal base is live. Restricting the source certificate
to this base gives a live echo at every required signer. Box Knowledge
therefore makes every live participant observe a certificate of the same
value. Delivery progress gives the required deliveries, even if the source
deliverer is silent.

These arguments prove all three abstract correctness properties.

## 7. Ordinary and hiding completion

Start with any permitted execution satisfying (9), any set `Live` of its
globally sequential participants, and any downward-closed `Vis` containing
every old tuple at a live participant. Let `W` be the old history restricted
to `Vis`. Retain the complete old history, including its hidden tuples, and
extend `W` separately. Each new tuple is authored by a member of `Live` and
has the entire current visible extension as its strict past.

Every old live participant's own tuples belong to `W`, so a new own tuple
follows all its old own tuples. New tuples at that participant are also
ordered. Non-live participants add nothing. Hence the sequentiality status
of every participant in the complete retained history is unchanged.

In particular, the globally sequential `p` or `q` supplied by `EnvOK` for
`L` remains sequential. It supplies `L`'s environment witness at every
possible time of the extension. For `O`, (4) makes its environment condition
automatic: when `O` is self-correlated at a time, `x` is sequential at that
time and belongs to every `O` quorum.

To maintain (4), add no shallow delivery. Before each new delivery, append
`N` null tuples sequentially at its intended live participant, each with
the entire current visible extension as its strict past. Their depths
strictly increase, so the following delivery has depth at least `N`.
Null tuples do not introduce a shallow delivery. The old delivery tuples
retain their original depths. Thus no shallow delivery is present anywhere
in the completed execution, and the preceding environment argument applies
throughout. Global coherence and (3) also remain valid.

Saturate the following finite collection of participant/atom pairs:

* If a live participant has no echo and a proposal is visible, add an echo
  of one visible proposed value.
* If an `l`-echo certificate for `v` is visible and a live participant has
  not delivered `(l,v)`, add the null padding and that delivery.

An added echo sees its proposal and has no earlier own echo. An added
delivery sees its certificate, which remains visible through the padding,
and satisfies its depth condition. All old permissions remain true because
their tuples and strict pasts are unchanged.

Each non-null addition makes a previously absent participant/atom pair
present. There are at most

\[
|P|\bigl(|V|+|V|^2\bigr)
\]

such pairs. Saturation therefore terminates after finitely many non-null
steps and finitely many padding steps.

Finish with two null sweeps over all live participants, each tuple observing
the current visible extension. These introduce no new event atoms or echo
certificates. Every forward trigger at an old live tuple is visible, along
with all its predecessors; the same holds for new live tuples. Saturation
has consequently discharged every positive progress obligation.

Mark exactly `Live` live at every prehistory. The two sweeps prove the
restricted `ThyLive` Knowledge schemes. Live event witnesses are visible.
A live witness of `K E` or `Q_l E` can be replaced by the first-sweep tuple
at the same participant, since that tuple observes the full visible history.
Each second-sweep tuple observes every first-sweep tuple. Retaining witness
participants preserves all outer learner lists in both Knowledge schemes.
This is the visible-history argument of
[`ObservationClosure.lean`](../ModalDistribution/LowerBound/FiniteHistories/ObservationClosure.lean).
Constant live designation and sequentiality preservation prove the other
live axioms.

All added tuples are live; every old predecessor of a new tuple belongs to
`Vis`; no proposal is added; and the entire topology and correlation
function stay fixed. This proves hiding completion. Taking all old tuples
visible proves ordinary completion, including its no-new-proposals clause.
`ThyLive` supplies the abstract `fair_sequential` and `fair_observes` fields.

## 8. Exact-depth nonvacuity witness

For either proposed value `v`, use the following finite history:

| Stage | Tuples | Depth |
|---|---|---|
| Proposal | `p : Propose(v)` with empty past | `1` |
| Echoes | `p : Echo(v)` and `q : Echo(v)`, each observing the proposal | `2` |
| Padding | `N−3` null tuples at `q`, each observing the complete previous history | `3` through `N−1` |
| Delivery | `q : Deliver(L,v)`, observing the complete previous history | `N` |

When `N=3`, there is no padding. The two echoes form an `L` certificate.
All tuples are authored by `Q`, and every participant is sequential. Every
tuple at the deliverer `q` strictly observes the proposal by `p`, so
`AfterProposal` holds.

Neither `x` nor `z` acts, and no shallow delivery is present. Hence `K` is
true at every possible time; correlation is constant identity and the
actual realized depth is zero. The history satisfies the protocol and its
environment.

Apply completion with exactly `Q` live. The original delivery and its exact
strict past remain unchanged. Its depth, honesty, quorum-only property,
and `AfterProposal` property therefore persist. No proposal is added, so
the proposed value remains unique, and a live echo supplies an actual live
observation of it. This gives a fair good-case witness for either value,
with exact delivery depth `N`.

## 9. Original HBB4 at the matching threshold

There is also a kernel-checked proof of hiding completion for the original
budgeted HBB4 rules on this particular topology when `N=B+4`. Here the
abstract delivery atom in (1) is `DeliverSlow`; the canonical fast-delivery
atom is distinct and does not activate the predicate. Assume the canonical
fully disjoint event symbols and uniform budget `B≥1`.

The checked theorem `BudgetDepth.slow_delivery_depth` proves that every
backward-valid slow delivery has depth at least `B+4`. Consequently every
backward-valid history on this topology satisfies (4) at all possible times:
the correlation rule reduces to permanent self-correlation for `L`, and
self-correlation for `O` exactly when `x` is sequential in the observing
history. This reduction also applies after each newly permitted HBB4 action.

### 9.1 Voting evidence in the two rows

For `L`, every vote of any rank has an ancestral `L` echo certificate.
At a positive rank, follow one vote in its previous-rank certificate. At
rank zero, either the required echo certificate is present, or follow the
transfer vote. There are no cross-learner correlations, so every transfer
target is again `L`. Strict causal descent terminates at an echo certificate.

All `L` echo certificates in the entire history have the same value.
`EnvOK` supplies a globally sequential member of `{p,q}`, present in every
such certificate, and echo non-equivocation equates their values. Therefore
all `L` votes agree with every `L` echo certificate. In particular, any
historical obligation to cast an `L` vote has no oppositely valued own vote
that could block it.

For `O`, the same causal descent ends in an `O` echo certificate. Its minimal
quorum is `{x}`, so every `O` vote has an ancestral `Echo(v)` tuple at `x`.
This ancestry remains visible whenever the vote is visible. At a full
visible history `W`, there are two cases:

* If `x` is sequential in `W`, all visible echoes at `x` have the same
  value. All visible `O` votes and echo certificates consequently have that
  value, so no opposite own vote blocks a required vote.
* If `x` is nonsequential in `W`, the local `O` row is empty. The
  correlation premise of `VoteNE` is false, so a required vote has no
  non-equivocation obstacle.

A historical rank-zero transfer obligation still has a valid prerequisite
in the second case. Its observed source vote has an ancestral `x` echo of
the required value. That singleton echo certificate licenses rank zero
directly, even though the original transfer correlation is now absent.
Positive-rank obligations retain their already observed previous-rank
certificates. Thus both cases permit every vote required by the original
historical forward rules; no replacement by final-guard fairness is used.

### 9.2 Finite hiding completion for the original rules

Retain the old history and extend its visible restriction as in Section 7.
Global sequentiality is preserved. The permanent `L` row retains its
globally sequential base witness, and `O`'s environment condition follows
from (4). Coherence and the budget follow from Section 2.1.

Saturate the finitely many live participant/atom pairs for echoes, votes of
ranks `0` through `B`, slow deliveries, and fast deliveries. Each iteration
first appends two full-visible null sweeps over the live participants, then
tests every original forward obligation at every actual live tuple. If no
obligation is unfulfilled, stop. Otherwise choose one unfulfilled obligation,
append its required atom above the current visible history, and repeat.

Echo progress is discharged by an existing echo or by a first echo of a
visible proposed value. The voting arguments in Section 9.1 justify every
required rank-zero or positive-rank addition against its current own-past
`VoteNE` test. An already observed slow-delivery certificate remains visible.
The fast-delivery prerequisite also persists: if every participant sequential
at an earlier visible time has an echo of `v` there, then every participant
sequential in a later larger visible history was sequential earlier and
still has that echo in its past. Revealing nonsequentiality only removes a
participant from this implication's antecedent.

Each non-null step adds a previously absent pair. There are at most
`|P|(|V|+(B+3)|V|²)` such pairs, so only finitely many iterations can add a
non-null tuple.
Arbitrary higher-rank votes already present in the prefix cause no problem:
the ancestry arguments above cover every old rank, while the forward rules
request new votes only through rank `B`.

The new worlds expose no previously hidden old tuple. Every old live tuple
and its ancestors were visible from the start, so every historical trigger
is available to the saturation. The sweeps introduce no event atoms, and
the sequentiality status of every participant in the visible extension
stays fixed. Their own newly exposed certificate or `UoO` triggers are
included in the subsequent obligation test. No unchecked sweep is added
after the stopping test. The last two sweeps give `ThyLive` by the restricted
Knowledge argument from Section 7.

All old tuples are retained, only the designated live participants act,
and no proposal is added. This proves both ordinary `Completion` and
`HidingCompletion` for the original backward rules and original historical
forward rules on this fixed topology. The conditional `hbb4Protocol`
construction and its correctness theorem therefore apply mathematically.
`HBB4.Clock.completion` and `hiding_completion` check this full instantiation;
`HBB4.Clock.fair_exact` supplies its matching fair witness.

### 9.3 A matching HBB4 witness

Let `p` propose `v` at depth one. Let both members of `Q` echo at depth two.
For each `n=0,…,B`, let both members of `Q` cast `Vote_n(L,v)` above the
entire previous history, at depth `n+3`. Finally let `q` perform
`DeliverSlow(L,v)` above the rank-`B` certificate, at depth `B+4=N`.

Every backward rule is satisfied, all values are `v`, and `x,z` never act.
Correlation is constant identity in the cone, with realized depth zero.
The delivery is honest, `Q`-only, and `AfterProposal`. Apply the hiding
completion just proved with `Q` live; the exact measured tuple remains.
Thus original HBB4 attains the bound on the threshold-`B+4` instance.

## 10. Consequences and limits

This establishes a nonvacuous stronger-topology lower bound under
`HidingCompletion`, with finite participant and value sets and a globally
causal, globally coherent correlation function. The budget required by the
exclusion is one, regardless of the chosen threshold. For every `B≥1`,
choosing `N=B+4` gives the requested bound and an attaining protocol.

The same construction permits any larger threshold. Consequently a
positive answer to the unrestricted topology question cannot, on its own,
identify `B+4` as a universal optimum. Correlation is allowed to inspect the
abstract delivery atom and its causal depth, and the hiding closure exposes
that freedom. A restriction to exposure-only correlation, or another
explicit restriction on how correlation may depend on protocol history,
would define a different question.

This does not conflict with
[`global-causal-early-delivery.md`](global-causal-early-delivery.md). That
construction permits full observation of silent tuples. Here a full-history
append after (6) makes the dropped final row an actual predecessor row;
the recursive conjunct then prevents its reactivation. Hiding completion
forbids precisely that observation in (7).

The HBB4 hiding-completion premise depends on the chosen threshold. Section 9
establishes it on the matching instance `N=B+4`. For fixed HBB4 budget,
choosing `N>B+4` instead makes that premise incompatible with HBB4's
ordinary honest quorum-only slow-delivery chain and the universal exclusion.
The padded echo-certificate protocol of Sections 5–8 attains every threshold
`N≥3`; the original HBB4 protocol attains the matching threshold in Section 9.

The proof uses `B≥1`: the hidden prefix (6) has an `O` row loss from its
actual tuples to its final observer. It does not establish a zero-budget
version of this construction. The static zero-budget results and the
single-shallow-value counterexample are treated separately in
[`b0-analysis.md`](b0-analysis.md).
