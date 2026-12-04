# Arbitrary correlation can encode any delivery delay

Under per-model `EnvOK` and `Coherent`, an arbitrary history-dependent
correlation function can exclude every delivery below any prescribed threshold,
and a nonvacuous finite protocol meets that restriction. This separates two
readings of the stronger-topology question (whether some topology forces every
correct protocol to deliver at depth at least `B+4`). It does not establish
a communication lower bound caused by correlation-row changes: all its
admissible executions have realized depth zero, and the correlation function
is not globally causally monotone.

The exclusion and the failure of global causal monotonicity are
kernel-checked in
[`EnvironmentFilter.lean`](../ModalDistribution/LowerBound/Clocks/EnvironmentFilter.lean).
The full protocol is kernel-checked in
[`FilterProtocol.lean`](../ModalDistribution/LowerBound/Clocks/FilterProtocol.lean):
`PaddedEcho.Filter.correct`, `hiding_completion`, and `fair_exact` prove
correctness, hiding completion, and a fair exact-depth witness for either value.

## 1. Exact quantifiers

Fix a delivery-depth threshold `N ≥ 3` and any advertised budget `B ≥ 0`.
Use finite participants `P = {p0,p1,p2}` and values/learners `V = {0,1}`.
The canonical event vocabulary has distinct proposal, echo, vote-rank,
slow-delivery, and fast-delivery symbols. The abstract delivery symbol is
the slow-delivery symbol.

Define two principal quorum systems:

* Learner `0` has minimal quorum `Q0 = {p0,p1}`.
* Learner `1` has minimal quorum `Q1 = {p2}`.

In each case all supersets of the displayed nonempty base are quorums.
Each learner's own quorum system is pairwise intersecting, as required by
`Semifilter`; the two displayed bases are disjoint from each other.

For a prehistory `h`, define

\[
\begin{aligned}
\operatorname{Shallow}_N(h)
&\iff \exists d\in h,\ \operatorname{worldDepth}(d)<N
   \ \land\ d.\operatorname{event}=\operatorname{Deliver}(a,v)
   \text{ for some }a,v,\\
\kappa_N(p,h,a,b)
&\iff a=b\ \lor\ \operatorname{Shallow}_N(h).
\end{aligned}
\]

Thus correlation is identity at histories without a shallow delivery, and
universal at histories with one. This is a permitted function of local
prehistory under the literal `Correlation` type. It is independent of `p`.

The universal exclusion has the following precise form. For **every**
abstract protocol on this fixed vocabulary, if

`∀ M, Proto.env M → EnvOK σ M`,

then every delivery in an environment execution on `(T,κ_N)` has depth at
least `N`. Correctness, fairness, and any bound on realized correlation
depth are unnecessary for that implication.

There is also a correct protocol covering every standard budget-`B`
environment on `(T,κ_N)`, with ordinary and hiding completion, and with a
fair honest `Q0`-only `AfterProposal` delivery of every value at exact depth
`N`, with exactly `Q0` live. Sections 3–6 construct it.

Taking `N=B+4` gives a positive answer to the per-model-coherence reading of
the stronger-topology question. Taking arbitrarily larger `N` shows why that reading does not,
by itself, express optimality of HBB4's communication depth.

## 2. The kernel-checked exclusion

Suppose a model contains a delivery `d` with `worldDepth d < N`. Then
`Shallow_N(M.history)` holds. At every final possible world, learners `0`
and `1` are therefore correlated.

`EnvOK` requires every quorum of learner `0` and every quorum of learner
`1` to have a common sequential participant. Apply it to `Q0` and `Q1`.
Their intersection is empty, so no such participant exists. This is a
contradiction.

The checked theorem `EnvironmentFilter.envOK_delivery_depth` proves this
for arbitrary signatures, participant sorts, and any two displayed disjoint
learner quorums. `protocol_delivery_depth` specializes it to protocols whose
environment implies `EnvOK`.

This exclusion cannot be bypassed by making `Proto.env` include additional
executions with realized depth greater than `B`. Its contradiction uses
`EnvOK`, not `DepthLE B`. The one-way coverage condition

`EnvOK ∧ Coherent ∧ DepthLE B → Proto.env`

therefore does not remove the exclusion when the separate
`Proto.env → EnvOK` hypothesis is retained.

## 3. A complete finite protocol

Executions consist of all finite hereditary histories satisfying these
local rules at every actual non-null world:

* `Propose(v)` is unrestricted.
* `Echo(v)` has a proposal of `v` in its strict past. Every own-past echo
  has value `v`.
* `Deliver(a,v)` has an `a`-quorum of `Echo(v)` worlds in its strict past,
  and its own causal depth is at least `N`.
* Every other non-null event kind or malformed argument list is forbidden.

Null worlds are unrestricted. Certificates use the model's learner
interpretation. These rules define executions on every model, including
models outside the chosen environment. Every test is determined by the
acting tuple, its exact strict past, and the model's topology. Consequently
`local_closure` holds. Proposals have no prerequisite and are distinct from
all other permitted forms, so `propose_free` holds as well.

The protocol environment is

`M.learner = T ∧ corrOf σ M = κ_N ∧ EnvOK σ M`.

This covers every standard budget-`B` model on `(T,κ_N)`. No additional
restriction is imposed on those models.

In fact, the exclusion in Section 2 implies that every environment model
has no shallow delivery. Every possible time is either its final history
or an actual world's strict past, and each such past is a subset of the
global history. Consequently `κ_N` is identity at every possible time.
It is coherent there, and every learner's realized depth is zero.

Define fairness as `ThyLive` together with these positive progress
obligations:

1. If an actual live world of `p` observes a proposal, `p` has performed an
   echo of some value.
2. If an actual live world of `p` observes an `a`-echo certificate for `v`,
   `p` has performed `Deliver(a,v)`.

The consequences are existential over actual worlds of the same participant,
as in the original `sometime` forward rules. No progress condition requires
an unobserved silent world to be received. Section 5 proves hiding completion
for these exact obligations.

## 4. Correctness

### 4.1 Agreement

In an environment model, finally correlated learners are equal. Consider
two deliveries for that learner. Their echo certificates both include an
echo at every participant of its minimal base.

`EnvOK` at the final history, applied twice to that base, supplies a base
participant sequential in the whole history. The two certificate echoes at
that participant are equal or strictly ordered. If ordered, the later
echo's local rule equates their values; if equal, their labels do. Thus
the two deliveries have the same value. This proof uses no fairness.

### 4.2 Happy Termination

Every echo has a same-valued proposal ancestor. Under the unique-proposal
premise all echoes therefore have the required value `v`.

An observed proposal at a live participant disseminates to all live
participants by the original diamond Knowledge scheme with body `K E`,
followed by hereditary transitivity. Echo progress gives every live
participant an echo, necessarily of `v`. A live quorum includes every
member of the learner's minimal base. Box Knowledge with event body
`Echo(v)` therefore makes every live participant observe its echo
certificate. Delivery progress supplies the required delivery at every
live participant. Its extra depth precondition is consistent with progress
by the completion construction below.

### 4.3 Cascade Termination

Final correlation makes the source and target learner equal. The source
delivery has an echo certificate for `v`. If that learner has a live quorum,
every member of its minimal base is live; the certificate supplies a live
`Echo(v)` at every such member. Box Knowledge disseminates the certificate
to every live participant. Delivery progress supplies the same value there,
even if the original deliverer is silent.

These arguments prove the three abstract correctness properties.

## 5. Ordinary and hiding completion

Start with any finite execution satisfying the environment. Choose any
`Live` subset of its globally sequential participants. For hiding completion,
also choose any permitted downward-closed `Vis` including every old world
of every participant in `Live`. Let `V` be the original history restricted
to `Vis`. Retain the complete original history and extend `V` separately.
Every new world will have the entire current visible extension as its past
and be at a participant in `Live`.

This preserves global sequentiality of every participant. An old live
participant's worlds are all visible, so every new own world follows all
its old own worlds. Non-live participants add nothing. In particular, the
globally sequential witness in each quorum base remains sequential.

Every old delivery has depth at least `N`. Before adding any new delivery,
append `N` null worlds, sequentially at its intended live participant, each
with the current visible extension as its past. Every such append strictly
increases that participant's causal depth. The ensuing delivery therefore
has depth at least `N`. No shallow delivery is ever added. Correlation at
all possible times remains identity, so the retained sequential base
witnesses prove `EnvOK`; coherence and realized depth zero also persist.

Saturate the following finite participant-label pairs:

* If a live participant has no echo and a proposal is visible, add an echo
  of one visible proposed value.
* If an `a`-echo certificate for `v` is visible and a live participant has
  not delivered `(a,v)`, perform the null padding just described and add
  that delivery.

An added echo sees its proposal and has no earlier own echo, so its local
rule holds. An added delivery sees its certificate, whose worlds persist
through the padding, and meets its depth guard. All old tuples retain
their exact strict pasts, so their local rules remain valid.

Each non-null step makes one previously absent participant-label pair
present. There are at most `|P|(|V|+|V|²)` such pairs. Thus the saturation
terminates after finitely many non-null steps. The finite number of null
padding steps does not change that argument.

Finally append two null passes by all live participants, observing the
current visible history. They introduce no event atoms and do not change
visible sequentiality. They therefore introduce no new proposal or
certificate evidence beyond what saturation already handled. Every positive
forward trigger at an old live world is visible, as are all its predecessors;
the same is true by construction for new live worlds. The saturation
therefore discharges all progress obligations.

Mark exactly `Live` live at every prehistory. The two null passes establish
the restricted `ThyLive` schemes: live event witnesses are visible; live
`K E` and `Q_a E` witnesses can be replaced by first-pass worlds of their
same participants; the second pass observes these replacements. Their
participants are unchanged, so every outer learner list is preserved.
This is the visible-history form of the proof in `ObservationClosure.lean`.
Constant live designation and preserved sequentiality give `LiveAlways`
and `LiveSeq`.

No new proposal is added, all new worlds are live, and every old predecessor
of a new world is in `Vis`. The topology and the entire function `κ_N`
remain fixed. This is hiding completion. Taking every old world visible
gives ordinary fair completion, including its no-new-proposals clause.
`ThyLive` supplies the other two abstract fairness fields.

## 6. Exact good-case witness

Let `p0` propose any chosen value `v` at empty past, at depth one. Let
`p0` and `p1` each echo `v` with the proposal as their strict past, at
depth two.

Append `N-3` null worlds at `p1`, each observing the entire preceding
history. Finally let `p1` deliver `(0,v)`, observing the complete preceding
history. For `N=3` there is no padding. The delivery's exact depth is `N`.

Its echo certificate uses `Q0={p0,p1}`. Its cone is honest and involves
only `Q0`. Every world at the deliverer `p1` observes the proposal by `p0`,
so `AfterProposal` holds. Every participant is globally sequential,
including inactive `p2`. There is no shallow delivery, correlation is
identity, and the environment is valid with realized depth zero.

Complete this execution with exactly `Q0` live. The exact delivery tuple
and its past are retained, so its depth and cone properties remain the
same. No proposal is added; its proposed value stays unique, and a live
echo observes that proposal. The fair witness therefore has the Happy
Termination antecedent as well as the measured depth.

## 7. Why the globally causal question has a different answer

The condition `CausallyMonotone σ κ` in `Basic.lean` quantifies over every
model interpreting `κ`, not only the admissible executions. The filter
fails that condition.

At the empty prehistory its correlation is identity. Put one delivery of
depth one in a singleton history, with `N≥2`. At the final history the two
distinct learners correlate, while they do not correlate at the delivery's
empty past. This violates causal monotonicity. The checked theorem
`EnvironmentFilter.not_causallyMonotone` proves exactly this failure.

The offending history is excluded by `EnvOK`; every admissible history
has constant identity correlation and is coherent. That is why per-model
coherence permits the construction while global causal monotonicity does not.

The resulting conclusions are distinct:

* With arbitrary correlation functions constrained only on admissible
  models, a nonvacuous universal `B+4` exclusion exists, and so does an
  exclusion for every larger prescribed threshold. This alone says nothing
  about HBB4's optimality.
* With globally causally monotone correlation, this filter is unavailable.
  The complete finite construction in
  [`global-causal-early-delivery.md`](global-causal-early-delivery.md) instead
  excludes a universal `B+4` bound under the original abstract interface,
  even for participant-dependent and history-dependent correlation. It uses
  full observation and additional recovery environments permitted by one-way
  budget coverage. Its measured witness need not itself be standard. It does
  not claim the same result under `HidingCompletion`, reverse budget coverage,
  or a separate restriction of measured executions to standard models.
* With globally causally monotone correlation **and** `HidingCompletion`,
  [`hiding-clock-bound.md`](hiding-clock-bound.md) supplies a different
  arbitrary-threshold construction for every `B≥1`. Its correlation is
  globally coherent and has depth at most one, while both the attaining
  protocol's environment and its measured witness remain standard.

An answer to the stronger-topology question must specify which of these correlation requirements
it uses. Nonvacuity does not upgrade per-model coherence to global causal
monotonicity.
