# Zero budget: topology-dependent optimal depth

At correlation budget zero, the best good-case delivery depth depends on the
topology: four in the worst topology, two on a star, and exactly three on a
three-participant principal topology. The original HBB4 rules have ordinary and
hiding completion on every finite topology with constant total correlation, and a
value-asymmetric protocol shows that hiding completion alone does not forbid an
individual depth-three delivery on the two-out-of-three topology.

## The zero-budget conclusion

Four is the sharp worst-topology guarantee for the two-value problem. It is not
the optimum on every topology. In the star whose minimal quorums are `{0,1}`
and `{0,2}`, `EnvOK` with constant total correlation is equivalent to participant
`0` being sequential. `TopologyDepth.Star.exact` gives one correct protocol with
hiding completion, the original `ThyLive`, and depth-two honest quorum-only
single-proposal deliveries for every value and designated quorum member.
`AfterProposal` excludes depth below two. `Star.at_depth` also gives every exact
depth at least two, including the requested depth three. The source may be
chosen from the quorum other than the deliverer, as in `GoodCase`.
[Protocol](../ModalDistribution/LowerBound/TopologyOptimum/TopologyDepth.lean) ·
[Environment and exact depths](../ModalDistribution/LowerBound/TopologyOptimum/ZeroBudgetStar.lean)

This protocol selects a participant but no application value. `Permutation.star`
proves invariance of executions, environment and fairness under every value
permutation, leaving learner identifiers fixed. The early events use the
external slow-delivery symbol, and every possible view fails the original fast
echo test. Thus this answer does not rely on the distinguished-value exception
below. [Value symmetry](../ModalDistribution/LowerBound/TopologyOptimum/TopologyDepthSymmetry.lean)

There is also a topology whose **minimum is exactly three**, not merely an
execution of depth three: three participants, total constant correlation, and
the principal quorum `{0,1}` for every learner. The explicit echo protocol serves
all targets within three. The lower bound uses participant `2` as deliverer in
the eligible superset quorum consisting of all three participants and excludes
depth two for arbitrary competing protocols. Thus each value in the zero-budget
set `{2,3,4}` is realized as an instance optimum.
[Principal.optimum_three](../ModalDistribution/LowerBound/TopologyOptimum/PrincipalTopologyOptimum.lean)

A separate `HubFast` construction also attains two on the star while retaining
the original fast-delivery contracts, arbitrary proposed values, a finite
protected learner pool and the exact original environment with individual
budgets. It restricts hub echoes to agree with earlier hub endorsements. It has
actual fast-delivery witnesses; the statement above that no view passes the
fast echo test concerns only the slow-only `TopologyDepth.Star` protocol.
[HubFast.Star.combined_budget and actual_fast](../ModalDistribution/LowerBound/TopologyOptimum/HubFastStar.lean)

The rest of this note proves two results on the two-out-of-three topology
`Tri`. Both protocol constructions are kernel-checked.
[`ZeroBudgetCompletion.lean`](../ModalDistribution/LowerBound/HBB4Analysis/ZeroBudgetCompletion.lean)
proves original HBB4 ordinary and hiding completion for every finite topology
with constant total correlation, including `Tri`. Its concrete finite instance
is `HBB4.ZeroBudget.CompletionConstruction.triProtocol`.
[`AsymmetricProtocol.lean`](../ModalDistribution/LowerBound/HBB4Analysis/AsymmetricProtocol.lean)
contains the value-asymmetric protocol, unbounded-ballot safety and recovery,
`protocol_correct`, `protocol_hiding`, and the fair `fair_depth_three` witness,
in namespace `Asymmetric`. The vote-uniqueness lemmas are in
[`B0Analysis.lean`](../ModalDistribution/LowerBound/HBB4Analysis/B0Analysis.lean).

The two results have different scopes:

1. With finite participant and value sorts and a faithful event vocabulary,
   the original budget-zero HBB4 rules admit both ordinary and hiding
   completion on the constant-correlation three-acceptor topology.
2. The five abstract protocol properties, even together with
   `HidingCompletion`, do not forbid every individual depth-three delivery
   on that topology. A protocol with one distinguished value can have such a
   delivery. The fairness of this counterexample is defined semantically;
   this note does not establish an implementation whose only progress
   assumption is the original HBB4 forward rules or an operational condition
   equivalent to `ThyLive`.

The second result does not refute the two-value theorem
`one_round_impossible`. It also does not refute an existential lower bound
using some other topology.

## 1. HBB4 completion on `Tri` at budget zero

### 1.1 Precise assumptions

Let the participant and value sorts be finite. Let `x`, `y`, and `z` be
distinct participants. Every learner has the quorum system whose minimal
quorums are `{x,y}`, `{x,z}`, and `{y,z}`. Correlation is `κTop`: every pair
of learners is correlated at every participant and prehistory. Every learner's
decision budget is zero.

Use the canonical HBB4 event vocabulary: proposal, echo, each vote rank, slow
delivery, and fast delivery have distinct event symbols. In particular,
different vote ranks have different symbols. This qualification matters:
`HBB4.DistinctSymbols` by itself distinguishes only proposals from the other
symbols. If a delivery symbol were also a higher-rank vote symbol, adding a
delivery could impose an additional backward voting obligation. The proof
below does not assume such identifications.

Let `M` satisfy the original `BackwardRules` and `Env`, with this topology and
correlation. Choose any set `Live` of participants sequential in `M.history`.
For hiding completion, also choose `Vis` as in
`Protocol.HidingCompletion`: it is downward closed on the original history
and includes every original world whose participant belongs to `Live`.
Write `V` for the original history restricted to `Vis`.

We construct `M'` with the original history as a subset, exactly `Live` live
at every time, no new proposals, and no new world at a non-live participant.
Every new world observes, among the original worlds, only members of `Vis`.
It satisfies the original `BackwardRules`, `ForwardRules`, `ThyLive`, and
`Env`.

### 1.2 Safety facts available before completion

`EnvOK` on this topology with `κTop` forces each of `x,y,z` to be sequential.
For example, choose `{x,z}` and `{y,z}` in the correlation-sequentiality
condition; their only common participant is `z`. The other two choices give
sequentiality of `x` and `y`. Conversely, their sequentiality implies
`EnvOK`, as proved by `Tri.envOK_of`.

There are two relevant value-uniqueness facts, both valid before anybody is
designated live:

* All votes in the history, at arbitrary ranks and for arbitrary learners,
  have one value. This is `HBB4.ZeroBudget.votes_agree`.
* An echo certificate for a value agrees with every vote in the history.
  This is `HBB4.ZeroBudget.echo_certificate_agrees_vote`, with the certificate
  lifted to the final history when necessary.

For the first fact, erase the live designation, obtaining a complete HBB4 VM
with vacuous forward rules and liveness theory. Constant total correlation
gives realized depth zero. Two differently valued votes would yield a strict
depth chain of length at least one, contradicting that depth. The second fact
uses a causally minimal vote. Its origin must be an echo certificate: a
transfer predecessor would be an earlier vote in the same, total correlation
row. Two echo certificates have a sequential common signer and therefore
equal values by `EchoNE`.

Consequently a requested new rank-zero vote is compatible with every prior
vote whenever its trigger is an echo certificate or an observed rank-zero
vote. The ten-world finite-fuse counterexample to fair completion of the
original rules at positive budget (see [depth-gap.md](depth-gap.md)) depends on
two different vote values made possible by a correlation-row change; that
situation cannot arise here.

### 1.3 Finite saturation of the visible history

Retain the original history unchanged. Build a separate visible extension,
initially `V`. Each new world has as its strict past the entire current
visible extension. The final global history is the union of the unchanged
original history and the visible extension.

This operation preserves hereditary transitivity. It also preserves global
sequentiality of every live participant: every old world of that participant
already belongs to `V`, and every new world follows all of them. Non-live
participants perform no new world. Thus the three acceptors remain sequential,
`EnvOK` remains true, and all correlation rows remain constant. The realized
depth stays zero.

At each stage, first add a layer of null worlds, one for each live
participant, each observing the full current visible history. If a forward
obligation is unsatisfied in the union with the original history, add its
required event as follows:

* **Echo.** If the participant already has any echo, the existential
  consequence of `Echo!` is satisfied. Otherwise choose a proposal witnessed
  by the trigger and add its echo. The triggering world is live, hence
  visible, so that proposal belongs to the new world's past. There is no
  earlier echo by this participant, so `EchoNE` holds.
* **Vote from echoes.** A trigger has an echo certificate of `v`. Preserve
  that certificate in the new past and add `Vote_0(l,v)`, unless that exact
  event label has already been performed by this participant. The second
  value-uniqueness fact shows that every existing vote has value `v`.
  `Vote0?` holds by the certificate, and `VoteNE` has no differently valued
  prior vote to constrain.
* **Vote from a vote.** A `Vote0V!` trigger observes a decision-rank vote,
  which here means a rank-zero vote of `v`. All correlations hold at every
  time. Preserve the observed vote and add `Vote_0(l,v)` if needed.
  The first value-uniqueness fact excludes every conflicting prior vote;
  `Vote0?` permits the transfer.
* **Higher votes.** There is no forward obligation: its premise requires
  `n < 0`.
* **Slow delivery.** Preserve the triggering rank-zero certificate and add
  the corresponding slow delivery if that participant has not already
  performed it.
* **Fast delivery.** Preserve the triggering sequential-echo condition and
  add the corresponding fast delivery if needed. This condition persists
  along history inclusion: a participant sequential in the larger past was
  sequential in the smaller past, and its witnessing echo remains present.

All triggers that matter are worlds of live participants. Every such old
world and all its predecessors belong to `V`; all new worlds are visible by
construction. Thus each required justification is available without observing
a hidden original world.

Each iteration with an unsatisfied obligation adds a label not already
performed by that participant. The only new non-null labels are echoes,
rank-zero votes, slow deliveries, and fast deliveries. With `p` participants
and `v` values/learners, there are at most

`p * (v + 3 * v * v)`

such participant-label pairs. Therefore the process terminates after finitely
many label additions and at most one more observation layer than label
additions. The original history may contain arbitrarily high vote ranks;
they are fixed and do not enlarge the set of new labels.

At termination the original forward rules hold. The last observation layer
is relevant: it ensures that every live participant has already performed a
world observing every visible non-null event before the process stops.

### 1.4 Completing the Knowledge axioms

Append two further null layers over the completed visible history. Mark
exactly `Live` live at every prehistory. `LiveAlways` is immediate, and
`LiveSeq` follows from preserved sequentiality.

For the restricted Knowledge bodies, every live witness in the final global
history can be replaced by an appropriate witness observed by the second
null layer:

* An event-atom witness by a live participant is an original visible world
  or an added non-null world.
* If a live world satisfies `K E`, the actual `E` witness is a predecessor
  of that world and therefore visible. The first null world of the same
  participant observes `E` and satisfies `K E`.
* If a live world satisfies `Q_l E`, every event witness in the quorum
  certificate is visible. The first null world of the same participant
  satisfies `Q_l E`.

These replacements preserve the participant used by the outer quorum
modality. Hence they work for every outer learner list, not just empty or
singleton lists. The second null world of each live participant observes all
replacement witnesses. This proves both Knowledge schemes. It is the visible
history version of the two-layer argument in `ObservationClosure.lean`.

The extra null layers do not invalidate forward closure. They add no event
atoms and do not change which participants are sequential in the current
visible history. Every forward guard true at a new null world was already
true at that participant's final full-view null world from the saturation
stage: proposal observation, echo certificates, vote certificates, the
constant correlation condition, and sequential echoes depend on unchanged
non-null evidence and unchanged sequentiality. `UoO` likewise depends only
on that vote evidence and constant correlation. Historical triggers were
already discharged.

Thus the resulting `M'` is the required fair hiding completion. Taking all
original worlds visible gives ordinary `Completion`. This establishes the
closure claim specifically for the finite, constant-correlation `Tri`
environment at zero budget and the faithful vocabulary stated above.

## 2. A single depth-three delivery is compatible with hiding completion

### 2.1 Claim and exact model

Take exactly three participants `A = {x,y,z}`, two values/learners
`V = {0,1}`, and the same two-out-of-three quorum system for every learner.
Correlation is constantly total. The distinguished value is `0`.

There is a protocol in the sense of `Statement.lean` which is correct,
satisfies `HidingCompletion`, and has an honest `{x,z}`-only delivery of `0`
at depth three satisfying `AfterProposal`. In that delivery's cone, `y`
does not act, `x` observes no world of `z`, and `z` does not act first.

Use the following disjoint event constructors. Natural numbers are encoded
in event symbols, as vote ranks are encoded in HBB4; value arguments remain
in the existing finite value sort.

```haskell
data Event
  = Propose Value
  | UnusedEcho Value
  | UnusedVote NaturalBallot Learner Value
  | Prepare PositiveBallot
  | Promise PositiveBallot
  | Request PositiveBallot Value
  | Accept NaturalBallot Value
  | Deliver Learner Value
```

The abstract protocol's proposal and delivery symbols denote `Propose` and
`Deliver`. Its echo and vote symbols denote `UnusedEcho` and `UnusedVote`,
which are forbidden by the local rules. The abstract correctness properties
do not require these auxiliary symbols to be used. Internal acceptances use
the distinct `Accept` constructor. Null worlds are always permitted.

Assign each positive ballot a unique participant owner, with unboundedly many
ballots owned by each participant. For example, `owner(n) = (n-1) mod 3` in
the order `x,y,z`.

For a world `w`, the *own past* is the set of worlds `t` with `t ≪ w` and
`t.place = w.place`. Every test below is a test of `w`, its strict causal
past, or a predecessor world's strict causal past. No test reads the global
history beyond these predecessors.

### 2.2 Complete local rules

**Proposal:** `Propose(v)` is always permitted, at any participant and with
any past.

**Prepare:** `Prepare(n)` is permitted only at `owner(n)`.

**Promise:** `Promise(n)` at `q` requires an observed `Prepare(n)`. Every
`Promise(m)` or `Accept(m,u)` in `q`'s own past must have `m < n`. The
accepted votes reported by this promise are precisely the `Accept(k,u)`
worlds in its own past. Their ranks are all below `n`.

**Positive request:** `Request(n,v)` is permitted only at `owner(n)`, and
only if no earlier `Request(n,u)` for any `u` is in that participant's own
past. It must observe one `Promise(n)` from each member of some quorum `Q`.
Form the finite set `R` of accepted votes in the own pasts of these selected
promise worlds. If `R` is nonempty, `v` must be the value of a member of `R`
with maximal ballot. If `R` is empty, an actual `Propose(v)` must be in the
request's causal past. No other positive request is permitted.

**Initial acceptance:** `Accept(0,v)` requires `v = 0`, an observed
`Propose(0)`, and no positive-ballot promise or acceptance in the acceptor's
own past.

**Positive acceptance:** `Accept(n,v)`, for `n > 0`, requires an observed
`Request(n,v)`. Every promise and acceptance in the acceptor's own past must
have ballot at most `n`.

**Delivery:** `Deliver(l,v)` requires a quorum of `Accept(n,v)` worlds in
its causal past, for one common ballot `n`. It may be performed by any
participant, for either learner.

These are the entire event rules. A malformed argument list, an event at a
forbidden role, or an unused constructor is not permitted.

The numbered recovery rule is the Paxos highest-accepted-ballot rule. The
special initial ballot admits only the distinguished value. The safety
argument below is given explicitly rather than treating an external Paxos
implementation as a proof. The relevant primary reference is Leslie Lamport,
*Paxos Made Simple* (2001), Sections 2.2--2.4:
<https://lamport.azurewebsites.net/pubs/paxos-simple.pdf>.

### 2.3 Executions and environment

`executions` is the set of finite histories in which every non-null world
satisfies the preceding local rule for its event.
The quorum tests in those rules use the fixed two-out-of-three system just
specified, including when the surrounding model has another topology.

`env M` means that `M` has the displayed topology, has `κTop`, and all three
participants are sequential in its history. This is equivalent to requiring
the displayed topology, `κTop`, and `EnvOK`; thus it does not add an
environmental restriction to the hypothesis used by `one_round_impossible`.
Every realized correlation depth is zero.

Local closure holds because each permitted-world test depends only on the
same world tuple and its fixed causal predecessors. If that tuple belongs to
one valid execution, the same local test succeeds in any history to which it
belongs. Proposal freedom holds because existing tuples and their pasts do
not change, and a new proposal has no precondition.

### 2.4 Safety proof

First, there is at most one `Request(n,_)` world for each positive ballot in
an environment execution. Both such worlds would have the same owner.
Sequentiality makes them equal or orders them; the later world in a strict
ordering violates the request's prohibition on an earlier request for that
ballot. Consequently all acceptances at a positive ballot have one value.
All ballot-zero acceptances have value `0` by definition.

Call `(m,u)` *chosen* if a quorum has accepted value `u` at ballot `m`.
We prove that, if `(m,u)` is chosen, every positive request at a ballot
`n > m` has value `u`. Use strong induction on `n`.

Consider `Request(n,v)` and its quorum `Q` of promises. Let `C` be a quorum
that chose `(m,u)`. Choose `q` in `C ∩ Q`. Compare `q`'s acceptance at `m`
with its selected promise at `n`. They are distinct and sequential. The
acceptance cannot follow the promise: acceptance at `m < n` is forbidden
after promising `n`. Hence the acceptance precedes the promise, so it is a
member of the reported set `R`.

Therefore `R` is nonempty. Its maximal ballot `k` satisfies `m ≤ k < n`.
If `k = m`, ballot uniqueness gives value `u`. If `m < k`, any acceptance
at `k` cites the unique request at `k`, whose value is `u` by the induction
hypothesis. The request rule thus requires `v = u`.

Two chosen ballots either are equal, when ballot uniqueness applies, or can
be ordered, when the preceding induction applies. Their values are equal.
Every delivery has a chosen-ballot certificate, so all deliveries, including
deliveries by participants that will later be silent, agree. This proves
the abstract `Agreement` property.

Every acceptance also has a same-valued proposal in its causal ancestry.
For ballot zero this is its local precondition. For a positive acceptance,
follow its request. An empty report set gives the required proposal directly;
a nonempty report set supplies a same-valued acceptance at a strictly lower
ballot, to which induction applies. Hereditary transitivity preserves that
proposal as an ancestor of the request and acceptance. Every delivery
therefore has a same-valued proposal ancestor as well.

### 2.5 Exact fairness definition

Define `Live(M)` using the live predicate at the final history. Let
`HasLiveQuorum(M)` mean that it includes two of the three participants. Let
`LiveObservedProposal(M)` mean that some actual live world observes some
proposal. Let `HasDelivery(M)` mean that some delivery occurs anywhere.

Define the finite completion condition

`Term(M)`:

> If `HasLiveQuorum(M)` and either `LiveObservedProposal(M)` or
> `HasDelivery(M)`, then there is a value `v` such that every live
> participant has performed `Deliver(l,v)` for every learner `l`.

Set

`fair(M) := (M satisfies ThyLive) ∧ Term(M)`.

This is a permitted abstract fairness predicate. `ThyLive` implies
`fair_sequential` and `fair_observes`, by the same projections used in
`HBB4Protocol.lean`.

This definition is a semantic progress requirement. It is not a claim that
`ThyLive` alone forces this Paxos protocol to terminate under every
operational scheduling policy. What matters for the present counterexample
is the constructive hiding-completion proof below: every authorized prefix
and visible set has an extension satisfying this predicate without receiving
any hidden original world.

### 2.6 Completion from every prefix and every permitted visible set

Take any finite environment execution `M`, any `Live`, and any downward-closed
`Vis` including all old worlds of live participants. Restrict the original
history to `Vis`, obtaining `V`. All new worlds will be live and will observe
only `V` and previously added worlds. The final history will retain all
original worlds, including the hidden ones.

If there is no live quorum, add only the observation layers described below.
The antecedent of `Term` is false.

Suppose there is a live quorum `Q`. If `V` has no proposal, it also has no
acceptance, by proposal provenance and downward closure. There cannot be any
delivery in the original global history: its acceptance quorum would meet
`Q` in a live participant, whose acceptance and proposal ancestry would then
belong to `V`. In this case add only observation layers. No live world can
observe a proposal, so the antecedent of `Term` again remains false.

Otherwise choose a participant `p ∈ Q` and a positive ballot `n` owned by
`p` larger than every ballot mentioned in the finite visible history `V`.
Such an `n` exists. Every old world of `p`, and every old promise and
acceptance of each member of `Q`, is visible because these participants are
live. Thus this visible bound suffices for every new local rule, including
the prohibition on reusing `p`'s request ballot. No choice depends on a
hidden original world or its ballot label.

Perform the following finite sequence, with every event observing the entire
current visible extension:

1. `p` performs `Prepare(n)`.
2. Each member of `Q` performs `Promise(n)`. Its old promise and acceptance
   ranks are below `n`, so this is permitted.
3. `p` performs `Request(n,v)`, selecting the highest reported accepted value,
   or, if no acceptance is reported, selecting any proposal in `V`.
   No request at `n` by its owner existed previously: that owner is live,
   so any such world would have been visible.
4. Each member of `Q` performs `Accept(n,v)`. Its new promise is exactly
   `n`, and no greater promise or acceptance has been added.
5. Every live participant performs `Deliver(l,v)` for every learner `l`,
   using the quorum of new acceptances.

All local rules hold. Original live worlds belong to `V`, so the new worlds
follow every old world of their own participant and preserve sequentiality.
Silent participants add nothing. The environment is preserved. The global
safety proof applies to this union history; hence, if a hidden old delivery
existed, its value is necessarily the chosen `v`.

There are finitely many live participants and learners, so step 5 is finite.
No proposal is added. The original topology and correlation are retained,
and exactly the prescribed participants are marked live at every time.

Finally add two null layers, each with one world for every live participant.
They observe the completed visible extension and the preceding null layer.
The same witness replacement argument as in Section 1.4 establishes all
restricted Knowledge axioms despite the hidden original worlds: every actual
live witness and all its causal predecessors belong to the visible extension.
There are no operational forward rules here for null worlds to activate.
`LiveAlways` and `LiveSeq` hold as before.

If a live quorum exists and a live observed proposal or any delivery exists
in the resulting history, the construction used steps 1--5, and all live
participants delivered the same value for every learner. Thus `Term` holds.
This proves hiding completion for every permitted `Vis`. It also proves
ordinary fair completion, including its no-new-proposals clause, by taking
all original worlds visible.

### 2.7 The two liveness properties

For Liveness 1, a live quorum and a live observed proposal activate `Term`.
Every live participant delivers its common value `v`. Proposal provenance
and the premise that the proposed value is unique imply that `v` equals the
value required by Liveness 1.

For Liveness 2, an existing delivery and a live quorum activate `Term`.
Its common delivered value equals that existing delivery's value by
Agreement. This argument includes the case where the original deliverer is
silent and every one of its own worlds is hidden. Recovery uses acceptance
evidence from the quorum intersection, rather than requiring the hidden
delivery itself to arrive.

Thus this is a correct abstract protocol with all five closure/fairness
properties and `HidingCompletion`.

### 2.8 The shallow execution

The following history satisfies every local rule:

| World | Participant | Event | Strict past |
|---|---|---|---|
| `p` | `x` | `Propose(0)` | empty |
| `a` | `x` | `Accept(0,0)` | `{p}` |
| `b` | `z` | `Accept(0,0)` | `{p}` |
| `d` | `z` | `Deliver(l,0)` | `{p,a,b}` |

The causal depths are respectively `1,2,2,3`. The delivery uses only the
quorum `{x,z}`. Its cone is honest. Both worlds of its delivering participant
`z` have proposal `p` strictly in their past, so `AfterProposal` holds. `y`
does not act, and the worlds of `x` have no `z` predecessor. The constant
correlation depth is zero.

Apply the proved completion construction with `Live = {x,z}` and all four
worlds visible. The resulting fair execution retains this exact delivery
world and its depth, marks its deliverer live, has a live quorum, and still
has the unique proposed value `0`. Thus the shallow witness also occurs in
a completed execution with the Happy Termination antecedent.

Only value `0` has the initial-ballot rule. A delivery of `1` must use a
positive acceptance, which follows a request, which follows a promise,
which follows a prepare. Thus a value-1 delivery cannot have depth three.
This asymmetry is why the example does not contradict
`one_round_impossible`, whose conclusion compares two different shallow
delivered values.

## 3. Consequences for the open questions

The finite constant-correlation case does not inherit the HBB4 completion
counterexample at positive correlation depth. Section 1 gives a completion
construction for the original zero-budget rules under the stated finite-sort
and faithful-vocabulary assumptions.

A universal single-delivery strengthening of the three-acceptor result is
false under the five abstract properties plus `HidingCompletion`: Section 2
supplies a value-asymmetric counterexample. A theorem using value symmetry,
or requiring the same shallow behavior for every value, would have a
different hypothesis and is not refuted by this example.

The zero-budget one-fuse topology has a separate structural obstruction:
its distinguished quorum is a singleton, so no quorum-only world can satisfy
`AfterProposal` at any depth. A causally minimal world of its cone is at the
delivering participant, whereas `AfterProposal` requires an earlier proposal
for every world of that participant. This is kernel-checked as
`BudgetDepth.no_afterProposal_singleton` and
`BudgetDepth.no_afterProposal_one_fuse` in
[`BudgetDepth.lean`](../ModalDistribution/LowerBound/HBB4Analysis/BudgetDepth.lean).
The three-acceptor witness above uses a two-member quorum and avoids that
obstruction.

The phrase "fairness no stronger than `ThyLive`" has no defined predicate on
`Protocol` in the formal statements. It must not be used to claim that the
counterexample settles a stronger operational model. Likewise, disproving a
bound on this topology does not disprove the existence of a different
topology with that bound. Those are separate quantifiers.

For the broader literal abstract model with full observation of silent
participants' events, [`early-delivery-scope.md`](early-delivery-scope.md)
gives a general depth-`B + 3` construction for finite topologies with
participant-independent correlation determined solely by sequentiality.
That different fairness assumption is stated explicitly there.
