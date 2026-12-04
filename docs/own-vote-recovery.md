# A fuse protocol with local voting permission and one recovery rank

On every finite fuse topology with `D ≥ 2` and budget `B = D-1`, a protocol
using only the original `ThyLive` communication delivers on its main quorum at
depth `B+3`, one less than HBB4's `B+4`. It satisfies Agreement, both
termination properties, and ordinary and hiding completion.

The full protocol, ordinary and hiding completion, Agreement, both termination
properties, and exact-depth witnesses are kernel-checked in
[`OwnVoteRecovery.lean`](../ModalDistribution/LowerBound/Recovery/OwnVoteRecovery.lean)
and [`OwnVoteWitness.lean`](../ModalDistribution/LowerBound/Recovery/OwnVoteWitness.lean).
The finite headline theorems are `HBB4.OwnVoteRecovery.finiteProtocol_correct`,
`finiteProtocol_hidingCompletion`, and `finite_depth_tight`. The construction
uses the original restricted `ThyLive` communication schemes.

For every finite fuse topology with `D ≥ 2`, write

\[
B=D-1,\qquad r=D-2=B-1.
\]

The protocol below delivers from rank-`r` certificates, permits voting only
by members of the learner's minimal quorum, and requires the hub to follow
the matching fuse through rank `r`. It has one additional recovery rank
`B`, at which the hub may vote directly from its certificate. Its honest
main-quorum delivery has depth `r+4=B+3`.

Fairness comprises `ThyLive`, a null final world at each live participant,
and local action obligations tested at that participant's final actual
view. It requires no observation of silent participants' events beyond
what the original Knowledge axioms imply. The proof below does not reuse
the false completion assumption for the original historical-`UoO` rules.

## 1. Exact protocol

Fix finite participant and value/learner sorts and parameters `π` from
[`Topology.lean`](../ModalDistribution/LowerBound/FuseLowerBound/Topology.lean), with `π.D=D`.
Use its topology `T` and correlation function `κ`. Write `c` for the hub,
`qi` for fuse `i`, `L` for the main learner, and `Li` for its side learners.
Every other learner has minimal quorum `{c}` and correlates only with itself.
Fix one such learner `O=π.g(D+1)`.

Use the canonical `BudgetDepth.Rounds.signature V`. The permitted non-null
event forms, written as disjoint constructors, are

```haskell
data Event
  = Propose Value
  | Echo Value
  | Vote Natural Learner Value
  | Deliver Learner Value
```

Null worlds are also allowed. `Deliver` denotes the canonical slow-delivery
symbol. Fast-delivery atoms and malformed argument arities are forbidden.
The abstract protocol signature interprets proposal, echo, vote, and
delivery by these forms. Natural ranks are event-symbol indices, as in
the existing HBB vocabulary. All natural vote ranks are permitted by the
backward rules; only ranks `0..B` receive forward obligations.

### 1.1 Executions: complete local rules

Executions are defined for all models, not restricted globally to the fixed
environment. In the following local rules, certificates use the model's
quorum interpretation and correlation uses its correlation interpretation;
the membership and follower restrictions use the fixed `π`. The environment
requires those interpretations to equal `T` and `κ`. Consequently the same
rules define executions even when the environment is false, as required for
the abstract `local_closure` field.

At a world `w=(p,E,h)`, an observed event means an actual world in `h`.
In the fixed environment, an `a`-certificate is equivalently one appropriate
event at every participant in `base(a)`: the topology is principal, with
every quorum a superset of that base.

* `Propose(v)` is unrestricted.
* `Echo(v)` observes `Propose(v)`. Every own-past echo has value `v`.
* `Vote(0,a,v)` observes either an `a`-echo certificate of `v`, or any
  `Vote(m,b,v)` with `κ(p,h,a,b)`.
* `Vote(n+1,a,v)` observes an `a`-certificate of `Vote(n,a,v)`.
* Every `Vote(n,a,v)` is at `p ∈ base(a)`.
* If a vote is at `c`, targets `Li`, and has `n ≤ r`, it observes an actual
  `qi : Vote(n,Li,v)` world. No follower condition is imposed for `n > r`.
* Every `Vote(n,a,v)` obeys the original `VoteNE`: for each own-past
  `Vote(n,b,u)` with `u≠v` and `κ(p,h,a,b)`, the past has a
  `Vote(m,k,v)` with `m>n` and `κ(p,h,a,k)`.
* `Deliver(a,v)` observes an `a`-certificate of `Vote(r,a,v)`.

There are no other restrictions. These conditions refer only to the acting
world, its exact strict past, the model's topology and correlation function,
and the fixed `π` voter roles. The echo and vote rules are the corresponding
rules of
[`ThyHBB4C/Axioms.lean`](../ModalDistribution/Examples/ThyHBB4C/Axioms.lean).

The protocol's environment is exactly the fixed `T,κ` together with
`EnvOK`, `Coherent`, and `DepthLE B`. On this fuse topology, `EnvOK` implies
that `c` and at least one fuse are globally sequential; conversely those
conditions imply `EnvOK`. The fixed `κ` is coherent, and `EnvOK` implies
`DepthLE(D-1)`. These are the existing `Params` environment and depth
theorems in `Topology.lean`.

### 1.2 Fairness: terminal local views

Require `ThyLive`. For each participant `p` live at the end, also require a
greatest actual world `τp` at `p`, with event `†`. Precisely, `τp` belongs
to the history, has participant `p`, and every other actual world at `p`
strictly precedes `τp`. Define the terminal local view as `Hp=τp.time`.
Thus `Hp` includes every own non-null world, and everything observed by any
earlier world at `p`. This view need not include silent participants' worlds.

For `p,a,v,n`, define `OwnPermit(p,a,v,n)` by the exact `VoteNE` test in
`Hp`: every own rank-`n` differently valued vote for a locally correlated
learner is outranked by an observed same-valued vote for a locally
correlated learner. This tests one prospective rank `n`, not every rank and
not other participants' conflicting votes.

Fairness requires the following finite saturation property at each live
participant's `Hp`:

* If `p` has no echo and observes a proposal of `v`, it has performed an
  echo of some observed proposed value. Equivalently, when testing the
  individual echo actions, an eligible missing `Echo(v)` is forbidden.
* For each `0 ≤ n ≤ B`, if `Vote(n,a,v)` satisfies all the backward
  prerequisites above at `(p,Vote(n,a,v),Hp)`, including membership,
  `OwnPermit`, and the applicable follower condition, then `p` has already
  performed that vote label.
* If `Hp` has an `a`-certificate at rank `r` for `v`, then `p` has performed
  `Deliver(a,v)`.

For the echo bullet the exact condition is: if any proposal is observed,
some echo is already present; an absent particular echo is not required
once another echo has been performed. In the saturation construction, echo
eligibility includes the absence of every own echo.

These are local action obligations in addition to `ThyLive`. They do not
require a live participant to observe any specified silent world. Section 6
proves completion while every permitted hidden original world stays hidden.

## 2. Rank-`r` certificates already agree

We first prove a safety lemma independently of the additional membership
and follower rules.

**Certificate lemma.** Suppose the HBB echo and vote backward rules hold on
the fuse topology and `maxDepth(a) ≤ B` for every learner. Two rank-`B-1`
certificates for finally correlated learners have the same value.

The direct checked proof is
`CertificateSafety.conflict_certificates_strict_depth`: two differently
valued rank-`r` certificates in one correlation row force a strict depth
chain of index `r+2`. Its argument is as follows.

At the observer `w`, choose a causally minimal certificate for each value
among certificates whose learner is in the anchor's row at `w`. The chosen
certificate observers may equal `w`. Their quorums intersect at a participant
sequential at `w`. Choose that participant's rank-`r` votes, one from each
certificate. The two values differ, so the votes are distinct and ordered.
Write `e ≪ f` for their order, with value `v` at `e` and value `u` at `f`.

Causal monotonicity keeps both certificate targets correlated at `f`.
`VoteNE` at `f` therefore supplies an observed rank-above-`r` vote for `u`,
whose learner `k` is correlated there. If `k` were still in the anchor's
row at `w`, this higher vote would supply an earlier rank-`r` certificate
for `u`, contradicting the chosen certificate's causal minimality. Thus
`k` belongs to the row at `f` and is lost by `w`.

At `f`, the earlier rank-`r` vote for `v` and the higher vote for `u` give
a strict chain of index `r+1` by the existing vote-conflict theorem.
Appending `w` adds the strict row decrease just identified, giving index
`r+2`. This contradicts `maxDepth ≤ B=r+1`. The resulting checked agreement
statements are `CertificateSafety.certificates_agree_in_row` and
`certificates_agree_at`. They hold on arbitrary topologies under their
stated VM and correlation assumptions.

There is no circular appeal to the original delivery threshold or original
fairness. To apply the VM lemmas to this voting fragment, choose a rank `K`
larger than every rank label in the finite history. Interpret the auxiliary
HBB slow and fast delivery symbols as the absent symbols `Vote_K` and
`Vote_(K+1)`, keep its proposal, echo, vote, and correlation symbols unchanged,
and set its auxiliary learner budget to that learner's actual `maxDepth`.
The auxiliary delivery premises are false, the original echo and vote
backward rules still hold, and the depth environment is immediate. Mark
nobody live, making the original forward rules and `ThyLive` vacuous.
`Coherent` supplies the remaining environment and monotonicity assumptions.
This constructs the VM required by the safety lemmas. It changes neither
the history nor any echo/vote interpretation.

The canonical versions of this reduction are checked as
`CertificateSafety.auxiliaryVM`, `auxiliary_causalMonotone`, and
`certificates_agree_of_backward` in
[`CertificateSafety.lean`](../ModalDistribution/LowerBound/HBB4Analysis/CertificateSafety.lean).
In particular, the original low delivery threshold need not dominate the
realized depth. Only the unchanged echo and vote rules enter this argument.

The same lemma applies at any actual local view `h`. Restrict the history to
`h`, retaining its stored tuples and their pasts. Backward validity, `EnvOK`,
and coherence restrict; every depth chain there is also a chain in the full
history, so its depth bound remains `B`. Thus two rank-`r` certificates
observed together and correlated at that view agree, even if their learners
later disconnect.

Since every `Deliver` has a rank-`r` certificate, Agreement follows.

### 2.1 Two consequences of the strict conflict-depth theorem

The checked theorem
`ThyHBB4C.VM.conflict_yields_strict_depth_chain` states that observed,
differently valued votes of ranks at least `n`, in one observer's correlation
row, give a strict ending chain of index `n+1`; see
[`VM.lean`](../ModalDistribution/Examples/ThyHBB4C/VM.lean).
It uses only the echo/vote rules and the correlation assumptions. The
absent-vote-symbol delivery interpretation and empty live designation just
described make it applicable here.

**A full-depth row cannot shrink.** If an actual world `w` observes
different values at ranks at least `r` in its anchor row, the theorem gives
a chain of index `r+1=B` ending at `w`. If any member of that row were lost
at the final history, causal monotonicity would make that a strict row
decrease. Appending a final world to the chain gives index `B+1`, contrary
to the budget. Therefore the anchor row at `w` equals its final row. This
is `OwnCompatibility.row_eq_after_conflict`.

**A higher vote gives a decision certificate.** Any vote at rank `m≥B`
observes a rank-`r` certificate for the same learner and value.
For `m=B=r+1` this is its immediate prerequisite. For larger `m`,
choose a vote from the nonempty predecessor certificate and repeat until
rank `B`. All selected predecessors remain in the original vote's past by
hereditary transitivity.

## 3. What the original Knowledge axioms disseminate

The proof needs the signer of a vote, not only its event label. This does
not require a new observation assumption on this topology.

For `qi`, the outer learner list `[L,Li]` has minimal-quorum intersection
`{qi}`. For the hub, `[O]` has minimal quorum `{c}`. If a live `qi` or `c`
has performed event atom `E`, the diamond Knowledge axiom with this selector
list and body `E` implies that every live observer eventually observes an
actual `E` world at that same participant. In the antecedent, that signer
belongs to every allowed quorum intersection. In the consequent, choose
the minimal quorums: the witness must be the sole intersection member.
This uses only the existing event-body scheme, with its unrestricted outer
learner lists.

All such eventual observations lie in the observer's terminal local view:
the witnessing actual world either precedes its greatest null world, or is
that null world. Its strict past is consequently a subset of the terminal
view.

We also use two other existing Knowledge consequences:

* If every member of a live quorum has performed `E`, every live participant
  eventually observes an `E` certificate for that learner. This is the box
  Knowledge scheme with body `E`.
* If a live participant observes a proposal, every live participant
  eventually observes that proposal. Use the diamond scheme with body
  `K E` and flatten the two causal-predecessor steps by transitivity.

These are instances of the restricted theory in
[`ThyLive.lean`](../ModalDistribution/Examples/ThyLive.lean), not assumptions
about silent participants.

## 4. Local voting permission after a main certificate

Assume a global main-learner certificate for value `v` at rank `r`, and
that target `Li` has a live quorum. Thus `c` and `qi` are live, and `qi`
is globally sequential. In particular, `L` and `Li` correlate at every
possible time.

### 4.1 Permission at the live fuse

The source certificate includes an actual `qi : Vote(r,L,v)` world `e`.
Since `qi`'s greatest world is null, `e` lies in its terminal view. For
every rank `n<r`, this observed vote is a higher same-valued witness for
every prospective `Vote(n,Li,v)` switch.

At rank `r`, take any differently valued own vote `f` relevant to the
permission test. Membership restricts `qi`'s vote targets to `L` and `Li`,
which remain finally correlated. Sequentiality orders `e` and `f`; they
cannot be equal because their values differ.

If `e ≪ f`, the `VoteNE` rule at `f` supplies an earlier vote for the
value of `f` at rank at least `B`, correlated there with `f`'s target.
At `f`, the earlier vote `e` and this higher witness have different
values and lie in the `L` row. The full-depth-row consequence in Section
2.1 says this higher witness's learner remains finally correlated with `L`.
Its rank-`r` certificate then contradicts the source certificate by Section
2. Hence this ordering is impossible.

If `f ≪ e`, apply the same argument to the switch at `e`. `VoteNE` supplies
a rank-at-least-`B` vote for `v` in `e`'s past. The full-depth-row consequence
says its learner remains finally correlated with `L`, and therefore with
`Li`. This witness belongs to the terminal view, and the final correlation
persists backward to that view. It supplies exactly the witness required
by `OwnPermit(qi,Li,v,r)` for `f`.

Doing this for each conflicting own vote establishes permission at every
rank `0..r`. It also handles old main-learner orphan votes: no assumption
that an old conflict already targeted `Li` is made. The checked statements
are `own_conflict_has_prior_higher_support` and
`admissible_local_of_own_support` in `OwnCompatibility.lean`.

### 4.2 Permission at the hub, including hidden row losses

By the signer-specific Knowledge consequence, the hub's terminal view
observes `qi`'s rank-`r` vote for `(L,v)`. It therefore has permission at
every rank below `r` by strict outranking.

Suppose its rank-`r` permission were blocked by an own differently valued
vote for a learner `a` locally correlated with `Li`. Membership excludes
`a=L`; local correlation excludes independent learners. Hence this is a
side learner, and the follower rule makes the hub vote, together with its
matching fuse predecessor, a rank-`r` certificate for the conflicting value.

The terminal null world observes this conflicting vote and the main vote
for `v`, at the same rank `r`, locally correlated with `L`. Section 2.1
therefore makes its `L` row equal the final `L` row. In particular `a`
is finally correlated with `L`. The conflicting side certificate contradicts
the global main certificate by Section 2.

Thus no such hub blocker exists. This proves local permission: it does not
assume that the hub has learned every globally exposed fuse. If the relevant
exposure were still hidden in this terminal view, it would create the
forbidden additional row change. The checked general lemma is
`OwnCompatibility.admissible_local_of_certifying_own_votes`.

## 5. Correctness

### 5.1 Proposal provenance and Happy Termination

Every echo, vote, and delivery has a same-valued proposal in its causal past.
Prove this by induction on the acting world's causal height. An echo directly
observes its proposal. A rank-zero vote has an echo certificate or an earlier
same-valued vote. A positive vote has an earlier same-valued vote in its
nonempty predecessor certificate. A delivery has an earlier same-valued vote
in its nonempty certificate. Each step decreases causal height.

Under Happy Termination's unique-proposal premise, therefore, every existing
echo and vote has the required value `v`. The observed proposal at a live
participant disseminates by Section 3. At every live participant's terminal
view the echo condition is discharged, so every live participant has echoed
`v`. A live target quorum consequently provides an observed echo certificate
at each live participant's terminal view.

All own voting permissions hold because there are no different vote values.
For main `L`, every live base member can vote at rank zero. For a side
learner, its live fuse votes first; signer-specific Knowledge then supplies
the hub's follower prerequisite, so it votes. For an independent learner
the live hub votes directly. The resulting live quorum certificate is
disseminated by box Knowledge. Repeating the same argument for ranks
`1..r` produces the target decision certificate. Every live participant
then observes that certificate and has delivered by its local delivery
obligation. This is exactly `Protocol.LivenessOne`.

### 5.2 Cascade: target `L`

A live quorum for `L` makes every fuse live, so every fuse is globally
sequential. The main correlation row is consequently constant at every
possible time, with realized depth zero. The strict conflict-depth theorem
at index zero excludes different values in any votes in this row, at any
ranks.

The source certificate for a finally correlated learner includes a live
fuse: for a main source it includes every fuse; for a side source it includes
that side's fuse. Signer-specific Knowledge disseminates its rank-`r` vote
for the delivered value `v`. Every main-base voter therefore observes a
permitted rank-zero transfer, and has no conflicting own vote in the main
row. Local saturation and box Knowledge advance the live main quorum through
rank `r`, and then oblige delivery at every live participant.

### 5.3 Cascade: main source, live side target

For source `L` and target `Li`, Section 4 proves exact local permission at
`qi` and `c` for every rank `0..r`. The live supporting main vote supplies
the initial transfer prerequisite at both terminal views. The fuse's
rank-zero vote is therefore present. Signer-specific Knowledge supplies
the hub's matching-fuse prerequisite, so its rank-zero vote is present.

Both participants are live. Box Knowledge supplies their certificate at
the next rank, and the same fuse-then-hub argument repeats through rank
`r`. All live participants then observe the target certificate and deliver
`v`. No silent source voter or source deliverer must transmit anything.

### 5.4 Cascade: side source, live side target

Let source `Lj` and target `Li` be finally correlated. Their live target
quorum includes `c`. The source certificate includes a hub rank-`r` vote
for `v`; the hub's terminal view observes its own vote and, by the follower
rule, the matching source-fuse predecessor. Thus it observes the complete
source certificate, even when `qj` is silent.

The hub has permission to cast `Vote(B,Lj,v)`. Its positive-rank prerequisite
is this certificate, and the follower restriction stops at `r`. To check
`OwnPermit` locally, suppose there were an own rank-`B` vote of another
value for a learner locally correlated with `Lj`. That positive vote has
a rank-`r` certificate in its past. Both certificates are in the terminal
view and correlated there, contradicting the local version of Section 2.
Hence the recovery vote is present by saturation. The checked local guard
lemma is `OwnCompatibility.admissible_above_certificate`.

Signer-specific Knowledge using `[O]` makes every live participant observe
an actual hub recovery vote. Its rank `B` strictly exceeds every target
rank `0..r`, and its learner `Lj` remains correlated with `Li` at every
possible time because they are finally correlated. It therefore supplies
every own-permission witness needed for target voting. It also supplies
the rank-zero transfer prerequisite. The same fuse-then-hub induction now
produces the target decision certificate and delivery at every live
participant.

### 5.5 Cascade: independent target

An independent target correlates only with itself. Its live quorum contains
the hub. Its source decision certificate is therefore already a live hub
vote at rank `r`. Box Knowledge for its singleton hub quorum makes every
live participant observe that certificate, and the local delivery rule
gives the required deliveries.

These cases exhaust the fuse topology's correlation classes. Together with
Section 2 they prove `Protocol.Correct` for the protocol just defined.

## 6. Ordinary and hiding completion

Let an arbitrary finite prefix satisfy the execution and environment rules.
Choose any `Live` subset of its sequential participants. For hiding
completion, let `Vis` be any permitted downward-closed set including every
old world at a member of `Live`. Let `V` be the old history restricted to
`Vis`. Keep the old global history unchanged and extend `V` separately.
Every new world has the entire current visible extension as its strict past,
and is at a member of `Live`. The final global history is the union of the
unchanged old history with this visible extension.

This union preserves hereditary transitivity and every old exact tuple.
It preserves global sequentiality of every live participant because all
that participant's old worlds are already visible and precede every new
world. No non-live participant acts. Consequently the hub and at least
one original intact fuse stay globally sequential. The fixed-fuse
environment theorem gives `EnvOK`, coherence, and `DepthLE(D-1)=DepthLE B`
throughout. This uses the fuse environment theorem, not a claim that an
arbitrary hidden-history extension preserves depth.

At any stage, first append two null passes by all live participants, above
the current visible history. Each live participant now has a greatest own
null world. All their terminal views have the same non-null evidence and
the same visible sequentiality set; adding null worlds in these passes
does not change either. The full visible history may still omit old hidden
worlds.

If a terminally eligible non-null action is missing at its participant,
append that action above the full visible history, followed by two more
null passes. Its positive prerequisites, exact own-permission test, and
follower test hold in its actual past: the passes added no event atoms and
preserved sequentiality. Its backward rules therefore hold. Old backward
rules persist because old tuples and their strict pasts are unchanged.

Only echo labels, votes of ranks `0..B`, and delivery labels are added.
Their number of possible participant-label pairs is at most

\[
|P|\bigl(|V|+(B+2)|V|^2\bigr).
\]

Each non-null step makes a previously absent pair permanently present.
Thus the process terminates after finitely many such steps; eligibility
need not be monotone. This is the same finite saturation argument proved
as `FiniteSaturation.exists_saturated` in
[`FiniteSaturation.lean`](../ModalDistribution/LowerBound/FiniteHistories/FiniteSaturation.lean).
Old ranks above `B` are allowed and fixed; they do not increase the finite
set of new labels. At termination the exact local action obligations hold
at every greatest null world.

Mark exactly `Live` live at every prehistory. The null passes establish
restricted `ThyLive` even with hidden old worlds. For an actual live witness,
its world and all its predecessors are visible: this follows from `Vis`
for old live worlds and from construction for new live worlds. An `E`
witness is therefore visible. A live `K E` witness can be replaced by the
first-pass null world of the same participant, which observes its visible
`E` witness. A live `Q_a E` witness is replaced in the same way using its
visible certificate. The second pass observes all these replacements.
Their participants are unchanged, preserving every outer quorum list in
both Knowledge schemes. `LiveAlways` and `LiveSeq` follow from the constant
live designation and preserved sequentiality. This is the visible-history
version of the checked argument in
[`ObservationClosure.lean`](../ModalDistribution/LowerBound/FiniteHistories/ObservationClosure.lean).

No proposal is added. Every new world is at a prescribed live participant,
and its old predecessors all belong to `Vis`. The topology and correlation
function remain fixed. This proves `HidingCompletion`; taking every old
world visible proves ordinary `fair_completion`.

The other abstract protocol fields follow directly. `fair_sequential`
is `LiveSeq`. `fair_observes` is the event-body instance of `ThyLive`.
Every execution rule is local to an exact world and its strict past, giving
`local_closure`. Proposals are unrestricted and have a distinct constructor,
giving `propose_free`. These properties use the original definitions in
[`Statement.lean`](../ModalDistribution/LowerBound/FuseLowerBound/Statement.lean) and
[`OneRound.lean`](../ModalDistribution/LowerBound/FuseLowerBound/OneRound.lean).

## 7. The exact good-case depth

Choose different fuses `q1` and `q2`, possible because `D≥2`. Let `q1`
propose `v` at empty past. Let every fuse echo `v` above that proposal.
For each rank `0..r`, let every fuse vote for `(L,v)` above all previous
layers. Finally let `q2` deliver `(L,v)` above the rank-`r` certificate.

Every vote is by a member of `L`'s base. The hub does not act, so the hub
follower condition never applies. Every vote and echo has value `v`, so
nonequivocation holds. Every participant is sequential, including inactive
participants, and the environment has realized depth zero. The successive
depths are

\[
1\quad\text{(proposal)},\quad
2\quad\text{(echo)},\quad
n+3\quad\text{(rank }n\text{ vote)},\quad
r+4=B+3\quad\text{(delivery)}.
\]

Only `Q={q1,…,qD}` acts in the delivery cone. The cone is honest. Every
world at the deliverer `q2` follows the proposal, so `AfterProposal` holds.
Completion with `Live=Q` and all old worlds visible retains that exact
delivery and its strict past. It adds no proposals, supplies a live quorum,
and makes the execution fair. Thus the depth witness is nonvacuous and
has the Happy Termination antecedent.

This answers the finite-fuse faster-protocol question affirmatively for the
explicit local fairness definition in Section 1.2. It also establishes
hiding completion for that definition. The existing original HBB4C rules
are unchanged; their false positive-budget completion assertion is not
used. The construction differs from the full-observation protocol of
[early-delivery-scope.md](early-delivery-scope.md), and from the hub-follows
candidate, whose all-observed-`UoO` guards are refuted by a finite
certificate checked by `scripts/check-hub-follows.py`.
