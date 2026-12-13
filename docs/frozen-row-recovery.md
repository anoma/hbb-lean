# Frozen-row recovery for a good-case delivery one rank early

For every uniform budget `B ≥ 1`, frozen-row recovery delivers at depth `B + 3`, one rank
earlier than HBB4's `B + 4`, on every quorum with two distinct members, and matches the fuse
lower bound in the worst topology. This note gives the uniform-budget construction and its proof
for finitely many values. The [combined construction](combined-recovery.md) extends it to
per-learner budgets, arbitrary value types and the original fast path. The questions this
construction raised are listed in [follow-up-questions.md](follow-up-questions.md).

For every uniform budget `B ≥ 1`, put `r = B − 1`. Frozen-row recovery delivers from a quorum of
rank-`r` votes when each signer has seen an echo quorum of the same learner and value. If that
early decision cannot propagate through ordinary votes, the live target can prove its correlation
class is fixed, collect reports from a quorum, and recover the value. The protocol has no
distinguished hub, signer, learner, quorum or value.

**Base theorem scope.** Fix finitely many participants and values/learners and arbitrary
quorum systems. The environment requires the given interpretations together with `EnvOK`,
`Coherent` and `DepthLE B`. Agreement and both termination results hold on this environment.
Ordinary and hiding completion additionally use `Concrete.EnvStable` and
`Local.Hiding.TickInvariant`, defined below. If there exists an admissible model for these
interpretations, every learner, every value and every quorum with two distinct members has a fair
single-proposal execution attaining slow delivery at depth `B + 3` with exactly that quorum live.
The measured event is the canonical `DeliverSlow` atom used by `Local.CorrectOn`. The fuse lower
bound matches this upper bound in the worst topology in the class. Arbitrary asynchronous
schedules are outside this existence theorem.

| Property | Checked theorem |
|---|---|
| One protocol, exact environment equality, correctness, hiding completion and a witness for every eligible quorum and value | `Concrete.exists_protocol`, `exists_protocol_of_exposure` in [FrozenRecoveryOptimality.lean](../ModalDistribution/LowerBound/Recovery/FrozenRecoveryOptimality.lean) |
| Repaired crossed fuses with the same environment and one realized central row change | `Concrete.Crossed.correct`, `same_environment`, `paired_gap` in [FrozenRecoveryOptimality.lean](../ModalDistribution/LowerBound/Recovery/FrozenRecoveryOptimality.lean) |
| Complete abstract protocol correctness | `Concrete.protocol_correct` in [FrozenRecovery.lean](../ModalDistribution/LowerBound/Recovery/FrozenRecovery.lean) |
| Exposure-based stability transfer and nonvacuous general witness | `Concrete.EnvironmentTransfer.of_exposure` and `Concrete.goodCase` in [FrozenRecoveryEnvironment.lean](../ModalDistribution/LowerBound/Recovery/FrozenRecoveryEnvironment.lean) |
| Frozen class, handoff value, abstract cross-mode agreement | `FrozenRecovery.frozen_class`, `handoff_iff_decided`, `outcomes_agree` in [FrozenRecoverySafety.lean](../ModalDistribution/LowerBound/Recovery/FrozenRecoverySafety.lean) |
| Actual fixed-signature actions, normal-vote safety interpretation, agreement of external deliveries | `Concrete.auxiliary_backward`, `safetyVM`, `agreement` in [FrozenRecoveryProtocol.lean](../ModalDistribution/LowerBound/Recovery/FrozenRecoveryProtocol.lean) |
| Happy and cascade termination | `Concrete.Progress.livenessOne`, `livenessTwo` in [FrozenRecoveryLiveness.lean](../ModalDistribution/LowerBound/Recovery/FrozenRecoveryLiveness.lean) |
| Ordinary and hiding completion, abstract protocol | `Concrete.completion`, `protocol`, `hidingCompletion` in [FrozenRecoveryCompletion.lean](../ModalDistribution/LowerBound/Recovery/FrozenRecoveryCompletion.lean) |
| Finite class encoding, action enumeration | `Concrete.finiteCode`, `actions`, `mem_actions` in [FrozenRecoveryActions.lean](../ModalDistribution/LowerBound/Recovery/FrozenRecoveryActions.lean) |
| Exact depth, quorum-only honest cone, `AfterProposal`, unique proposal tuple and live quorum | `Concrete.Witness.fair_exact` in [FrozenRecoveryWitness.lean](../ModalDistribution/LowerBound/Recovery/FrozenRecoveryWitness.lean) |

## Event vocabulary and rules

Retain free proposals, null actions, normal echoes and normal votes at ranks `0..B`. Use the
original HBB echo and vote backward axioms, including `EchoNE` and `VoteNE`. For every rank-`r`
vote `(p,Vote_r(a,v),h)`, say it is **direct** exactly when `h` exhibits an `a` quorum of normal
echoes of `v`. At positive rank its ordinary rank predecessor certificate is also mandatory.
Directness is a predicate on an exact vote tuple, with no dependency on a later observation.
Every rank of a normal vote has ordinary proposal provenance. A normal irrevocable decision for
`(a,v)` may be issued from either an `a`-quorum of direct rank-`r` votes for `(a,v)`, or an
`a`-quorum of ordinary rank-`B` votes for `(a,v)`. In each case the complete certificate must be
in the decision's strict past.

A **trigger** for class `C` and anchor `a` is an actual `Trigger(C,a)` at a world `w` satisfying
these two tests. First `C={k : κ(w,a,k)}`. Second `w` observes normal votes of different values
and of ranks at least `r` for two learners `i,j∈C`. A **seal** `Seal(C)` may be issued by any
participant which sees a valid `Trigger(C,a)` for any `a`. After an own `Seal(C)`, a participant
may issue no further direct rank-`r` vote and no further rank-`B` vote for a learner in `C`.
Apply this as an extra backward test on these normal votes. It refers to every own seal in the
strict past. A seal is a signed report of precisely all its own normal votes in its strict past
(no extra payload is needed since the past is signed).

A **handoff certificate** for `C` is a set of observed `Seal(C)` tuples signed by every member of
some `k`-quorum, for some `k∈C`. It may include redundant seals. Read the reports of precisely
the selected tuples. Form the set of values of their signers' own normal rank-`B` votes for
learners in `C` prior to their respective seals. If nonempty, a value from this set is a
candidate. Otherwise take the set of values of their own direct rank-`r` votes for learners in
`C` prior to their seals. A value from this second set is a candidate. If both are empty, this
handoff nominates no value. Certificate formation and value extraction are local to exact signed
histories. Choice of report quorums need not be deterministic.

The recovery actions in class `C` are `EchoR(C,v)` and `ReadyR(C,v)`. `EchoR(C,v)` requires a
handoff certificate nominating `v` and forbids every own previous differently valued `EchoR` for
the same exact set `C`. `ReadyR(C,v)` requires either a full `k`-quorum of `EchoR(C,v)` for some
`k∈C`, or one previous `ReadyR(C,v)` by any signer. A recovery decision uses the same external
`DeliverSlow(b,v)` atom as a normal decision; it requires a visible `Trigger(C,a)` for some
anchor, membership `b∈C`, and a complete `k`-quorum of `ReadyR(C,v)` for some `k∈C`. No seal is
required for a recovery-ready vote. Every recovery echo and ready vote has an ancestral trigger
and a handoff candidate. In particular `Concrete.ready_trigger` proves that observing any ready
vote makes its trigger visible. These rules forbid unlisted nonnull actions. In the fixed
canonical signature, number each class tag with an injective index `i`. Use the reserved vote
symbol of rank `B+1+4i+j`, with offset and argument list `(0,[a])` for a trigger, `(1,[])` for
a seal, `(2,[v])` for a recovery echo and `(3,[v])` for a recovery ready. These labels never match an HBB vote formula, whose
argument list has length two. Proposals, echoes, normal votes and external decisions keep their
usual labels. `C` is a subset of the fixed finite learner set, with a canonical code independent
of the signer.

## Normal vote lemmas

Normal echo and vote rules in an execution still imply all backward-only HBB safety lemmas. Use
unused ranks as auxiliary slow and fast symbols, use the actual model's realised depth as
auxiliary budget, and erase live designations. `Concrete.auxiliary_backward` reconstructs all
seven auxiliary backward fields. The two auxiliary delivery implications follow by absence and
the remaining five follow from the normal echo and vote guards. `Concrete.safetyVM` supplies the
safety model on exactly the same stored tuples. Auxiliary recovery labels must not match
well-formed echo or vote labels.

1. Two conflicting rank-`r` certificates in one row at an observer would force `r+2=B+1` changes
(`CertificateSafety.conflict_certificates_strict_depth`). Any rank-`B` vote already entails a
complete rank-`r` certificate for the same learner. Consequently all finally correlated normal
decisions agree. The same statement holds for any observer that sees both certificates and
correlates their learners.
2. Two observed rank-`B` votes for correlated targets agree
(`VM.conflict_yields_strict_depth_chain`). Two observed direct rank-`r` votes for correlated
targets agree as well: their same-learner echo certificates meet in a signer sequential at this
observer, and `EchoNE` prohibits its two different echoes.
3. In every admissible model, an actual `Trigger(C,a)` freezes the class `C`. By
symmetry/transitivity, `a∈C`, and for each `k∈C` the trigger's row at `k` equals `C`. The same
conflicting votes and budget bound apply with `k` as anchor. For every later possible observer,
`OwnCompatibility.row_eq_after_conflict` shows that the `k` row still equals `C`. This includes
the final world of every participant, since the trigger is actual. This checked lemma even
excludes loss of the whole row. Thus each actual trigger has as its tag a full nonempty final
equivalence class identical at all final observers. Two trigger tags either coincide or are
disjoint, regardless of causal relation between trigger events. For any two quorums whose
learners belong to the same triggered class, final `EnvOK` gives at least one globally sequential
signer in their intersection.

## Safety of the handoff and of every recovery decision

Fix an actual normal certificate deciding `v` at a learner in an actually triggered class `C`.
Consider **any** handoff certificate in the entire history bearing that tag. The handoff quorum
and the normal decision quorum intersect at a globally sequential signer `q`. Its normal support
vote is before its selected seal: equality is excluded by different event labels, and the
opposite order is forbidden by the seal rule. Thus the matching value is in at least one of the
two candidate sets.

If the normal certificate was a rank-`B` quorum, the first set includes `v` and every vote
contributing to it agrees globally by result 2 and the frozen class. If it was a direct rank-`r`
quorum, its second set includes `v` and all votes there agree by their echo certificates. If in
this latter case the first set is nonempty too, every contributor's rank-`B` vote provides a full
rank-`r` certificate, which agrees with the deciding rank-`r` certificate by result 1 at the
final observer. Hence every such handoff cert nominates `v`, including certificates formed before
the actual decision. No normal decision atom need be seen.

Every `ReadyR(C,v)` has in its strict past a `k`-quorum of recovery echoes of `v` for some `k∈C`
(trace secondary ready predecessors back by finite well-founded induction). Every two such echo
quorums in an actual class `C` intersect at a globally sequential signer; the per-class recovery
echo rule forces equality of their values. Therefore all recovery ready votes and decisions for
`C` agree. In the presence of a normal decision in `C`, every handoff nominates that decision's
value, so all recovery echoes, ready votes and decisions in `C` carry that value. Finally
correlated decisions are either both normal, a normal/recovery pair within the trigger's frozen
class, or two recoveries with the same tag. These cases give agreement, even for decisions made
by a silent or equivocating participant.

## Fairness and both termination obligations

Require the unmodified `ThyLive` schemes, and a greatest actual own null tuple at each live
participant. Require terminal saturation of the following local actions: if a label is eligible
in the terminal tuple's strict past, then the live actor has performed it. For a normal or
recovery echo, eligibility also requires no own echo of that kind (`EchoR` for that tag); this
prevents contradictory simultaneous echo obligations. For the normal votes impose ordinary
predecessor tests and the seal and `VoteNE` conditions. For rank zero allow the original echo
quorum or any rank of a locally correlated learner's vote as transfer. The saturation test uses
exactly the own-vote condition at the proposed rank. The proof below establishes the stronger
condition that every observed conflicting vote is outranked when it uses the normal cascade path.
Impose eligibility on triggers, seals, recovery votes, and all delivery modes exactly by their
backward tests. All tests refer only to the actor's terminal view. Under a unique proposal all
normal votes have the proposed value, so no trigger or seal can ever exist, and the original echo
and normal vote chain through rank `B` gives Happy Termination for every live learner quorum. No
irreversibility or network constraint is needed to make a recovery certificate in this case.

For Cascade fix a decision for `a,v`, a final correlation `a~b` everywhere, and a live
`b`-quorum. Every live participant eventually sees some normal rank-`r` vote of `a,v` from a
direct normal certificate, or some normal rank-`B` vote of `a,v` from a regular normal
certificate: one of the certificate signers is in the live `b` quorum (final `EnvOK`), and the
event-body Knowledge scheme disseminates its label. The observed tuple's author need not be that
particular signer. Every such terminal view still correlates `a,b` by causal monotonicity.

If some live participant has issued or seen a `Trigger(C,k)` with `b∈C`, all live participants
can eventually see a trigger with this tag (use event Knowledge for a live authored trigger and
`K E` Knowledge for one observed by a live actor). A live actor that sees a conflict in the row
of `b` in its terminal view necessarily has an actual trigger for its exact tag and anchor by
saturation; as above `b` belongs to that tag. A live actor that has an own `Seal(C)` with `b∈C`
already sees the corresponding trigger in that seal's past. Therefore if the case occurs, all
live participants have sealed `C`. The box Knowledge scheme for learner `b` gives each live
participant a full `b`-quorum of actual `Seal(C)` tuples in its terminal past. The handoff
theorem shows every such quorum nominates `v` when the source is normal. It follows every live
actor has `EchoR(C,v)`: any completed competing recovery echo would itself have a handoff naming
that other value. Applying box Knowledge to live `b`-quorum echoes gives a recovery echo quorum,
then universally a ready vote, then a ready quorum and external delivery of `b,v`. This proof
does not require dissemination of particular signed reports beyond the existing box Knowledge
scheme.

In the remaining case with a normal source there is no own seal blocking a member of the live `b`
quorum and no conflicting vote of rank `≥r` in a live terminal `b` row: such a conflict, together
with the observed source vote of rank `≥r`, would have triggered that class at this actor. Thus
the observed source vote outranks all locally conflicting normal votes. `UoO(b,v)` and `VoteNE`
are true at each live terminal. The source vote licenses a rank-zero transfer. The seal tests do
not block `b` votes. Box Knowledge for the live `b` quorum and saturation now give all normal
ranks through `B` followed by a normal `b,v` delivery at every live participant. Each induction
tests the same previously established terminal facts.

If the source was itself a recovery decision, its complete ready quorum is indexed by a member of
a triggered `C` with `a,b∈C`. It intersects the live `b` quorum at a live signer, whose ready
label reaches every live participant. The one-ready rule gives every live participant
`ReadyR(C,v)`, the box Knowledge scheme supplies a `b` ready quorum, and all can deliver for `b`.
No proof that the original handoff reached the live target is required in that case.

## Exact honest witness

Choose any learner `a`, any value `v`, any `a`-quorum `Q` with distinct members `p,q`. In
the witness prefix `p` proposes `v` with empty past, each member of `Q` echoes `v` above the
proposal, each member votes for `(a,v)` at each rank `0..r` above the complete previous layers,
and `q` delivers above the rank-`r` layer. Every rank-`r` vote qualifies as direct since its strict past
includes all `Q` echoes. No seal or conflict exists. The delivery is `Q`-only, its cone is
honest, every action by `q` follows the proposal, and its depth is `r+4=B+3`. It has exactly one
proposal. An admissible such prefix extends by hiding completion with precisely `Q` live and all
old tuples visible; old tuple identities/depth are untouched, and no new proposal occurs.
Existence of an admissible standard environment plus `Concrete.EnvStable`
supplies admissibility of this honest prefix (since every participant stays sequential). This is
an existential good schedule for **each** value and quorum. Arbitrary schedules can always add
causal depth and are not upper-bounded this way. The fuse lower bound gives a matching
worst-topology lower bound within this class for every budget.

## Scope and ordinary/hiding completion

A sufficient condition for the construction is the following: for the fixed `T,κ,B`, every
admissible model `M` and every finite history `H` such that all sequential participants of `M`
are sequential in `H`, the model with history `H` and fixed `T,κ` satisfies
`EnvOK,Coherent,DepthLE B`; and `κ` is invariant under appending a layer of null ticks. This is a
label-independent version of `Local.Hiding.EnvStable`. It is a premise about the permitted
topology/correlation interpretation, not extra communication. It can be weakened to histories
permitted by this protocol whenever that stability can be verified directly. In particular,
for an exposure-based correlation, the old HBB stability premise implies the
action-independent one. `EnvironmentTransfer.ExposureBased` permits dependence on the observer
and the set of participants sequential in a history. Retain every non-null event’s symbol and replace its argument list
by three consecutive copies of each original entry. Preserve null exactly. This is injective. No recoded event has the arity of an HBB echo,
vote or delivery. The recoded history satisfies all HBB backward rules vacuously, so the original
stability premise supplies its environment. At every corresponding prehistory the encoding
preserves all actors' sequentiality, and therefore the correlation at each observer.
The quorum-intersection, coherence and depth-chain conditions transport to the original
history. More generally the same proof holds whenever the correlation is invariant under this
particular recoding. Exposure dependence also gives tick invariance.
`EnvironmentTransfer.of_local`, `of_exposure` and `tick_of_exposure` check these statements in
[FrozenRecoveryEnvironment.lean](../ModalDistribution/LowerBound/Recovery/FrozenRecoveryEnvironment.lean).

The literal domain of all correlations where HBB4CLocal has hiding completion is larger.
At threshold `N=B+4` the clock correlation inspects external delivery depth. HBB4CLocal has
hiding completion and a witness of depth `B+4` for both values there. Every
competitor satisfying hiding completion, standard coverage and `env → EnvOK` needs at least
`B+4` in a quorum-only honest cone after a proposal. The checked theorems are
`Local.MatchingClock.hiding_completion`, `fair_exact` and `lower_bound` in
[LocalMatchingClock.lean](../ModalDistribution/LowerBound/Clocks/LocalMatchingClock.lean).
This clock is a separate label-dependent case.

For hiding completion start from any admissible execution prefix and legal `Live,Vis`. Preserve
the full old history. Cut its downward-closed visible old tuples, including every live actor's
own old tuples, and grow them by appends of live non-proposals above the whole current visible
history. Append two live null passes initially and after every nonnull action. Maintain the
global union with the hidden old prefix, as in `Local.Hiding`. All new actions remain justified:
every test is a function of the strict past, fixed `T,κ`, the own history and the chosen proofs.
Two null passes preserve all event evidence and, by tick invariance, the row where the terminal
action's guards are tested. They introduce no new equivocation. The old global and new visible
histories preserve every previously sequential actor, since an old event of a live actor is
visible and hence precedes each new event; nonlive actors never act. Hence the stated stability
condition keeps each intermediate global model admissible. Two-pass closure establishes precisely
`ThyLive` by `HiddenObservation.thyLive`, with every permitted hidden old tuple still hidden.
Finite label saturation terminates: `P,V,2^V` and the set of ranks `0..B` are finite; each
nonnull append installs a previously absent actor-label pair. New proposals are never scheduled.
A terminally enabled missing external `DeliverSlow(b,v)` need be appended only once even when
several witnesses meet its backward test. This gives ordinary completion by allowing all old
events visible. Free proposals preserve the execution; every non-proposal guard uses only that
tuple's strict past and equal `T,κ`, supplying local closure. Fairness projects to the required
sequentiality and live-observation conditions by `ThyLive` itself.

### Checked extension to a finite target set and arbitrary proposable values

The extension is kernel-checked. `FrozenRecovery.Pooled.Run.goodCaseProtocol`
in [PooledRecovery.lean](../ModalDistribution/LowerBound/Recovery/PooledRecovery.lean)
quantifies over arbitrary `V` and a finite learner list. The further combined
`HeterogeneousRecovery.Pooled.Run.exists_protocol_of_deliveryInvariant` in
[HeterogeneousPooledRecovery.lean](../ModalDistribution/LowerBound/Recovery/HeterogeneousPooledRecovery.lean)
allows a separate advertised bound `B(a)` and includes the actual original fast
permission and all its correctness and liveness contracts.

Only protected learners may receive protocol votes or decisions. Every tag is a
subset of that finite pool. The projected correlation `Λ(a) ∧ Λ(b) ∧ κ(a,b)`
is used only in local permissions; the theorem's environment and actual
correlation remain original. Projection preserves coherence and cannot increase
row depth. The code separates every supported tag from all unsupported tags,
so an unsupported semantic tag cannot alias a permitted action.
[Projection](../ModalDistribution/LowerBound/Recovery/PooledRecoveryProjection.lean)
· [Tag code](../ModalDistribution/LowerBound/Recovery/PooledRecoveryActions.lean)

The value set scheduled in a completion consists of the finitely many values
actually proposed in the old prefix. Normal, handoff, recovery-echo, recovery-ready
and fast-action provenance are proved in
[HeterogeneousPooledProvenance.lean](../ModalDistribution/LowerBound/Recovery/HeterogeneousPooledProvenance.lean).
The extension adds no proposal. The finite saturation argument therefore needs
no global enumeration of values, no injection of the value type into naturals,
and no decidable equality assumption on the value type. The list of protected
learners is fixed before the proposed value is chosen; a value outside that list
is permitted in every proposed-value position.

The combined witness has depth `max(1,B(a))+3`. Thus every positive-budget learner
gets `B(a)+3` even when correlated with learners of larger budgets, while the
zero-budget uniform guarantee is four. The fixed maximum of the protected
learners' ranks is used only for the finite action vocabulary; it does not delay
a small-budget learner's measured decision. The proof details and full
hypotheses are in [combined-recovery.md](combined-recovery.md).
