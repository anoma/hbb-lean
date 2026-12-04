# Computing optimum depth for finite exposure instances

**Current result: update 07.** The exact optimizer now covers every finite
exposure table and finite value type, with changing rows, individual budgets,
original correctness/hiding/network guarantees and all fast contracts.
Exposure-only binary/infinite-value sufficiency remains open. The earlier
status statements below are historical.
[Current formula, compiler and scope](changing-exposure-depth.md)

**Later result, update 06:** exact synthesis now needs fixed rows only on the
protected scope and its related rows. Unrelated unprotected rows may change.
[Latest scope and checked compiler](protected-exposure-depth.md)

**Update 05 extends this result to every exposure table with fixed admitted
rows, including all zero-budget instances, non-total correlations and empty
rows.** The remainder of this page records the constant-total construction
and finite syntax machinery established in update 04.
[Current extension and exact scope](static-exposure-depth.md)

Update 04. The questions are stated in
[`exposure-depth-questions.md`](exposure-depth-questions.md).

## Current result and remaining questions

For **constant total correlation**, the original instance optimum is now
computable from the finite participant list, finite value list, quorum bases
and individual budgets. The algorithm returns finite parameters for executable
local rules. One returned protocol serves every target of the designated
protected learner list, has `Local.CorrectOn`, hiding completion, the exact
original environment, the original `ThyLive`, and the original
`FastGuarantees`. The optimum is zero for an empty target family and is two,
three or four otherwise. No arbitrary-protocol feasibility oracle remains in
this theorem. The same compiled protocol also has an all-live, one-proposal
honest fast execution delivering at depth three.

The headline is `FiniteExposureSynthesis.constant_total` in
[FiniteExposureSynthesis.lean](../ModalDistribution/LowerBound/FiniteExposureSynthesis.lean).
The executable functions are `SeedOptimumSearch.synthesize` and
`SeedOptimumSearch.Fast.perform`, defined in
[SeedOptimumSearch.lean](../ModalDistribution/LowerBound/SeedOptimumSearch.lean)
and [SeedOptimumFast.lean](../ModalDistribution/LowerBound/SeedOptimumFast.lean).

| Question | Checked status |
|---|---|
| Exact computation on every finite exposure table | Open for changing correlation rows. Solved here for constant total correlation, including arbitrary quorum systems, individual budgets and finite protected lists. |
| Runnable optimal compiler on every finite exposure table | Open for changing rows and for reduction from infinitely many values. The constant-total finite-value compiler attains the original optimum and satisfies `FastGuarantees`. |
| Computation and optimal compilation for delivery-invariant programs | The negative results of update 03 remain valid on every input of the reduction. See [delivery-invariant-depth.md](delivery-invariant-depth.md). |
| Sufficiency of two payload values for exposure tables | Open. The delivery-invariant counterexample does not prove an exposure-only separation. |

`FastGuarantees` includes the unchanged `seqEchoes` backward guard, fast/slow
agreement, fast cascade, fast forwarding and all-live fast termination. The
additional depth-three witness uses value-independent initial startup
announcements, one initial proposal, echoes at depth two and fast delivery at
depth three. It has exactly one actual proposal world, an honest designated
fast cone, the original environment and the original `ThyLive`. These fast
witnesses do not satisfy the `AfterProposal` condition used to score slow
targets: a participant may make its startup announcement before seeing the
proposal. All scored slow witnesses keep `AfterProposal` unchanged.
[Fast rules](../ModalDistribution/LowerBound/SeedReadyFastRules.lean) ·
[Fast depth-three theorem](../ModalDistribution/LowerBound/SeedReadyFastWitness.lean)

## The exact objective

The scoring convention remains the one in [topology-depth.md](topology-depth.md).
A target specifies a protected learner, a payload, an entire quorum and a
designated quorum member; the quorum must have another member. The target
witness is an existential fair good-case run with exactly that quorum live,
one actual proposal, an honest delivery cone using only that quorum, and
`AfterProposal`. There is one protocol for all targets, including quorum
supersets and all designated delivery authors.

`SeedProtectedOptimum.RealizableOn` makes the finite protected list explicit.
Agreement remains global. Happy Termination and Cascade Termination apply to
the protected list. Ordinary completion, hiding completion, the environment
and `ThyLive` retain their original definitions. If the protected list covers
the full value/learner type, `realizableOn_iff_original` identifies this
predicate with the original `TopologyDepth.Synthesis.Realizable`; there is no
change of objective in that specialization.
[Protected scoring and equivalence](../ModalDistribution/LowerBound/SeedProtectedOptimum.lean)

The current executable input has finite nonempty participants, a finite
nonempty value/learner type with a supplied covering list, decidable equality,
a finite quorum basis for each learner, a Boolean exposure table, and the
entire function `B : V → Nat`. The theorem assumes the stated basis is exact,
the original `LocalEnvStable` promise, and a nonempty standard environment.
It does not replace the stability promise with a new decision procedure.
The total-correlation hypothesis requires every entry of the interpreted
correlation relation to hold. No uniform-budget hypothesis is added.

## Algorithm

For each candidate depth `d` from zero through four, perform the following
finite operations.

1. Enumerate every target key: a protected learner, a payload, a participant
   mask that is a quorum, and a designated member with another quorum member.
   Supersets of basis quorums are included.
2. Let `t` be the number of keys, `n` the participant-list length, and
   `K = t*n*d`. Enumerate candidate delivery tuples of depth at most `d`,
   using predecessor lists of length at most `2*K` and the finite label
   alphabet consisting of null, proper proposals, proper slow deliveries and
   `K` reserved auxiliary labels.
3. Enumerate lists of `t` such tuples. Parse each list as the union of the
   tuples' causal cones, rejecting non-hereditary histories. The literal tuple
   equality used here is computable structural equality.
4. Check proposal provenance for seed slow deliveries, seed/seed Agreement,
   the finite Happy and Cascade safety tests, and coverage of every target.
5. Return the first accepted depth and its seed history. An executable pruning
   pass selects an actual witness for each target and keeps their causal
   cones. The compiler installs those seed permissions and the checked
   echo/ready completion rules.

`select_iff_realizableOn` proves that step 4 accepts some assignment exactly
when an original protocol realizes the candidate depth. `synthesize_optimum`
proves termination with a successful output by depth four and minimality
against **all** candidate depths, not only the searched interval.
[Finite search](../ModalDistribution/LowerBound/SeedOptimumSearch.lean) ·
[Unconditional equivalence](../ModalDistribution/LowerBound/SeedProtectedOptimum.lean) ·
[Successful output and minimality](../ModalDistribution/LowerBound/SeedProtectedOptimumBounds.lean)

The functions enumerate finite lists explicitly. This is a computability
result; no practical running-time claim is made for the exhaustive optimizer.
The separate depth-two classification below avoids this enumeration on its
stated subclass.

## Why the search covers arbitrary protocols

The completeness proof starts with any original correct hiding protocol that
attains cap `d`. It chooses one actual witness for each finite target key.
Every tuple in the union of those witness cones is an already permitted local
tuple of that protocol. For two distinct available payloads, correctness also
forces every seed slow delivery to have its delivered proposal in its strict
past: otherwise a proposal-free cone could be completed after adding a
different sole proposal, contradicting Agreement and Happy Termination.
Singleton values have a separate explicit construction.
[Witness extraction](../ModalDistribution/LowerBound/SeedWitnessExtraction.lean) ·
[Proposal provenance](../ModalDistribution/LowerBound/SeedProvenance.lean) ·
[Singleton construction](../ModalDistribution/LowerBound/SeedSingletonComplete.lean)

An honest depth-`d` cone has at most `n*d` distinct worlds. This alone would
not make the raw syntax finite: predecessor lists retain order and duplicate
entries, and there are infinitely many auxiliary labels. Two global
bijections remove those two sources of unbounded syntax.

First, a membership-preserving permutation of predecessor lists bounds every
chosen predecessor list by `2*K`. The permutation is lifted recursively to
all worlds, not only the selected witnesses. Second, a permutation of event
labels fixes null, proper proposals and proper slow deliveries, and sends
every chosen auxiliary label into the reserved finite alphabet. Both
transformations preserve author identity, causal accessibility,
sequentiality, hereditary transitivity and exact causal depth.
[List normalization](../ModalDistribution/LowerBound/FiniteSeedEncoding.lean) ·
[Label normalization](../ModalDistribution/LowerBound/FiniteSeedLabels.lean) ·
[Finite candidate theorem](../ModalDistribution/LowerBound/FiniteSeedSyntax.lean)

The full protocol is conjugated through those bijections. The checked
transport preserves local closure, free proposals, ordinary completion,
hiding completion, correctness, `ThyLive` and target witnesses. Since the
correlation is exposure-based and sequentiality is unchanged, the transported
protocol has the **same** original environment, including the whole budget
function. The rebuilt seed history need only have the same world membership
as the transformed history; no false equality of outer predecessor lists is
assumed.
[List protocol transport](../ModalDistribution/LowerBound/HistoryAutomorphismTransport.lean) ·
[Label protocol transport](../ModalDistribution/LowerBound/EventLabelProtocolTransport.lean) ·
[Seed transport](../ModalDistribution/LowerBound/SeedNormalizationTransport.lean)

Every normalized seed family belongs to the explicit search list. Its
permissions in the transported original protocol imply the finite tests.
This discharges the `Complete` premise that was present in the intermediate
search interface. The final `ConstantTotalOptimum.complete` and
`SeedProtectedOptimum.complete` statements do not assume a reply-depth cutoff,
a synthesis oracle or another protocol-construction theorem.
[All-target completeness](../ModalDistribution/LowerBound/ConstantTotalOptimum.lean) ·
[Protected completeness](../ModalDistribution/LowerBound/SeedProtectedOptimum.lean)

## Why an accepted family gives a runnable protocol

For a finite seed history `F`, the predicate `Safe(F,H,a,v)` checks each
possible seed slow delivery after grafting its cone onto `H`. If that graft
satisfies the original environment and relates its learner to `a`, its value
must equal `v`. This predicate is computable on the finite inputs.

The continuation has free proposals, the literal seed actions, and new
echo/ready/slow actions. A new echo requires its proposal, safety against
the seed family, and compatibility with the author's earlier echoes. A ready
action requires an echo quorum. A new slow delivery requires a ready quorum.
The fast variant also permits fresh initial startup announcements and uses
public echo labels and the original `seqEchoes` fast guard. Public echoes do
not have the earlier intermediate construction's seed-depth restriction.
[Local rules](../ModalDistribution/LowerBound/SeedReadyRules.lean) ·
[Fast rules](../ModalDistribution/LowerBound/SeedReadyFastRules.lean)

The startup proof first prunes unused cones from the accepted history by an
executable selection of target witnesses. Proposal provenance and each
witness's unique input imply that every retained slow cone has just its
delivered proposal value. Fresh initial announcements at all other
participants then conflict with every author of an incompatible seed cone.
The finite Happy tests prove that the resulting depth-one prefix is seed-safe,
so public echoes can occur at depth two. Pruning preserves every selected
target and all continuation tests; no new test is added to the optimizer.
[Executable pruning](../ModalDistribution/LowerBound/SeedWitnessPruning.lean) ·
[Startup safety](../ModalDistribution/LowerBound/SeedStartupSafety.lean)

Constant total correlation makes the echo-quorum values agree across all
learners. The safety tests settle interaction between new decisions and seed
decisions. Deep null observations prevent a live participant from acquiring
another previously unseen seed tuple. A finite family of canonical cut and
live-set tests proves all required Happy and Cascade continuation obligations
for arbitrary visible histories. Finite saturation then supplies ordinary
and hiding completions with the original `ThyLive`.
[Finite tests](../ModalDistribution/LowerBound/ExposureSeedFiniteTest.lean) ·
[Original completion proof](../ModalDistribution/LowerBound/SeedReadyTerminal.lean) ·
[Fast completion proof](../ModalDistribution/LowerBound/SeedReadyFastTerminal.lean)

`SeedReady.Executable.parametersCheck_spec` identifies the Boolean parameter
check with the mathematical compiler conditions. The action check and
`perform` have exact correspondence theorems. Thus finite permitted histories
can be computably enumerated; the construction does not require a fairness
decider. The selected honest seed cones remain permitted literally, so their
slow delivery depths do not increase when completion is added.
[Executable rules](../ModalDistribution/LowerBound/SeedReadyExecutable.lean) ·
[Executable fast rules](../ModalDistribution/LowerBound/SeedReadyFastExecutable.lean) ·
[Preserved targets](../ModalDistribution/LowerBound/SeedReadyTargets.lean)

For total correlation every realized correlation depth is zero. The original
environment with arbitrary individual budgets is equal to the zero-budget
environment; it is not replaced by a stricter environment. HBB4CLocal supplies
the upper bound four in that same environment. This proves that the search
always succeeds by four.
[Environment equality and bound](../ModalDistribution/LowerBound/ConstantTotalOptimumBounds.lean)

## Search-size formula

Let `n`, `m` and `ell` be the participant, value and protected-list lengths.
Let `t` be the length of the actual enumerated target-key list. Lists may have
duplicates, and the following counts include them. Then

\[
t\le \ell m\,2^n n.
\]

For each tested cap `d`, put

\[
K_d=tnd,\qquad A_d=1+m+m^2+K_d.
\]

Define the number of lists of length at most `r` from an alphabet of size `a`
by

\[
L(a,0)=1,\qquad L(a,r+1)=1+aL(a,r),
\]

and define the candidate-world counts, using this cap's fixed `K_d,A_d`, by

\[
W_d(0)=0,\qquad
W_d(j+1)=nA_d\,L(W_d(j),2K_d).
\]

The exact number of seed assignments enumerated at cap `d` is
`W_d(d)^t`. The full enumeration ledger through cap four has length

\[
\sum_{d=0}^{4} W_d(d)^t.
\]

These are checked list-size equalities, not a claim that each assignment is
checked in constant time. Each assignment is processed by the explicit finite
parser, environment evaluator, seed tests and target tests. The nested
enumeration explains why the general exact search is not a small practical
optimizer even on the constant-total subclass.
[Exact counting recurrences](../ModalDistribution/LowerBound/SeedSearchSize.lean)

## A closed depth-two criterion

For at least two values, constant total correlation and a single quorum system
`L` used by every learner, a nonempty target family has `D* = 2` exactly when
one of these conditions holds:

1. A participant `h` belongs to every quorum, and two quorums intersect only
   at `h`. The original environment therefore forces `h` to be sequential.
2. There are exactly two participants and every quorum is the full participant
   set.

The first is the compulsory-hub case. The second is a distinct possibility:
only one of the two participants must be sequential, and a two-participant
token protocol serves all targets. Both cases have explicit protocols with
the original fast contracts. `boundaryCheck_iff_optimum_two` is the executable
quorum test. The lower bound permits arbitrary initial auxiliary events and
retains the original hiding-completion assumption.
[Classification and Boolean test](../ModalDistribution/LowerBound/DepthTwoClassification.lean) ·
[Two-participant constructor](../ModalDistribution/LowerBound/PairTokenFastOptimum.lean)

The exact finite optimizer agrees with the previously proved constant-total
examples: the star returns two, the three-participant principal quorum returns
three, and two-out-of-three returns four. This agreement follows from equality
to the original optimum and those existing lower/upper bounds; it is not a
claim that the exhaustive search was executed on the largest candidate list.
[Star](../ModalDistribution/LowerBound/ZeroBudgetStar.lean) ·
[Principal quorum](../ModalDistribution/LowerBound/PrincipalTopologyOptimum.lean) ·
[Two-out-of-three](../ModalDistribution/LowerBound/TopologyDepthZero.lean)

## The unresolved changing-row step

Several finite reductions already apply to arbitrary stable exposure tables:
the exact original environment evaluator, the finite syntax normalization,
the finite summaries of grafts with a fixed seed history, and necessary finite
completion tests. They do not yet supply a sufficient continuation protocol
for every changing-row table.

The particular issue is Cascade Termination after new deliveries. Safety of a
value for learner `a` at the current history need not imply safety for a
currently correlated learner `b` after grafting an unseen seed cone. That
graft can expose another participant and remove the `a`--`b` correlation while
retaining a correlation between `b` and a competing seed learner. Requiring
every echo to be safe for the entire current row would avoid that conflict,
but the current necessity proof supplies safety only for learners with an
available live quorum. A correlated learner need not have such a quorum.

Consequently the finite `Checks` predicate is not asserted to characterize
general changing-row feasibility. A finite refinement accounting for all
future Cascade obligations, or a valid obstruction within exposure tables,
is still required. The general exposure optimum and the exposure-only
two-payload question remain open in this development.

A further checked reduction applies when a learner's advertised budget is
zero: on every admitted history, its exposure row equals its row at the empty
history. When every budget is zero, this gives one fixed symmetric, transitive
relation on all admitted histories and their hereditary subhistories. It may
have empty rows. The theorem does not identify the original environment with
the potentially larger environment obtained by globally replacing the rule
with that relation. Update 05 supplies the class-specific optimizer while
retaining the original rule and environment.
[Zero-budget row theorem](../ModalDistribution/LowerBound/ZeroBudgetExposureRows.lean)

## Reproduction

With the pinned toolchain in `lean-toolchain`:

```sh
lake build
lake build ModalDistribution.LowerBound.FiniteExposureSynthesis
lake build ModalDistribution.LowerBound.SeedSearchSize
```

The endpoint axiom guards allow only `propext`, `Classical.choice` and
`Quot.sound`. Classical choice is used in proofs that an arbitrary protocol
has a normalized finite witness family; the search, parameter checks and
action checks are executable definitions. No new axiom or proof placeholder
is part of the endpoint.
