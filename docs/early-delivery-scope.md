# Scope of early delivery: finite exposure-based correlation

When correlation depends only on which participants are sequential, a protocol satisfying the literal abstract interface delivers at depth `B + 3` on every quorum with two distinct members, and its completions stay within the budget. Its fairness requires live participants to observe every event, including events of silent participants.

The general exposure-based construction is kernel-checked in
[`ExposureProtocol.lean`](../ModalDistribution/LowerBound/EarlyDelivery/ExposureProtocol.lean)
and [`ExposureWitness.lean`](../ModalDistribution/LowerBound/EarlyDelivery/ExposureWitness.lean).
`Exposure.protocol` is a concrete `Protocol`; `protocol_correct` proves all
three correctness properties, `Construction.completion` supplies finite
completion, and `exact_witness` attains `B + 3` with precisely the quorum live.
The environment-preservation proof is in
[`ExposureEnvironment.lean`](../ModalDistribution/LowerBound/FiniteHistories/ExposureEnvironment.lean).
The fuse specialization is also checked as `HBB4.Early.finite_depth_tight`.

The result concerns the literal abstract `Protocol` of
[`Statement.lean`](../ModalDistribution/LowerBound/FuseLowerBound/Statement.lean). Its fairness
requires live participants to observe every actual non-null world, including
worlds of participants that are not live. This is a stronger requirement than
`ThyLive`. The construction does not assert `HidingCompletion` and does not
resolve the separate question with only the weaker network promise.

## 1. Exact hypotheses and result

Fix finite participant and value/learner sets `P` and `V`, with `P` nonempty,
a natural budget `B`, and any fixed topology `T : V → Semifilter P`. Use the
canonical HBB4 event symbols of `BudgetDepth.Rounds`: proposal, echo, each
natural vote rank, slow delivery, and fast delivery are distinct constructors.
Every learner has the same budget `B`.

For a prehistory `h`, write

\[
\operatorname{Seq}(h)=\{p\in P: \operatorname{isSequential}(p,h)\}.
\]

Assume that the fixed correlation function has the form

\[
\kappa(p,h,a,b)=F(\operatorname{Seq}(h),a,b)
\tag{1}
\]

for one function `F`. In particular, `F` is independent of the observing
participant `p`. It may depend on the entire set of sequential participants.
No global monotonicity assumption on `F` is needed: each environment-valid
prefix must satisfy the existing `Coherent` condition at its possible times.
Static correlation functions and all fuse correlation functions have form
(1).

There is a correct abstract protocol with the following definitions:

* **Executions:** the original HBB4 `BackwardRules`.
* **Environment:** the fixed `T` and `κ`, together with `EnvOK`, `Coherent`,
  and `DepthLE B`.
* **Abstract delivery:** `Vote_B(l,v)` itself.
* **Fairness:** `Stable.Fair` and `Early.FullObservation`.

The protocol retains the original backward rules. `Stable.Fair` uses
`ThyLive` and the separately defined forward obligations whose `UoO` guards,
and vote-transfer correlation guards, are evaluated at the final history. It is not the original HBB4
`ForwardRules`. `Early.FullObservation` means that for every live `p` and
every actual non-null world `s`, there is an actual world `t` at `p` with
`s ≪ t`; it observes the specific stored world `s`, not merely an equal event
label at a different world. See
[`StableFairness.lean`](../ModalDistribution/LowerBound/HBB4Analysis/StableFairness.lean) and
[`EarlyLiveness.lean`](../ModalDistribution/LowerBound/EarlyDelivery/EarlyLiveness.lean).

This protocol has ordinary fair completion for **every** environment-valid
finite prefix on `(T,κ)`. If at least one environment-valid history exists,
then, for every learner `l`, value `v`, and quorum `Q` of `l` with two distinct
members, it has a fair execution with a `Q`-only delivery of `v` at depth
exactly `B + 3`, an honest delivery cone, and `AfterProposal`. Exactly `Q`
can be designated live, so the witness also has a live quorum and the Happy
Termination antecedent.

## 2. Full-history extensions preserve the environment

Let `H` be any environment-valid history. Append a world

\[
w=(p,E,H)
\]

with the entire current history as its strict past. The new history is
`H ∪ {w}`, with all old tuples unchanged. Hereditary transitivity is
preserved. For every participant `q`,

\[
\operatorname{isSequential}(q,H\cup\{w\})
\quad\Longleftrightarrow\quad
\operatorname{isSequential}(q,H).
\tag{2}
\]

The forward implication is restriction to old tuples. For the reverse
implication, every old tuple is a predecessor of `w`; thus `w` is comparable
with every old tuple at its participant. No old incomparable pair is removed.
This argument even applies when the acting participant was already
nonsequential. Equation (2) is kernel-checked as
`Stable.Construction.append_sequential_iff` in
[`StableCompletion.lean`](../ModalDistribution/LowerBound/HBB4Analysis/StableCompletion.lean).

Consider finitely many such appends. Let `H₀` be their starting history and
let

\[
R_*(a,b)=F(\operatorname{Seq}(H_0),a,b).
\]

Every new actual world's past and every new possible time have correlation
relation `R_*`. The old possible times retain their original correlations.
Indeed, possible times are the final history and the pasts of stored worlds;
new stored worlds have one of the successive full histories as their past.
All those histories have the same sequentiality set by (2).

### 2.1 `EnvOK` and coherence

At a new possible time, the sequentiality set and correlation relation are
the same as at the old final history. Thus the old final `EnvOK` supplies a
sequential member in every required pair of quorums. Symmetry and
transitivity at a new time also follow from their old-final instances.

For causal monotonicity, suppose a pair is correlated at a new possible
world. If its predecessor is an old world, apply old causal monotonicity at
an old final world, whose past is `H₀` and whose relation is `R_*`. If its
predecessor is new, both relations equal `R_*`. For an old possible world,
its strict past has not changed. The same argument gives persistence along
the participant's own past; it also follows from causal monotonicity.
Consequently `EnvOK` and every field of `Coherent` are preserved.

### 2.2 The realized depth is unchanged

Fix an anchor learner `a`. A `DepthChain` is a causal chain of possible
worlds with pairwise distinct `a`-rows; its index counts row changes. The
endpoint need not be an actual world. In particular, an old final world
`(p,†,H₀)` was already an allowed endpoint. These are the definitions in
[`ThyHBB4C/Depth.lean`](../ModalDistribution/Examples/ThyHBB4C/Depth.lean).

Take any depth chain in the extension. Every nonterminal world of the chain
is actual, since it belongs to the strict past of the next world. No such
nonterminal world can be new: every successor that observes a new world has
a new possible time and hence has the same row `R_*(a,-)`, contradicting
pairwise row distinctness. Thus all nonterminal worlds are old actual worlds.

If the terminal world has an old possible time, the entire chain was already
possible in `H₀`. Otherwise replace only that terminal world by
`(p,†,H₀)`. Its row is the same `R_*(a,-)`. Every earlier chain world belongs
to `H₀`, so all required strict causal relations to the replacement hold.
Every row inequality is preserved. This also handles a chain consisting of
one world.

Hence every extended chain has an old chain of the same index. Conversely,
every old possible time remains possible after a full-history append: the
old final history becomes the past of the appended world, and all old actual
worlds remain stored. Old chains therefore remain possible. We obtain

\[
\operatorname{maxDepth}_{H'}(a)
=\operatorname{maxDepth}_{H_0}(a)
\]

for every learner `a`. In particular, appending these worlds preserves
`DepthLE B` for the original budget `B`.

## 3. Finite fair completion

Start from any backward-valid, environment-valid prefix `H₀`, and choose
any set `Live` of participants sequential in `H₀`. Retain `T` and `κ`, and
mark exactly `Live` live at every prehistory. All new worlds will be at live
participants and will observe the full current history.

Only the following non-null participant-label pairs may be added:

\[
\begin{aligned}
&(p,\operatorname{Echo}(v)),\\
&(p,\operatorname{Vote}_n(l,v)) &&(0\le n\le B),\\
&(p,\operatorname{DeliverSlow}(l,v)),\\
&(p,\operatorname{DeliverFast}(l,v)).
\end{aligned}
\]

There are at most

\[
|P|\bigl(|V|+(B+3)|V|^2\bigr)
\]

such pairs. The original prefix may already use arbitrarily large natural
vote ranks; those worlds remain fixed.

At the current final history, declare a pair eligible by these exact tests:

* An echo is eligible when its proposal is observed and the participant has
  not performed any echo.
* A rank-zero vote is eligible when final `UoO(l,v)` holds and there is an
  echo certificate for `(l,v)`, or a final-correlated learner's observed
  decision-rank vote for `v`.
* A rank-`n+1` vote, for `n < B`, is eligible when final `UoO(l,v)` holds and
  there is a rank-`n` certificate for `(l,v)`.
* A slow delivery is eligible when its decision-rank certificate is observed.
* A fast delivery is eligible when the final `seqEchoes(v)` condition holds.

In the rank-zero bullet, `UoO` is required for both alternatives. These are
the predicates `Eligible` and `VotePrerequisite` in `StableCompletion.lean`.

If an eligible pair is absent, append its event. Its past is precisely the
history at which eligibility was tested. All positive backward prerequisites
therefore hold. The echo test gives `EchoNE`. For voting, final `UoO` supplies
a strictly higher same-valued vote for every conflicting correlated vote in
the new past, including each same-participant conflicting vote required by
`VoteNE`; symmetry of correlation supplies either orientation of its pair.
Slow and fast delivery use their tested certificates. The canonical distinct
constructors prevent an added event from simultaneously imposing another
event kind's prerequisites. Old backward rules persist because their worlds,
strict pasts, event labels, topology, and correlation function are unchanged.
Section 2 preserves the environment.

Initially, and after each added non-null event, append two passes of null
worlds, one world at each live participant in each pass, observing the full
current history. They preserve all backward rules and the environment. Every
actual non-null world is observed by every live participant in the first
pass. Thus `FullObservation` holds after each pair of passes.

The passes also establish the restricted `ThyLive` Knowledge axioms. Their
allowed bodies are an event atom `E`, `K E`, and `Q_l E`. An actual live
`E` witness is directly observed. Every `K E` witness can be replaced by the
first-pass null world of its participant, since this world sees the actual
`E` witness. Every `Q_l E` witness can be replaced in the same way using its
actual quorum witnesses. The second pass observes all these replacements.
Replacing a witness at the same participant preserves every outer quorum
list. `LiveSeq` follows from (2), and `LiveAlways` follows from the constant
live designation. This is the two-pass proof formalized, using parallel
passes, in
[`ObservationClosure.lean`](../ModalDistribution/LowerBound/FiniteHistories/ObservationClosure.lean).

Repeat while an eligible participant-label pair is absent. Each non-null
step makes one previously absent pair permanently present. The finite bound
above proves termination; eligibility itself need not be monotone. The
finite combinatorial argument is kernel-checked as
`FiniteSaturation.exists_saturated` in
[`FiniteSaturation.lean`](../ModalDistribution/LowerBound/FiniteHistories/FiniteSaturation.lean).

At termination all stable forward obligations hold. An earlier actual
trigger's positive observation or certificate lifts to the final history.
Its `UoO`, and its transfer correlation when relevant, were defined at that
same final history. Therefore it gives an eligible pair, which is present.
For fast delivery, `seqEchoes` also lifts: a participant sequential in the
larger past was sequential in the smaller past, and its echo witness persists.
This is the argument of `Stable.Construction.forward_of_saturated` in
[`StableSaturation.lean`](../ModalDistribution/LowerBound/HBB4Analysis/StableSaturation.lean).
The null passes are included before each termination check, so their actual
worlds are covered as well.

The resulting finite model satisfies `Stable.Fair` and `FullObservation`,
preserves the original exact tuples, adds no proposals, and adds worlds only
at prescribed live participants. Its topology, correlation function, and
environment are unchanged. This is precisely ordinary fair completion.

## 4. Correctness when the decision vote is the delivery

The abstract signature interprets `Deliver(l,v)` as the original
`Vote_B(l,v)`. The underlying backward rules retain their original, separate
slow and fast delivery constructors. This is `Early.deliverySymbols B`.

**Agreement.** Erase the live designation when applying the existing HBB4
safety theorem; the original forward rules and `ThyLive` are then vacuous.
If finally correlated learners have different values at rank `B`,
`ThyHBB4C.VM.conflicting_rank_lt` and `maxDepth ≤ B` give `B < B`, a
contradiction. This proof is independent of the fuse topology and is
kernel-checked as `Early.vote_agreement`.

**Happy Termination.** With a unique proposed value, vote provenance excludes
every conflicting vote, so final `UoO` holds for that value. Restricted
Knowledge and the echo rule produce an echo quorum from a live quorum.
Stable rank-zero voting then applies. Repeatedly observing live quorum
certificates and applying stable higher voting produces rank `B` at every
live participant. The generic checked theorem is
`Early.livenessOne_vote`.

**Cascade Termination.** Suppose any participant has a rank-`B` vote for
`(a,v)`, and `a` is finally correlated with target learner `b`. The same
conflicting-rank theorem says that every differently valued vote in `b`'s
final correlation row has rank strictly below `B`. The source rank-`B` vote
therefore establishes final `UoO(b,v)`. `FullObservation` makes this specific
source vote visible to every live participant even if its signer is silent
or nonsequential. Stable vote transfer gives rank zero for `(b,v)` at each
live participant. A live quorum for `b` then supports the same rank-by-rank
argument up to `B`. This is `Early.livenessTwo_vote`; its full-observation
premise is explicit and essential to this proof.

The five abstract structural properties also hold. Backward rules are local
to each exact world and its strict past, which gives `local_closure`.
Proposal events have a distinct unrestricted constructor, which gives
`propose_free`. `ThyLive` gives `fair_sequential`; `FullObservation` directly
implies `fair_observes`. Section 3 gives `fair_completion`. These are the same
arguments used by the compiled fuse `Early.protocol` record; only the
environment-preservation proof is generalized here.

## 5. Nonvacuity and the exact `B + 3` witness

Assume that at least one environment-valid finite history on `(T,κ)` exists.
Then the relation

\[
R_0(a,b)=F(P,a,b)
\]

is symmetric and transitive, and every `R₀`-correlated pair of learners has
intersecting quorums. To see this, the empty prehistory is a possible time of
every finite hereditary history. If the history is empty, this is its final
time. Otherwise choose a causally minimal stored world. A predecessor in its
past would also be stored by transitivity and contradict minimality; thus
its past is empty. At this time all participants are sequential. Apply
`Coherent` and `EnvOK` there. The latter gives an intersection member for
every pair of quorums of each `R₀`-correlated learner pair.

Consequently **every globally sequential finite history** on `(T,κ)` is
environment-valid with depth zero. All its possible times are globally
sequential, so every correlation relation is `R₀`. The preceding intersection
property proves `EnvOK`; constant rows give coherence and depth zero. Thus
the nonvacuity assumption does not conceal a further all-sequential
admissibility assumption.

Now fix `Q ∈ T(l).quorums` and distinct `r,p ∈ Q`. Construct these causal
layers for any chosen value `v`:

| Layer | Worlds | Strict past | Depth |
|---|---|---|---|
| Proposal | `r : Propose(v)` | empty | `1` |
| Echoes | `q : Echo(v)` for every `q ∈ Q` | the proposal | `2` |
| Rank zero | `q : Vote_0(l,v)` for every `q ∈ Q` | all earlier layers | `3` |
| Rank `n`, `1 ≤ n ≤ B` | `q : Vote_n(l,v)` for every `q ∈ Q` | all earlier layers | `n + 3` |

For `B = 0`, stop at rank zero. Designate `d` as `p`'s rank-`B` world. Every
certificate uses the quorum `Q`; all votes and echoes have value `v`, so
both nonequivocation rules hold. Each participant's worlds are linearly
ordered, and every inactive participant is vacuously sequential. Section 5's
environment argument applies with realized depth zero, hence with budget
`B`. Any world in each nonempty preceding layer witnesses each exact
height increment, so `worldDepth d = B + 3`.

Every participant in `d` and its strict past belongs to `Q`. Its cone is
honest. Since `p ≠ r`, each world of the deliverer `p` is above the proposal,
including `p`'s echo; therefore `AfterProposal` holds. The only proposal is
for `v`.

Apply Section 3 with `Live = Q`. The completion retains the exact world `d`
and its past, so none of these cone properties or its depth changes. It adds
no proposals and makes every member of the quorum live. A live echo already
observes the unique proposal, giving the Happy Termination antecedent.

The requirement that `Q` have two distinct members is necessary for
`AfterProposal`, independently of any protocol. In a singleton-only cone,
a causally minimal world is at the delivering participant, and
`AfterProposal` incorrectly requires a proposal strictly before it. This is
kernel-checked as `BudgetDepth.no_afterProposal_singleton`; the zero-budget
one-fuse specialization is `BudgetDepth.no_afterProposal_one_fuse` in
[`BudgetDepth.lean`](../ModalDistribution/LowerBound/HBB4Analysis/BudgetDepth.lean).

## 6. What this decides, and what it does not

For finite sorts, participant-independent exposure correlation (1), and a
nonempty class of valid environments, **no nonsingleton quorum can force a
universal `B + 4` good-case bound under the literal abstract `Protocol`
definition**. The protocol above supplies a depth-`B + 3` witness for every
such quorum and every value. In particular, this applies to every admissible
finite static-correlation topology at `B = 0`, not only `Tri`.

Two restrictions delimit that conclusion:

* The result allows the stronger `FullObservation` fairness. It does not
  assert completion while selected silent worlds remain hidden. Thus it is
  separate from the HidingCompletion results in
  [`b0-analysis.md`](b0-analysis.md).
* The result does not cover arbitrary history-dependent correlation, or
  correlation of the form `F(p,Seq(h),a,b)` with participant-dependent `F`.
  For the latter, new worlds at different participants can have different
  rows despite preserving the sequentiality set. Previously incomparable
  final rows can become causally ordered, so the chain-replacement proof in
  Section 2.2 fails. For general history dependence, new events or new
  observation histories can change a row even when no participant's
  sequentiality status changes. Preservation of `DepthLE B` and coherence
  then requires a separate argument.

Existence of another protocol with ordinary completion on such a broader
correlation function would not by itself supply completion with
`FullObservation`: ordinary completion need only reveal the observations
required by that other protocol's fairness. No claim about those additional
correlation functions follows from this argument. The separate complete
construction in
[`global-causal-early-delivery.md`](global-causal-early-delivery.md) handles
arbitrary globally causally monotone correlation, including participant
dependence, by admitting specified recovery extensions after standardness
fails. Its witnesses may use those extensions. The present construction
retains the stronger guarantee that its environment and its measured witness
stay coherent and within budget throughout completion.
