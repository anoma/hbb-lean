# Early delivery for arbitrary globally causal correlation

This note gives a complete **hand proof** of a finite protocol construction.
Its safety ingredients are kernel-checked, but the complete protocol record and
the construction below have not been encoded in Lean.

The result concerns the literal abstract `Protocol` in
[`Statement.lean`](../ModalDistribution/LowerBound/Statement.lean). Fairness
requires observation of events from silent participants, and includes explicit
semantic termination conditions. The construction supplies finite fair
completions satisfying those conditions. It does not assert
`HidingCompletion`, or termination from `ThyLive` alone.

The environment covers **every** standard model with budget `B` on the fixed
topology and correlation. It also admits particular extensions that exceed
that budget or cease to satisfy `Coherent`. This is permitted by the original
one-way coverage hypothesis. Every admitted model still satisfies `EnvOK`.

## 1. Statement and fixed vocabulary

Fix finite sets of participants `P` and values/learners `V`, with `P` nonempty,
a budget `B : Nat`, a topology `T`, and a correlation function

\[
\kappa:P\times\operatorname{PreHistory}\times V\times V\longrightarrow
\operatorname{Prop}.
\]

Assume `CausallyMonotone σ κ`: correlation at a possible world holds at every
actual predecessor. This quantifies over every model interpreting `κ`, as
defined in [`Basic.lean`](../ModalDistribution/LowerBound/Basic.lean). The
function may depend on the observing participant and on arbitrary details of
the prehistory. Global symmetry and transitivity are not assumed.

Keep the given abstract proposal and delivery symbols fixed. First use the
canonical HBB4 helper vocabulary, with `Echo(v)` and internal `Vote_n(l,v)`
for `n<B` distinct from those abstract atoms. Define the notation

\[
\operatorname{Vote}_B(l,v):=\operatorname{Deliver}(l,v).
\tag{1}
\]

This is an internal reading of the already fixed delivery atom; it does not
change the user's abstract delivery symbol. In the canonical vocabulary,
that symbol can remain `deliverSlow`. The old raw `vote B` label is then
unused. The vocabulary is fixed **before** `κ`; no step changes the domain
of the chosen correlation function. Ranks above `B`, the unused raw `vote B`
label, fast delivery, and malformed labels will be forbidden.

To apply the checked HBB4 lemmas, use an auxiliary protocol signature whose
rank-`B` vote symbol is the fixed delivery symbol and whose slow-delivery
symbol is the unused raw `vote B` symbol. Other vote ranks, echo, proposal,
live, and correlation symbols are unchanged. This swaps two distinct event
symbols within the same signature. It neither relabels an actual history
nor changes `κ`. The auxiliary slow and fast event premises are false.

There is a correct abstract protocol satisfying

\[
\begin{split}
&M.\operatorname{learner}=T,\quad
\operatorname{corrOf}(M)=\kappa,\\
&\operatorname{EnvOK}(M)\land\operatorname{Coherent}(M)
  \land\operatorname{DepthLE}(M,B)
  \quad\Longrightarrow\quad \operatorname{Proto.env}(M),
\end{split}
\tag{2}
\]

and `Proto.env M → EnvOK M`.

Suppose at least one `EnvOK` model on `(T,κ)` exists. For every learner `l`,
value `v`, and quorum `Q` of `l` with two distinct members, this protocol has
a fair execution with exactly `Q` live and a delivery of `v` for `l` whose
cone is honest, uses only `Q`, and satisfies `AfterProposal`, at depth at most
`B+3`. The construction can attain depth exactly `B+3` by null padding when
its recovery case produces a smaller depth. The witness has a unique proposed
value and an actual live observer of that proposal.

Consequently no such finite topology and globally causal correlation function
can force **every** protocol satisfying the literal interface and coverage
hypothesis to require depth `B+4` for those deliveries.

The restriction to finite `P,V`, the fixed event vocabulary, and the allowance
of the stronger fairness and additional environments are parts of this
statement. A result imposing hiding completion or restricting the environment
in the reverse direction has different hypotheses.

### 1.1 Encoding helpers in an arbitrary fixed signature

Fresh event symbols are not necessary. For any given abstract signature,
the following explicit encoding uses only its already fixed proposal symbol
and value-list arguments:

| Protocol atom | Atom in the fixed signature |
|---|---|
| `Propose(v)` | `⟨σ.proposeSymb,[v]⟩` |
| `Deliver(l,v)` / internal rank `B` | `⟨σ.deliverSymb,[l,v]⟩` |
| `Echo(v)` | `⟨σ.proposeSymb,[v,v,v]⟩` |
| Internal `Vote_n(l,v)`, `n<B` | `⟨σ.proposeSymb,[l,v] ++ replicate (n+2) v⟩` |

The argument lengths are respectively `1`, `2`, `3`, and `n+4`. They
distinguish all these forms even if the abstract proposal and delivery
symbols coincide. The first two arguments and the checked repeated suffix
uniquely determine the learner, value, and rank of a vote. Only the displayed
forms are permitted.

For this encoding, the safety arguments below are transported mathematically
to the canonical event vocabulary. Relabel each actual well-formed atom by
its unique decoded atom, recursively relabeling the strict past while
preserving the literal list order and duplicates. This is
injective on permitted histories and preserves authors, tuple membership,
strict predecessor relations, certificates, sequentiality, possible times,
and causal depth. At each relabeled possible time, interpret correlation as
`κ` of its uniquely decoded original time. Thus the relevant coherence,
`EnvOK`, and realized-depth conditions are preserved as well. Nothing asserts
that `κ` ignores labels: it is always evaluated on the original encoded
history. Only the auxiliary proof model uses a different vocabulary.
Extend its predicate interpretation arbitrarily away from these relabeled
possible times; the invoked safety lemmas quantify only over the model's
possible times.
A depth chain's nonterminal worlds are actual tuples; its terminal event can
be replaced by a null label without changing its row or strict predecessors.
Thus arbitrary labels at phantom terminal worlds do not affect this depth
transport.

This extends the hand construction to an arbitrary fixed abstract event
signature without enlarging the domain of `κ`. The transport itself is part
of this hand proof; it is not claimed as a checked Lean relabeling theorem.

## 2. Histories, standard prefixes, and correlation closure

All model predicates below are evaluated with the fixed `T,κ`; live status
does not enter them. For a hereditary prehistory `H`, put

\[
\operatorname{Standard}_B(H):=
\operatorname{EnvOK}(H)\land\operatorname{Coherent}(H)
\land\operatorname{DepthLE}(H,B).
\tag{3}
\]

The restriction of a standard history to any **possible time** is standard.
Indeed, the possible times of that restricted model are possible times of the
original model; the environment and coherence conditions therefore restrict,
and every depth chain of the restricted model is still a depth chain of the
original. This argument concerns `h ⪯ H`, not arbitrary downward-closed
subsets of `H`.

Every finite hereditary history has the empty prehistory as a possible time.
The checked lemma is `GlobalCausalEnvironment.empty_possible` in
[`GlobalCausalEnvironment.lean`](../ModalDistribution/LowerBound/GlobalCausalEnvironment.lean).
Thus existence of one `EnvOK` model gives `EnvOK` at the empty prehistory,
for every observer. Empty history has depth zero. If its correlation is
coherent, it is standard; otherwise no standard history exists.

For an observer `p` and hereditary prehistory `H`, let

\[
C_{p,H}=\operatorname{ST}\bigl(\kappa(p,H,-,-)\bigr),
\tag{4}
\]

where `ST` is the **symmetric-transitive closure**, with no added reflexivity.
It is a partial equivalence relation: a symmetric, transitive relation whose
domain need not include every learner. Adding reflexivity would be incorrect
here. A learner outside that domain may already have differently valued
deliveries without violating Agreement, and it cannot later become correlated
along the extensions used below.

Closure is monotone under relation inclusion. If `R` is already symmetric and
transitive, `ST(R)=R`; if `R'⊆R`, then `ST(R')⊆R`. In particular, a standard
history satisfies

\[
C_{p,H}=\kappa(p,H,-,-)
\quad\text{for every }p.
\tag{5}
\]

Write `Observed_H E` for an actual tuple in `H` with event atom `E`. A
certificate uses actual tuples in `H` at the participants of a quorum, with
the indicated event atom. These are exactly the raw-history versions of
`ObservedAt` and the HBB4 certificates at a final world.

Define the local delivery guard

\[
\begin{split}
\operatorname{Compatible}(p,H,l,v):\quad
&\text{for every }\operatorname{Deliver}(a,u)\text{ tuple in }H,\\
&C_{p,H}(l,a)\Longrightarrow v=u.
\end{split}
\tag{6}
\]

This is evaluated using only the acting participant, its strict past, and the
fixed topology and interpretation.

## 3. Exact local rules

An execution is a hereditary history all of whose non-null worlds satisfy
the following permission relation. Null worlds are always permitted.

1. **Proposal.** Every `Propose(v)` is permitted with every past.
2. **Echo.** `Echo(v)` requires an observed `Propose(v)`, and every own prior
   echo must have value `v`. These are the original echo prerequisite and
   echo non-equivocation rule.
3. **Internal votes.** For `0≤n<B`, `Vote_n(l,v)` obeys the original HBB4
   vote prerequisite and vote non-equivocation rule. At rank zero the
   prerequisite is an echo certificate for `(l,v)`, or an observed vote for
   `(a,v)` with `κ(p,H,l,a)`. At positive rank `n`, it is a rank-`n−1`
   certificate for `(l,v)`. Vote non-equivocation requires every opposite own
   rank-`n` vote in the current correlation row to be justified by an observed
   higher rank vote for `v` in that row.
4. **Delivery with a standard past.** If `Standard_B(H)`, the atom
   `Deliver(l,v)=Vote_B(l,v)` obeys the ordinary rank-`B` prerequisite and
   vote non-equivocation rule, and also `Compatible(p,H,l,v)`.
5. **Delivery with a nonstandard past.** If `¬Standard_B(H)`, the same atom
   requires `Observed_H Propose(v)` and `Compatible(p,H,l,v)`.
6. Every other non-null label is forbidden.

The two delivery branches are disjoint. There is no additional ordinary
rank-`B` permission in the nonstandard case that could bypass (6).

The rules are semantic local permissions. They need not be computable from a
bounded amount of data; the original abstract protocol definition imposes no
such condition.

### 3.1 Locality and free proposals

Fixing `(p,H,E)` fixes the truth of its permission. Therefore any hereditary
history whose non-null tuples are copied from permitted executions is itself
permitted. This proves `local_closure` directly. The permission can be defined
using the fixed parameters `T,κ` for models of any interpretation; the
environment, rather than the set of executions, enforces that a model
interprets those parameters. In particular, null-only histories on other
interpretations remain executions, as locality requires.

Adding a proposal leaves every existing tuple and its strict past unchanged.
The new proposal is permitted by rule 1. This proves `propose_free`.

### 3.2 Provenance and the standard restriction

Every echo, vote, and delivery of value `v` has a `Propose(v)` strictly in its
past. For echoes and recovery deliveries this is an explicit premise. For an
ordinary vote, follow one member of its nonempty supporting certificate, or
its transfer vote, to a strict predecessor. Repeating decreases causal depth;
it eventually reaches an echo or a recovery delivery. Thus the recursion
terminates at a proposal of the same value.

If a permitted history is standard, every actual tuple's past is standard,
so no recovery delivery occurs in it. Such a history satisfies the original
HBB4 backward echo and vote rules, with the rank-`B` delivery atoms read as
ordinary rank-`B` votes. The auxiliary slow and fast rules have false premises.
The auxiliary event symbols remain distinct. Erasing live status supplies a
safety-only HBB4 model through `Stable.safety_model`, without introducing any
fairness or completion premise. This permits application of the existing
HBB4 safety lemmas on the same event tuples and correlation function in the
canonical case, or after the explicit transport of Section 1.1.

## 4. The environment and extension operations

A **full-history append** adds exactly

\[
t=(p,E,H)
\quad\text{to }H.
\tag{7}
\]

The stored tuple has the entire old history as its strict past. Use the
literal list constructor of `Stable.Construction.append`, so no quotient or
replacement of the prehistory supplied to `κ` is involved.

A **parallel batch above `H`** adds a nonempty finite list of tuples

\[
A=\{(p_i,E_i,H):i\in I\},
\tag{8}
\]

with at most one distinct tuple at each participant. Its resulting history is
formed by prepending that list to the old list. Every batch tuple has exactly
`H` as its strict past. No tuple already belongs to `H`, by acyclicity.

Both operations preserve hereditary transitivity and the sequentiality status
of every participant. For a full append, every old tuple precedes the new
tuple. For a batch, the only new tuple at any participant follows all its old
tuples. Old incomparable tuples remain present. The full-append statement is
checked as `Stable.Construction.append_sequential_iff` in
[`StableCompletion.lean`](../ModalDistribution/LowerBound/StableCompletion.lean).

The protocol's environment requires the fixed `T,κ`, `EnvOK`, and one of
these forms:

* The history is standard.
* Start from a standard history `H₀`, add one parallel batch to obtain a
  **nonstandard** history `K`, and then perform finitely many full-history
  appends.
* If empty history is nonstandard, start from empty history and perform
  finitely many full-history appends.

The last case is unnecessary when any standard history exists. It handles
the otherwise vacuous budget-coverage case without assuming global coherence.

### 4.1 `EnvOK` is preserved by extensions

For a full append `t=(p,E,H)`, global causal monotonicity gives, for every
observer `q`,

\[
\kappa(q,H+t,-,-)\subseteq\kappa(p,H,-,-).
\tag{9}
\]

The old `EnvOK` condition applies at the old phantom final world `(p,†,H)`.
It supplies the required quorum-intersection participant sequential in `H`.
Sequentiality preservation makes that participant sequential in `H+t`.
All other possible times are old possible times or `H`. This proves `EnvOK`
for the appended history. No equality of observer rows is used.

For a nonempty parallel batch, choose any batch tuple and use the same
argument, together with batch sequentiality preservation. For its final
history `K`, in fact

\[
\kappa(q,K,-,-)\subseteq
R_*:=\bigcap_{t\in A}\kappa(t.\operatorname{place},H_0,-,-).
\tag{10}
\]

Old possible times retain their validity. Starting from an empty `EnvOK`
history gives the last environment case. In completion, the input model
already satisfies the explicit `EnvOK` conjunct. For the witness, existence
of one `EnvOK` model supplies it at empty history. The proof therefore never
assumes that an arbitrary nonstandard empty history satisfies `EnvOK`.
The implication `env → EnvOK` holds by definition, and the argument above
proves its preservation throughout the constructions. Equation (2) follows
immediately from the first environment case.

### 4.2 Persistence of a nonstandard boundary

After a full append, the preceding entire history becomes a possible time.
Consequently a nonstandard history can never become standard after subsequent
full-history appends: standardness of the later history would restrict to
that earlier possible time. Every tuple in the tail after `K` therefore uses
rule 5 if it is a delivery.

Starting from a standard history, a full append either leaves it standard or
creates an allowed nonstandard boundary batch of size one. Thus the
environment is closed under the full-history appends used in completion.

## 5. Agreement, including the parallel boundary

Use the stronger invariant

\[
\begin{split}
\operatorname{Strong}(H):\quad
&\forall p,a,b,v,u,\\
&C_{p,H}(a,b)\land
\operatorname{Observed}_H\operatorname{Deliver}(a,v)\land
\operatorname{Observed}_H\operatorname{Deliver}(b,u)
\Longrightarrow v=u.
\end{split}
\tag{11}
\]

It quantifies over each observer separately, rather than only the
intersection of final observer relations. That distinction is necessary:
with participant-dependent `κ`, that intersection can gain a pair when a
silent participant's old phantom final world was never made actual.

### 5.1 Standard histories

By (5), it suffices to use the original relation at one final observer. Two
oppositely valued rank-`B` votes in that row contradict
`ThyHBB4C.VM.conflicting_rank_lt`, since the realized depth is at most `B`.
The proof in `Early.vote_agreement` in
[`EarlyDeliveryProtocol.lean`](../ModalDistribution/LowerBound/EarlyDeliveryProtocol.lean)
uses precisely this single-observer argument before its final universal
packaging. Thus every permitted standard history satisfies (11).

### 5.2 A nonstandard boundary batch, when `B≥1`

Let `K=H₀+A`, where `H₀` is standard. Each relation in the intersection
`R_*` of (10) is symmetric and transitive, so `R_*` is too. Hence

\[
C_{q,K}\subseteq R_*\quad\text{for every }q.
\tag{12}
\]

Every old delivery and every newly batched delivery is a normal rank-`B`
vote. Each has a rank-`B−1` certificate already in `H₀`: for old deliveries
this follows by inclusion of their pasts, and for batch deliveries their past
is exactly `H₀`.

The checked certificate theorem states that two rank-`r` certificates for
correlated learners agree when the anchor's realized depth is at most `r+1`.
Apply it with `r=B−1` at any old final observer. Thus any two old-or-batch
deliveries agree whenever their targets relate in `R_*`. Together with (12)
this proves `Strong(K)`, including comparisons between two simultaneous
deliveries that do not observe one another.

The exact generic checked result is
`CertificateSafety.certificates_agree_at` in
[`CertificateSafety.lean`](../ModalDistribution/LowerBound/CertificateSafety.lean).
Apply it to the auxiliary safety model just described, with its actual
depth bound. That model is supplied by backward rules, `EnvOK`, and
coherence; no forward-rule or completion premise is introduced.

### 5.3 The boundary when `B=0`

The rank-zero prerequisite is an echo certificate or a transfer vote, so the
previous paragraph cannot use a rank `−1` certificate. The needed replacement
is kernel-checked in
[`ZeroBudgetBatch.lean`](../ModalDistribution/LowerBound/ZeroBudgetBatch.lean).

At depth zero, the row of any learner is equal at comparable possible worlds;
otherwise those two worlds would form a depth-one chain. If `H₀` is nonempty,
choose any actual tuple in it. It precedes every phantom final observer, so
all those observers have the same final relation. Every vote relevant to a
zero-depth row can then be traced backwards to an echo certificate in that
same row. Correlated echo certificates agree by `EnvOK` and echo
non-equivocation.

`ZeroBudgetBatch.final_zero_supports_agree_of_backward` therefore proves
that two prospective rank-zero prerequisites above `H₀` agree across arbitrary
actors when their targets correlate at the first actor. An old rank-zero
delivery also supplies such a prerequisite: use its already observed vote
as a transfer to itself; the required self-correlation follows from the
relation between the two compared targets. If `H₀` is empty, no prospective
normal vote has a prerequisite.

This proves the same old/batch and batch/batch agreement under `R_*` as in
Section 5.2, and hence (11), for `B=0` as well.

### 5.4 Full-history tails

Suppose `Strong(H)` and append a permitted tuple `t=(p,E,H)`. By (9) and
monotonicity of symmetric-transitive closure,

\[
C_{q,H+t}\subseteq C_{p,H}\quad\text{for every }q.
\tag{13}
\]

For two old deliveries, (11) at the observer `p` proves their equality.
If the new tuple is a delivery, its guard (6) proves equality with every
old delivery related to it by `C_{p,H}`. If it is not a delivery, there is
no additional comparison. Equation (13) proves `Strong(H+t)`.

This reasoning applies to every permitted tail, without assuming fairness or
making any choice of the next value. It also starts vacuously from empty
history in the nonstandard-empty case. We have therefore proved (11) for
every execution admitted by the environment.

Finally, a pair correlated at every final observer is correlated, and hence
related by `C`, at any one of them. `Strong` gives `Protocol.Agreement`.

## 6. Fairness and the finite completion construction

Define `Fair(M)` to be the conjunction of:

* the original restricted `ThyLive`;
* `FullObservation`: every live participant has an actual tuple observing
  every actual non-null tuple, including tuples authored by silent
  participants;
* the two semantic implications `Protocol.LivenessOne` and
  `Protocol.LivenessTwo`, evaluated in this single model.

Thus fairness explicitly includes the required termination obligations.
This is allowed by the abstract interface. The substantive requirement is to
construct such a fair extension for **every** permitted, environment-valid
prefix and every chosen set of so-far-sequential live participants. The
following construction does so.

Set the live predicate constantly to the chosen finite set `Live`. Every
new tuple will be authored by a member of `Live`, will observe the entire
current history, and will not be a proposal. The environment remains valid
by Section 4, and every participant's sequentiality status is preserved.
If `Live` is empty, all fairness and termination requirements are vacuous,
and no extension is needed.

### 6.1 Two sequential null sweeps

When `Live` is nonempty, enumerate it. Append one full-history null tuple at
each live participant, then repeat that sweep. No non-null event is added.
Every participant's first null observes every previously existing non-null
tuple, establishing `FullObservation` for that history.

These two sweeps establish the entire restricted `ThyLive`. Here is the
argument for its three allowed Knowledge bodies:

* For a body consisting of an event atom `E`, any actual witness already
  belongs to the history before the sweeps.
* For a body `K E`, the first null at a live witness's participant observes
  any witnessing `E` tuple.
* For a body `Q_l E`, that first null observes all tuples of the witnessing
  quorum certificate, retaining their actual participants.

The second null at every live observer has all first nulls in its past.
Therefore the required same-participant past witnesses exist simultaneously
there. Applying the modal checks to those witnesses preserves every outer
learner list, for both the box and diamond Knowledge schemes. Live status is
constant and live participants are sequential, proving the other axioms.
This is the same witness argument as `ObservationClosure.body_witness` and
`ObservationClosure.thyLive` in
[`ObservationClosure.lean`](../ModalDistribution/LowerBound/ObservationClosure.lean),
with sequential full-history sweeps instead of simultaneous null layers.

The sweeps may cause a standard history to cease to be standard. In that
event the construction switches to the recovery case below. It never
requires the budget or coherence to be preserved through a sweep.

### 6.2 Finite progress while the current history is standard

After the two sweeps, if the history is standard, examine the finite set of
participant/action pairs

\[
(p,\operatorname{Echo}(v)),\qquad
(p,\operatorname{Vote}_n(l,v)),\quad p\in Live,\ 0\le n\le B.
\tag{14}
\]

A pair is missing when no old tuple at that participant has that event atom.
Add a missing pair when it has the following full-history prerequisite:

* `Echo(v)` has an observed `Propose(v)`, and the participant has no prior echo.
* A vote has its ordinary echo-certificate, transfer, or prior-rank-certificate
  prerequisite, and `UncontestedOrOutranked` holds in the acting participant's
  current final correlation row.

For transfer progress it suffices to use an observed rank-`B` vote as the
source; permitting transfers from other ranks in the local rule is harmless.
The `UoO` condition implies the ordinary own-vote rule. At rank `B`, it also
implies (6): a conflicting delivered value in the row would require a vote
of rank greater than `B`, and the protocol permits no such vote. By (5), the
closure in (6) is exactly that row relation while the history is standard.
Thus each selected action is locally permitted.

Append it above the full history and repeat the null sweeps and the test.
Every such action adds a previously missing pair from the finite set (14).
The construction either reaches a standard history with no enabled missing
pair, or reaches a nonstandard history and switches permanently to recovery.

At a terminal standard history, the two semantic liveness implications hold:

**Happy Termination.** Provenance makes every echo and vote carry the unique
proposed value `v`. Every live participant has echoed that value, since an
otherwise missing echo is enabled. A live quorum supplies the echo
certificate, enabling rank zero at every live participant. Inducting through
the ranks, the same live quorum supplies each next certificate. Thus every
live participant has `Vote_B(l,v)`, the abstract delivery.

**Cascade Termination.** Let an old `Vote_B(a,v)` be given and suppose `a,b`
correlate at every final observer. The existing decision-vote safety lemma
shows `UoO` for `v` in each observer's row for `b`: every opposite vote in
that row has rank below `B`, and the source vote outranks it. All live
participants can use that globally observed source to start rank zero for
`b`; the live quorum then advances every rank through `B`.

These are the echo-and-vote arguments of `EarlyLiveness.lean`; they do not
use a slow- or fast-delivery progress obligation. Here every prerequisite is
available directly in the full history used to test a possible append.

### 6.3 Finite recovery after standardness fails

At a nonstandard current history, examine all missing pairs

\[
(p,\operatorname{Deliver}(l,v)),\qquad p\in Live.
\tag{15}
\]

Append one whenever `Propose(v)` is observed and (6) holds. This is exactly
the recovery permission. Follow each append by the two null sweeps. Standardness
cannot return, and `Strong` and the environment are preserved at every step.

There are finitely many pairs in (15), and every non-null step adds a new
one. At the terminal history, no enabled pair is missing. The sweeps ensure
`ThyLive` and `FullObservation`. They are performed **before** the final test,
so a change of correlation caused by a null tuple is included in that test.

For Happy Termination, provenance makes all old deliveries have the unique
proposed value `v`. Thus (6) holds for `v` at every target and live participant,
and the required deliveries are present.

For Cascade, let `Deliver(a,v)` be given and let `a,b` correlate at every
final observer. Fix live `p`. Any prior `Deliver(c,u)` with `C_{p,H}(b,c)`
also satisfies `C_{p,H}(a,c)`, by symmetry and transitivity and the premise
`κ(p,H,a,b)`. `Strong(H)` implies `u=v`. Thus the guard for `(p,b,v)` holds.
Provenance supplies `Propose(v)` in `H`, so that delivery is enabled and
therefore present. This proves Cascade for every live participant.

There is no need to choose a permanent value for a correlation class. The
guard and `Strong` ensure that all prior deliveries related to a prospective
target agree. Classes may split along the appended chain; (13) prevents
later classes from joining values that an earlier guard separated.

### 6.4 Completion and correctness

The two phases add at most finitely many pairs from (14) and (15), with two
finite null sweeps between successive non-null additions. They therefore
terminate in a finite history. All old tuples and their strict pasts are
retained. Only members of `Live` act further, no new proposal is added, and
the fixed topology and correlation interpretation are unchanged.

The resulting model satisfies the exact fair-completion field. `ThyLive`
implies `fair_sequential`; `FullObservation` implies `fair_observes`, with the
same original tuple as an observation witness. The semantic liveness
conjuncts give the two liveness fields, and Section 5 gives Agreement without
assuming fairness. Together with Section 3.1, this establishes all five
abstract protocol properties and `Protocol.Correct`.

## 7. A shallow witness for every nonsingleton quorum

Fix `l,v,Q` as in Section 1 and choose distinct `q₀,q₁∈Q`. Designate `q₀`
as proposer and measure a delivery by `q₁`.

First suppose empty history is standard. Build these successive parallel
layers, stopping at the first nonstandard resulting history:

| Layer | Actors and event atoms | Causal depth |
|---|---|---|
| Proposal | `q₀ : Propose(v)` | `1` |
| Echo | every `q∈Q : Echo(v)` | `2` |
| Rank `n`, for `0≤n≤B` | every `q∈Q : Vote_n(l,v)` | `n+3` |

Each world observes the entire preceding history. Before the first
nonstandard layer its past is standard, and every normal rule is satisfied:
the proposal is free; echoes see it; `Q` supplies each certificate; all
values are `v`, so every non-equivocation and delivery guard holds. Each
layer has one world per actor and preserves global sequentiality.

If no nonstandard layer is reached before the rank-`B` layer, the measured
delivery has depth `B+3`. The final layer may itself be nonstandard: its
normal deliveries are still permitted because their strict past was
standard, and the environment admits exactly this boundary batch.

If the first nonstandard layer has depth `d≤B+2`, its history is an admitted
boundary. A full-history recovery delivery by `q₁` is then permitted at depth
`d+1≤B+3`: its value was proposed, and every old delivery, if any, has that
same value. To obtain exact depth `B+3`, first append `B+2−d` null worlds at
`q₁`, each observing the full current history, and then perform the delivery.

If empty history is nonstandard, use the third environment case instead.
Append `q₀`'s proposal above empty history, then a recovery delivery by `q₁`.
Its depth is two. Insert `B+1` full-history null worlds at `q₁` before that
delivery to obtain depth `B+3`.

All participants are sequential in each of these histories. Every tuple in
the measured cone is authored by `Q`. Every tuple at `q₁` strictly observes
the proposal by `q₀`, so `AfterProposal` holds. This also explains why the
assumption of two distinct quorum members is necessary for the stated cone
condition.

Apply the completion construction with exactly `Q` live. The measured tuple
and its strict past are retained unchanged, so its depth, honesty, `Q`-only
property, and `AfterProposal` property remain unchanged. No new proposal is
added. The unique proposed value and an actual live observation of it remain,
giving the Happy Termination antecedent as well as the measured delivery.

## 8. What this settles

For the finite vocabulary setting above, this is a negative answer to the
globally causal version of the existential `B+4` question under the literal
abstract protocol interface. It covers observer-dependent and history-dependent
correlation, extending the earlier exposure-only argument in
[`early-delivery-scope.md`](early-delivery-scope.md).

The construction uses exactly the asymmetry in the original environment
hypothesis: standard budget-`B` models must be accepted, but other models need
not be rejected. Recovery after a change of depth or coherence is what makes
arbitrary globally causal `κ` manageable. The acceptance of those extensions
does not violate `env → EnvOK`.

The measured shallow witness itself may be in this nonstandard recovery
environment. It still has exactly the three good-case cone properties in
`depth-gap.md` Section 5.1. The original theorem's conclusion ranges over all
`executionsOn T κ`, which requires `env` but does not independently impose
`Coherent ∧ DepthLE B` on the measured execution. A proposed strengthening
that adds that separate restriction is not refuted here.

The positive-depth fuse construction with original communication and hiding
completion in [`own-vote-recovery.md`](own-vote-recovery.md) is a different
result. This generic compiler deliberately uses full observation, including
silent participants' tuples. It does not exclude a stronger lower bound on
some topology for the smaller class requiring `HidingCompletion`, nor for a
class requiring `env → Coherent ∧ DepthLE B` in addition to coverage.
The separate construction in
[`hiding-clock-bound.md`](hiding-clock-bound.md) answers the positive-budget
hiding-completion question affirmatively: globally causal, globally coherent
correlation of depth at most one forces any chosen delivery threshold. Its
attaining protocol and witness stay standard.

The full compiler is a hand proof. The checked ingredients are the
single-vote depth safety argument, `CertificateSafety` for the positive-budget
boundary, `ZeroBudgetBatch` for the zero-budget boundary, and the history and
Knowledge lemmas cited above. No compiled generic `Protocol` record is claimed.
