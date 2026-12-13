# Exact depth for a shared quorum system and constant total correlation

When every learner uses one quorum system and every pair of learners is
correlated, the optimal delivery depth is 2 if there is a compulsory hub or
exactly two participants, 3 if every three quorums share at least two
participants, and 4 otherwise. The test runs in time cubic in the quorum basis
and holds for finite payload types and for `Nat`.

## The result

Let `P` be a finite nonempty participant type, let `L` be a semifilter on
`P`, and give **every learner** the quorum system `L`. Let correlation be
constant and total: `κ(p,h,a,b) = true`. Assume at least two payload values
and a nonempty protected target family. For a finite value type, and also
for `Nat` payloads, the exact original protected optimum is

\[
D^*=\begin{cases}
2,&\mathsf{Hub}(L)\lor\mathsf{Pair}(L),\\
3,&\neg(\mathsf{Hub}(L)\lor\mathsf{Pair}(L))
   \land\forall U,W,R\in L,\ |U\cap W\cap R|\ge2,\\
4,&\text{otherwise}.
\end{cases}
\]

The two depth-two alternatives are:

- `Hub(L)`: some participant belongs to every quorum, and two quorums
  intersect in exactly that participant.
- `Pair(L)`: there are exactly two participants, and every quorum is the
  whole participant set.

The number three is characterized by **two distinct common participants in
every triple**, not merely a nonempty triple intersection. Repeated quorums
are permitted in the triple quantifier.

The theorem uses the original `Local.CorrectOn`, hiding completion and
`ThyLive` conventions. A target still specifies the protected learner,
payload, entire quorum and designated delivery author. Quorum supersets are
included. Its good execution has one actual proposal, exactly that quorum
live, and an honest quorum-only slow-delivery cone satisfying `AfterProposal`.
One protocol serves every target. No determinism, fixed proposer, ban on
auxiliary initial actions, or changed latency definition is assumed.

`DepthThreeClassification.depthCheck_optimum` proves attainment and the
matching lower bound against every original protocol. `depthCheck_eq_firstOn`
identifies the executable answer with the existing protected minimax
definition. `depthCheck_optimum_budget` extends the equality to every
individual advertised budget function. The latter uses the checked
fact that constant total correlation makes the original budgeted environment
equal to its zero-budget environment.

[Classification and exact optimum](../ModalDistribution/LowerBound/ConstantTotal/DepthThreeClassification.lean)
· [Budget-independent environment](../ModalDistribution/LowerBound/ConstantTotal/ConstantTotalOptimumBounds.lean)

`InfinitePayloadDepthClassification.nat_optimum` proves the same result for
unbounded natural-number payloads. `finite_payload_equality` proves equality
of the original minimax quantities across the finite and infinite types.
More generally, the semantic proof works with a function choosing a fresh
value outside each finite list. To obtain a computable history enumerator,
the payload type must additionally have an effective encoding/enumeration;
`Nat` supplies both requirements. A fresh-value function alone does not
imply countability.
[Infinite optimum and equality with finite types](../ModalDistribution/LowerBound/ConstantTotal/InfinitePayloadDepthClassification.lean)

This is a complete answer to the constant-total, shared-quorum subcase of
Question 2 in [final-optimality-questions.md](final-optimality-questions.md),
and proves finite/infinite optimum equality in that same subcase of
Question 1. It gives no closed formula for general changing exposure tables
or for constant non-total correlation with several unrelated learner classes.
For finite exposure tables with finite values the optimum is still computable
by a terminating search; see [changing-exposure-depth.md](changing-exposure-depth.md).

## The executable test and its cost

Supply a finite basis `B` for `L`: a set is a quorum exactly when it includes
some listed basis quorum. Remove duplicate entries. A basis with `b` distinct
subsets has `b ≤ 2^n`, where `n = |P|`.

First test the two depth-two alternatives. If neither holds, test
whether every three basis quorums have two distinct common participants.
If so return three; otherwise return four. It suffices to test basis quorums:
enlarging any of the three sets cannot remove either witness participant.

With each subset stored as an `n`-bit vector, the triple test takes
`O(b³ n)` bit operations, hence `O(8^n n)`, in addition to reading and
normalizing the input. The hub and exceptional pair tests fit within this
bound. This computation does not enumerate target histories, continuation
states, or candidate protocols. The protected-list length affects reading
the input and recognizing whether it is empty; it does not affect the
nonvacuous formula.

The input-size qualification is necessary: an input with arbitrarily many
duplicate basis entries must first be read. The exponential bound concerns
the normalized finite description. The original general optimizer remains
available outside this theorem's scope.

[Lean Boolean test and exact specification](../ModalDistribution/LowerBound/ConstantTotal/DepthThreeQuorumCheck.lean)
· [Runnable JSON classifier](../tools/quorum_depth.py)

Example:

```sh
python3 tools/quorum_depth.py <<'JSON'
{"participants":5,"quorums":[[0,1,2,3],[0,1,2,4],[0,1,3,4],[0,2,3,4],[1,2,3,4]],"protected_learners":1,"payload_values":2}
JSON
```

This returns depth three and a certificate recording that every triple
intersection has at least two members. For depth four the program returns
the quorums and designated deliverers used in the lower-bound argument.
For depth two it returns the hub witness or the two-participant exception.
An empty protected list or fewer than two participants gives no eligible
target, so the least target cap is zero. The classifier requires at least
two payload values; singleton payload semantics are outside its interface.

## Why three is attainable

Assume every triple of quorums has two distinct common participants.
Fix an eligible target `(a,v,Q,q)`. Choose any `p ∈ Q` with `p ≠ q`.
Construct this concrete prefix:

| Depth | Authors | Event and exact causal requirement |
|---|---|---|
| 1 | Each `r ∈ Q \ {q}` | `p` proposes `v`; every other author emits the auxiliary event `vote 0 [v]`. All strict pasts are empty. |
| 2 | Each `r ∈ Q` | Emit `vote 1 [v]`, with the whole initial layer as strict past. |
| 3 | `q` | Deliver `v` to learner `a`, observing every depth-two attestation and its initial predecessors. |

Every participant's tuples in this cone form a causal chain. Only `p`
proposes. All authors belong to `Q`. The designated deliverer has no
initial tuple, and both its attestation and delivery observe the proposal,
which proves the original `AfterProposal` requirement. Auxiliary initial
commitments by the other participants are permitted by the existing model;
the lower bound also permits them.

All target prefixes are admitted simultaneously. The computable
`DoubleTripleFiniteAssembly.seedHistory` enumerates all eligible finite
target keys and takes their literal hereditary union. Its target-key
enumeration scans participant subsets, so it includes quorum supersets and
every designated author. This is a direct construction; no search over
candidate history syntax is used.

[Exact three-layer prefix](../ModalDistribution/LowerBound/ConstantTotal/DoubleTripleSeedConstruction.lean)
· [Computed all-target seed history](../ModalDistribution/LowerBound/ConstantTotal/DoubleTripleFiniteAssembly.lean)

### Agreement between early deliveries

Two admitted early certificates use quorums `Q₀,Q₁`. The original constant
total environment supplies a sequential participant in `Q₀ ∩ Q₁`.
Its attestations for the two certificates cannot have different payloads.
Each attestation has only initial commitments as predecessors, so distinct
attestations cannot precede one another; equality of their event labels
forces equality of their payloads. Hence early deliveries agree.

### Safe completion after a hidden early delivery

Let an old early certificate for payload `v` use quorum `Q₀`. Let `R` be a
live quorum. A completion first gives each live author a null seal deeper
than every seed tuple. Consider any competing early certificate for payload
`u`, with quorum `Q₁` and designated deliverer `q₁`, whose union with the
visible sealed history satisfies the original environment.

The competing graft's environment supplies a sequential author in
`Q₁ ∩ R`. Because its live-author seal is deeper than the competing
attestation, sequentiality requires that exact attestation to precede the
seal. It is therefore already in the visible history. That attestation
reveals **every** initial commitment of the competing certificate.

Choose

\[
s\in Q_0\cap Q_1\cap R,\qquad s\ne q_1.
\]

The double triple condition supplies this author. The competing certificate
has an initial `u` commitment authored by `s`, now visible. The old
certificate has a `v` attestation authored by `s`. In the **original**
completion prefix, `s` is live and sequential. Thus its initial `u`
commitment must precede its `v` attestation. Every initial predecessor of a
`v` attestation commits to `v`, so `u = v`.

This proof does not assume that live authors remain sequential in a
competing graft. It uses the sequential author supplied by that graft only
to reveal an attestation, then uses original live sequentiality at `s`.
This distinction is needed because Agreement is required even on
non-fair admitted grafts.

### Happy termination and the fast path

For a unique-proposal case, the same deep-seal argument reveals a competing
certificate's actual proposal. Uniqueness makes its payload equal to the
required payload. These two arguments discharge the existing finite Happy
and Cascade safety checks for the seed-ready compiler. Its established
echo/ready continuation therefore gives ordinary and hiding completion,
protected correctness and the original `ThyLive`.

The same compiled protocol retains all five `FastGuarantees` and has an
all-live, honest, unique-proposal fast delivery at depth three. Its initial
fast layer has the proposal plus fresh startup announcements; public
echoes occupy depth two and fast delivery occupies depth three.
`DoubleTripleFastCompiler.compile_fast` states both the slow and fast
properties for **one** returned protocol.

[Seed safety and completion obligations](../ModalDistribution/LowerBound/ConstantTotal/DoubleTripleSeedSafety.lean)
· [Combined protocol and actual fast witness](../ModalDistribution/LowerBound/ConstantTotal/DoubleTripleFastCompiler.lean)
· [Existing executable local-rule interpreter](../ModalDistribution/LowerBound/SeedCompiler/SeedReadyFastExecutable.lean)

## Why the remaining cases require four

Suppose a correct hiding-completable protocol serves all protected targets
within three. The argument uses only one protected learner and two distinct
payload values; the payload type need not be finite for this lower bound.

Choose an inclusion-minimal intersection `J = U ∩ W` of two quorums. For
every `q ∈ J`, the participant set

\[
S_q=(P\setminus J)\cup\{q\}
\]

meets every pairwise quorum intersection. Otherwise some pair intersection
would be a proper subset of `J` omitting `q`, contrary to minimality.
Consequently requiring every participant in `S_q` to be sequential is
enough to satisfy the exact original constant-total environment. The
participants in `J \ {q}` may have incomparable tuples.

### An empty triple intersection

If `J ∩ R = ∅` for some quorum `R`, choose `q₀ = q₁ ∈ J`. Take two
depth-at-most-three target cones, with different payloads, using `U,W`
and designated author `q₀,q₁` respectively. Delete the designated author's
tuples from each cone to obtain hereditary visible histories.

The deletion preserves heredity because a non-designated tuple in such a
cone cannot observe a designated-author tuple: the former has depth at
most two, while `AfterProposal` forces the latter to have depth at least
two, and a predecessor has strictly smaller depth.

Retain the first complete cone and the second visible history. This union
is admitted with all `S_q` sequential. Complete it with `R` live, hiding the
first designated author's tuples. Cascade gives a live delivery of the
first payload. Delete the hidden tuples from that completed execution and
graft the second full cone. Local closure admits every retained tuple;
hiding ensures no retained new tuple depends on a deleted tuple. The
original environment still holds with `S_q` sequential. The resulting
history has two different delivered payloads, contradicting Agreement.

### A singleton triple intersection

Suppose `J ∩ R = {q₁}` and `J` has another member `q₀`. Use `q₀` as the
designated author of the first target and `q₁` for the second. The same
exchange uses two sequential profiles:

\[
S_{q_1}\quad\text{before completion},\qquad
S_{q_0}\quad\text{after replacing the hidden cone}.
\]

Both profiles satisfy the original environment by minimality. Since
`q₀ ∉ R` and `J ∩ R ⊆ {q₁}`, the first prefix has every live author
sequential. After the exchange, the new history retains enough
sequential authors for `S_{q₀}`. Agreement again gives a contradiction.

If the minimal intersection is the singleton `{h}`, the empty-triple
argument forces `h` to belong to every quorum. This is exactly the hub
alternative. Thus depth three implies `Hub(L)` or double triple
intersection. The protected depth-two theorem supplies the remaining
exceptional pair boundary. Four is attained by the original zero-budget
construction, so the lower bound is exact.

[General two-author hiding exchange and depth-three boundary](../ModalDistribution/LowerBound/ConstantTotal/TripleQuorumLower.lean)
· [Depth-two boundary for one protected learner](../ModalDistribution/LowerBound/ConstantTotal/ProtectedDepthTwoLower.lean)

## Examples and scope relative to the requested table

| Quorum system | Exact depth | Reason |
|---|---:|---|
| `{0,1}`, `{0,2}` on three participants | 2 | Compulsory hub `0`; basis intersection is `{0}`. |
| Principal `{0,1}` on three participants | 3 | Every triple intersection includes `0,1`; there is an outside designated deliverer, so the pair exception fails. |
| Any two of three | 4 | The three basis quorums have empty intersection. |
| Any three of four | 4 | Some triple intersection is a singleton. |
| Any four of five | 3 | Every triple intersection has at least two members. |
| Both participants, on exactly two participants | 2 | Exceptional pair case. |

For threshold quorums of size at least `k` on `n ≥ 3` participants, with
`2k > n`, the minimum triple intersection size is `max(0,3k−2n)`.
The lower bound follows by taking complements; it is attained by arranging
three complements of size `n−k` with largest possible union. There is no
hub/pair exception in this range. Hence the classification reduces to

\[
D^*=3\iff 3k\ge2n+2,
\qquad D^*=4\iff 3k\le2n+1.
\]

The repaired crossed fuses and the `B+1`-fuse family have changing
correlation and fall outside this classifier's scope. Their checked
values are four and `B+3` respectively
([topology-depth.md](topology-depth.md)). The constant-total formula does
not evaluate those instances.

## Verification

```sh
lake build
lake exe axiom-audit
python3 tools/quorum_depth.py --self-test
```

The finite program independently checks the certificates for every
nonempty pairwise-intersecting antichain basis on one through four
participants: 95 quorum systems. It also compares the direct triple test
with the minimal-pair-intersection condition used by the lower bound.
The separate Lean proofs establish the general theorem; the finite
enumeration is not used as a substitute for it.

[Executable verification results](verification-quorum-classifier.json)

`lake exe axiom-audit` checks that every declaration in the library depends
only on `propext`, `Classical.choice` and `Quot.sound`, which catches `sorry`
and custom axioms.
