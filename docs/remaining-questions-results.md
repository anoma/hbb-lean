# Results: infinite payloads and an exact quorum criterion

## What is settled

Both requested gaps are closed for **constant total correlation and one quorum
system used by every learner**. The result retains the original protected
correctness objective, the original environment, hiding completion, `ThyLive`,
all five fast guarantees, and the original slow-target `AfterProposal`
condition. It includes finite payload types and effectively encoded infinite
payload types such as `Nat`.

The exact general changing-exposure compiler and a complexity classification
for arbitrary finite exposure tables remain unresolved. The new result is
the constant-total/shared-quorum subcase explicitly permitted in the question.
Two additional negative results explain why neither arbitrary joint-sort
restriction nor literally every infinite type is a valid deployment model.

| Question | Result established here |
|---|---|
| Finite/infinite optimum equality, constant total correlation and shared quorums | Proved. Every finite payload alphabet with at least two values gives the same optimum as `Nat`, subject to the stated protected-target premises. |
| Optimal runnable protocol on that subclass | Constructed, with exact Boolean permission evaluators and an actual depth-three fast run in the same protocol. |
| A usable depth criterion on that subclass | Complete classification into 2, 3 and 4, decidable in `O(b³ n)` bit operations for a normalized quorum basis of size `b ≤ 2^n`. |
| Arbitrary joint learner/payload restriction | False: a checked family has optimum 2 before restriction and 3 afterwards. This changes learner constraints. |
| Computably enumerable permitted histories for every infinite type | Impossible under free proposal: enumerating permitted histories enumerates all payloads. |
| General stable changing exposure with effective countable payloads | Not settled by this update. No general hardness claim is made. |

## 1. Exact depth

Let `L` be the shared quorum system on `n` finite participants. Assume at
least two payload values and a nonempty protected target family. Define:

- **Hub:** a participant belongs to every quorum, and two quorums intersect
  in exactly that participant.
- **Pair:** the participant type has exactly two members, and every quorum
  is the whole participant set.
- **Double triple intersection:** every three quorums have at least two
  distinct participants in common. Repetition is allowed among the three
  quorums.

Then the exact original minimax depth is

\[
D^* =
\begin{cases}
2,&\mathsf{Hub}(L)\lor\mathsf{Pair}(L),\\
3,&\neg(\mathsf{Hub}(L)\lor\mathsf{Pair}(L))
   \land \forall U,W,R\in L,\ |U\cap W\cap R|\ge2,\\
4,&\text{otherwise}.
\end{cases}
\]

The criterion needs **two** common participants, rather than merely one.
Consequently 3-of-4 has optimum 4, whereas 4-of-5 has optimum 3.

Individual advertised budgets do not change this answer. Under constant
total correlation, the original environment equals its zero-budget version.
The proof uses that equality, without replacing the environment by a weaker
assumption.

The finite endpoint is
`DepthThreeClassification.depthCheck_optimum_budget`. The infinite endpoint
is `InfinitePayloadDepthClassification.depthCheck_optimum_budget`;
`nat_optimum` supplies the concrete computable fresh-value operation.
`finite_payload_equality` equates the two original minimax quantities.
[Finite theorem](../ModalDistribution/LowerBound/DepthThreeClassification.lean)
· [Infinite theorem and exact equality](../ModalDistribution/LowerBound/InfinitePayloadDepthClassification.lean)
· [Budget/environment equality](../ModalDistribution/LowerBound/ConstantTotalOptimumBounds.lean)

### Running time and examples

Supply a finite quorum basis with `b` distinct entries, each encoded as an
`n`-bit subset. Test Hub and Pair first, then intersect every triple of basis
quorums. Testing the basis suffices because enlarging a quorum cannot remove
a common participant. The triple test costs `O(b³ n)` bit operations; the
other tests fit within that bound. Since `b ≤ 2^n`, the bound is `O(8^n n)`
after reading and normalizing the input. Reading the protected list and
recognizing an empty target family adds its input length.

The complete runnable program is [quorum_depth.py](../tools/quorum_depth.py).
It returns the exact number and a finite certificate, including the quorums
and designated authors used by the depth-four lower bound.

```sh
python3 tools/quorum_depth.py --examples
python3 tools/quorum_depth.py --self-test
```

| Topology | Depth | Applicability |
|---|---:|---|
| Star | 2 | Hub branch of the new classification. |
| Principal quorum `{0,1}` on three participants | 3 | Every triple includes both 0 and 1; the extra participant excludes Pair. |
| Any two of three | 4 | Some triple intersection is empty. |
| Any three of four | 4 | Some triple intersection has exactly one member. |
| Any four of five | 3 | Every triple has at least two members. |
| Repaired crossed fuses | 4 | Existing checked result; changing correlation is outside this classifier. |
| `B+1` fuses | `B+3` | Existing checked result; changing correlation is outside this classifier. |

The last two rows retain their original proofs; the constant-total formula
is not claimed to evaluate those instances.
[Existing exact examples](topology-depth.md)

### Why the upper bound is three

For target `(a,v,Q,q)`, choose a proposer `p ∈ Q` different from `q`.
Construct the following exact causal history.

| Depth | Authors and labels | Strict past |
|---|---|---|
| 1 | `p` proposes `v`; each other `r ∈ Q \ {q}` emits auxiliary `vote 0 [v]`. | Empty. |
| 2 | Every `r ∈ Q` emits `vote 1 [v]`. | The entire depth-one layer. |
| 3 | `q` delivers `v` to learner `a`. | Every depth-two attestation and its predecessors. |

There is exactly one proposal. Every author belongs to `Q`; each author's
worlds form a causal chain. The designated deliverer has no depth-one world,
so all of its worlds observe the proposal and the original `AfterProposal`
condition holds. The finite input generates this construction for every
eligible quorum and designated deliverer, including quorum supersets.

The attestation must observe all initial commitments. Consider a competing
seed graft during completion. A sequential common author between the
competing quorum and the live quorum exposes that author's exact
attestation before its deep null seal. The attestation exposes the entire
competing initial layer. The double-triple condition then supplies a
participant in the old quorum, competing quorum and live quorum that is
different from the competing deliverer. Its original attestation and the
revealed competing initial commitment belong to the source history; its
source sequentiality forces their payloads to agree. The proof does not
assume that all live authors remain sequential in an arbitrary competing
graft.
[Construction](../ModalDistribution/LowerBound/DoubleTripleSeedConstruction.lean)
· [Agreement and completion safety](../ModalDistribution/LowerBound/DoubleTripleSeedSafety.lean)

### Why the condition is necessary

Choose an inclusion-minimal pair intersection `J = U ∩ W`. For any `q ∈ J`,
the set `S_q = (P \ J) ∪ {q}` meets every pair quorum intersection. Otherwise
there would be a nonempty pair intersection strictly below `J`. Hence
sequentiality of `S_q` suffices for the exact original environment.

Suppose a depth-three protocol exists. In any target cone, every world
authored by the designated deliverer has depth at least two by
`AfterProposal`. A different author's world has depth at most two and
therefore cannot observe such a designated-author world. Deleting the
designated author's worlds consequently leaves a hereditary history.

If `J ∩ R` is empty for a live quorum `R`, two opposite-payload cones can be
exchanged under hiding completion while keeping an admitted sequential
profile. If `J ∩ R = {q₁}` and `J` has another member `q₀`, use `q₀` and
`q₁` as the two designated deliverers. The source history has sufficient
sequentiality for `S_q₁`; the exchanged history has sufficient sequentiality
for `S_q₀`. Hiding completion preserves the visible extension, so Cascade
followed by Agreement produces a contradiction. Different designated
deliverers are essential in this singleton-intersection case.

If `J` is itself a singleton and no quorum omits its member, Hub holds.
Thus depth three implies Hub or double triple intersection. The protected
depth-two theorem supplies the Pair exception. The depth-four construction
then makes the classification exact.
[Checked hiding exchange](../ModalDistribution/LowerBound/TripleQuorumLower.lean)
· [Protected depth-two boundary](../ModalDistribution/LowerBound/ProtectedDepthTwoLower.lean)

## 2. Infinite payloads and the compiler

### Finite description

On this subclass the finite description consists of the participant list,
the shared quorum basis, the finite protected learner list and one protected
anchor. The correlation rule is the constant `true` rule for every learner
pair. The runtime additionally needs a computable payload encoding and
decidable equality. `Nat` is the concrete implementation; finite strings
can be encoded by natural numbers.

For the semantic construction, `FreshSupply.choose` selects a value outside
any finite list. For `Nat`, it is one plus the list maximum. On another
effectively enumerated infinite type, enumeration with equality testing
computes the same operation. Fresh supply alone does not imply that the type
is countable, so it is not by itself a runnable-input specification.

The full original environment is evaluated by a finite table of admitted
sequential-participant sets. There are at most `2^n` sets. On shared constant
total correlation, the table is computed from the quorum basis by testing
whether the set meets every pair quorum intersection. Its exactness is
proved for the entire learner universe, including unprotected learners.
[Executable full environment table](../ModalDistribution/LowerBound/ConstantTotalEnvironmentCertificate.lean)

For arbitrary stable exposure rules, an analogous finite admitted-profile
table exists and gives an exact environment evaluator. Computing it from
arbitrary infinite learner data is a separate requirement; the construction
`FiniteEnvironmentCertificate.ofInstance` is explicitly noncomputable.
This update does not claim that protected rows alone determine the full
environment.
[General finite environment certificate](../ModalDistribution/LowerBound/FiniteEnvironmentCertificate.lean)

### Equality with finite payloads

For this subclass, any finite alphabet with at least two distinct proposal
values gives the same numerical optimum as `Nat`. If one literally restricts
the joint learner/payload type while retaining `ℓ` distinct protected learner
names, the finite type must retain those names too: at least `max(2,ℓ)`
elements are needed. Since every learner has the same quorum system and
correlation row, adding further learner names introduces no new constraints.

This result is stronger than the tower cutoff on this subclass. It proves
equality of the optimum itself, hence equality of every decision
`D* ≤ d`. It does not extend the general changing-exposure cutoff theorem
across arbitrary learner/payload types.
[Exact cross-type equality](../ModalDistribution/LowerBound/InfinitePayloadDepthClassification.lean)

### Runnable rules and all guarantees

The compiler chooses the hub protocol, two-participant token protocol,
infinite rich-seed protocol, or empty-seed echo/ready protocol according to
the finite criterion. Each branch has an exact Boolean test for a finite
history. Enumerating finite hereditary histories over effectively encoded
labels and retaining those passing the test enumerates the permitted
histories, which is the requested notion of runnable.

The depth-three branch uses a finite list of payload-independent templates.
Every payload instantiates every relevant template. To evaluate safety
against this infinite family at history `H` for payload `v`, test only:

1. payloads that appear as actual event arguments in `H`;
2. the queried payload `v`;
3. one fresh payload absent from those arguments and different from `v`.

Every world in a seed for payload `u` has `u` as an event argument. If `u`
is absent from `H`, the seed and `H` have no identical worlds, and hereditary
closure excludes causal edges between them. The sequential-participant
profile of their union is therefore independent of which fresh `u` is
chosen. The exact environment table reduces all unused payloads to one
test. `safeCheck_spec` proves the resulting finite test equivalent to the
original infinite-family safety predicate.

Completion chooses a finite pool from all old event arguments and protected
names. Its finite seed slice also includes one unused guard payload. The
scheduler introduces only values from the pool, so that guard payload stays
unused throughout completion. Exact finite/infinite guard equivalence
therefore remains valid in every extension, including the hiding extension.
This is why the construction yields one protocol for all payloads rather
than independently chosen finite protocols.
[Infinite guard](../ModalDistribution/LowerBound/RichSeedFamilySafety.lean)
· [Exact finite slices](../ModalDistribution/LowerBound/RichSeedFiniteSlices.lean)
· [Completion and protocol](../ModalDistribution/LowerBound/RichSeedFamilyProtocol.lean)

`ConstantTotalOptimalProtocol.synthesize_optimal_protocol` assembles one
protocol at the computed optimum with `Local.CorrectOn`, hiding completion,
the exact original environment, original `ThyLive`, all five
`FastGuarantees`, every original slow target, and actual honest all-live
fast delivery at depth three. The same selected protocol serves every
protected learner, payload and designated deliverer.
[Combined guarantees and optimality](../ModalDistribution/LowerBound/ConstantTotalOptimalProtocol.lean)
· [Detailed compiler APIs](countable-constant-total-compiler.md)

`ConstantTotalRuleCompiler.compile` is the integrated executable procedure.
It returns the depth, a selected branch and a Boolean `checkHistory`
function. `ConstantTotalRuleCompiler.compile_spec` proves that this exact
function decides histories of the deterministically selected protocol,
that the same protocol has all the stated guarantees, and that its depth
is minimal among original correct hiding-completable protocols.
[Executable selector](../ModalDistribution/LowerBound/ConstantTotalRuleCompiler.lean)
· [Exact selector and optimal-protocol specification](../ModalDistribution/LowerBound/ConstantTotalSelectedProtocol.lean)

A concrete unbounded-payload execution is available:

```sh
lake env lean --run scripts/rich-seed-nat-demo.lean 123456789012345678901234567890
```

It computes the 4-of-5 optimum as three, constructs 25 templates and 16
admitted environment profiles, and accepts a free proposal, a depth-three
slow prefix and a depth-three fast prefix under the same infinite-family
rules. The payload is supplied after the finite tables are computed.
[Runnable demonstration](../scripts/rich-seed-nat-demo.lean)

The integrated selector is exercised across all four protocol branches:

```sh
lake env lean --run scripts/constant-total-compiler-demo.lean 123456789012345678901234567890
```

This checks the star, the two-participant exception, the principal-pair
system on three participants, 4-of-5 and 2-of-3. In every case, the same
computed history test accepts the free proposal, an optimum-depth slow
prefix and a depth-three fast prefix.
[All-branches executable demonstration](../scripts/constant-total-compiler-demo.lean)

## 3. Two obstructions outside the positive subclass

### Restricting the joint type can change the optimum

Fix any `m`. Take participants `{0,1,2}`, protected learner `[0]`, zero
budgets, total constant correlation, and `Nat` as the joint sort. Let learner
`h=m+2` have principal quorum `{0}`; every other learner has principal quorum
`{0,1}`. The exceptional unprotected learner forces participant 0 to be
sequential in the full original environment, so the hub protocol gives
exact optimum two.

Restrict the joint type to `Fin(m+2)`. The exceptional learner disappears.
The original environment of the restricted instance permits histories with
participant 1 sequential and participant 0 nonsequential. Every retained
learner now has principal quorum `{0,1}` on three participants, so its exact
optimum is three. Both instances satisfy the original stability premise and
have a nonempty environment. The retained finite type can be arbitrarily
large.

This refutes a universal joint-sort restriction argument. It does not
refute a payload-only cutoff preserving the learner universe and the exact
environment, which is the distinct general question still open here.
[Checked exact 2-versus-3 family](../ModalDistribution/LowerBound/PayloadDomainRestrictionExact.lean)

### Literally arbitrary infinite types cannot be runnable

Free proposal permits a singleton proposal history for every payload. If
all permitted finite histories could be enumerated, extracting their finite
lists of event arguments would enumerate every payload. For payload type
`(Nat × Nat) → Bool`, diagonalization proves this impossible. The checked
obstruction requires no disputed safety assumption and is stronger than
the failure of computable enumeration: it excludes any countable listing.

Therefore a positive deployment compiler must require effectively encoded
payloads. This is a necessary input restriction; it does not modify
`Local.CorrectOn`, hiding completion, latency, or `ThyLive`.
[Free-proposal enumeration obstruction](../ModalDistribution/LowerBound/PayloadEnumerationObstruction.lean)

## 4. Verification and remaining questions

Run:

```sh
lake build
python3 scripts/check-update-10.py
python3 tools/quorum_depth.py --self-test
lake env lean --run scripts/rich-seed-nat-demo.lean 123456789012345678901234567890
lake env lean --run scripts/constant-total-compiler-demo.lean 123456789012345678901234567890
```

The full build passed with Lean 4.24.0-rc1: 599 build jobs. The source audit
scanned 602 Lean files, found no proof holes or declared axioms, and checked
all relative file links without finding a broken link. The axiom audit checks the
main endpoints against `propext`, `Classical.choice` and `Quot.sound`.
The Python classifier checks every nonempty pairwise-intersecting antichain
basis on one through four participants: 95 systems. These finite checks
supplement the general Lean proofs.

The remaining mathematical scope is explicit: general changing exposure,
constant non-total correlation, and distinct learner quorum systems are not
covered by the new exact classifier or infinite optimal compiler. The
general finite cutoff is not promoted to an infinite theorem, and no
NP-hardness, PSPACE-hardness or non-elementary lower bound is asserted.

[Source and link audit](verification-source-update-10.json)
· [Full build log](verification-run-update-10.txt)
· [Classifier checks](verification-quorum-classifier.json)
· [Compiler demo output](verification-compiler-demo.txt)
· [Independent review](constant-depth-review.md)
