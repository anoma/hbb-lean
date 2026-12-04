# Optimal depth on a fixed topology

## Update 10: exact constant-total classification and infinite payloads

For one quorum system used by every learner and constant total correlation,
the original optimum is two at the hub/pair boundary, three when every
triple quorum intersection has two distinct participants, and four otherwise.
The criterion has a single-exponential decision procedure. It is checked
for finite types with at least two payloads and for `Nat` payloads, with
equality of the two original minimax quantities. The infinite rich-seed
compiler retains the original correctness, hiding, network and fast
guarantees. General changing exposure remains outside this result.
[Exact criterion and proofs](constant-total-classification.md) ·
[Payload obstructions and exact guards](infinite-payload-results.md)

The following update sections retain their historical scopes.

## Update 09: finite payload-target cutoff

For each candidate depth, a computable number of distinct scored payloads
suffices for full-target feasibility in the same finite exposure instance.
The reduced depth search computes the original optimum and returns exactly
the preceding optimal fast protocol. Correctness, allowed proposals,
learner identifiers and the original environment still range over the full
ambient value type. Two-payload sufficiency and the exact infinite-payload
compiler remain open.
[Formula, runnable search, checked proofs and remaining questions](payload-target-cutoff.md)

The following update sections retain their historical scopes.

## Update 08: exact optimum and an actual depth-three fast path

The finite-exposure optimizer now returns one protocol with both the exact
original slow optimum and an honest all-live fast delivery at depth three
with exactly one proposal world. The transformation preserves the original
correctness, hiding completion, `ThyLive`, environment, individual budgets
and all five fast contracts. The remaining open issue is the exposure-only
two-value/infinite-value reduction.
[Construction, proof and remaining issue](optimal-fast-witness.md)

The update sections below record their historical scopes. Update 08 closes
the general fast-witness issue stated in update 07.

## Update 07: exact computation for every finite exposure table

Changing protected correlation rows are now covered. A terminating finite
search computes the original optimum for finite participants and values,
with individual budgets and a finite protected learner list. Its actual
compiled protocol retains the original environment, correctness, hiding
completion, `ThyLive` and all five `FastGuarantees`; necessity gives the
matching lower bound against every original protocol. The exposure-only
two-value/infinite-value reduction and a general one-proposal depth-three
fast witness remain open.
[Finite formula, compiler, proof and remaining issues](changing-exposure-depth.md)

Updates 03–06 below record earlier scopes; their open finite-exposure
questions are superseded by update 07.

## Update 06: exact synthesis with fixed protected exposure rows

The exact finite optimizer now permits changing unprotected rows. Zero
budgets on protected learners suffice even when other budgets are positive.
A finite scope check recognizes the more general case of fixed protected
rows and fixed rows related to them. The actual returned protocol attains
the original protected optimum with the original environment, hiding,
`ThyLive`, `FastGuarantees` and depth-three fast witnesses. General changing
protected rows and exposure-only binary sufficiency remain open.
[Algorithm, strict extension example and proofs](protected-exposure-depth.md)

## Update 05: exact synthesis for fixed admitted exposure rows

A finite profile check now selects every exposure instance whose admitted
correlation rows are fixed, including every zero-budget instance. The exact
optimizer handles non-total relations and empty rows, retains the entire
original environment and individual budgets, and returns one runnable
protocol attaining the original protected optimum with hiding completion,
`ThyLive`, `FastGuarantees` and a depth-three fast witness. The answer is two,
three or four for a nonempty target family, and zero otherwise.
`StaticExposureSynthesis.checked_rows` and `zero_budget` are the checked
endpoints. Changing admitted rows and exposure-only binary sufficiency remain
open. [Finite check, algorithm, proof and scope](static-exposure-depth.md)

**Update 04.** The finite-history optimum below now has a terminating exact
algorithm and an explicit executable compiler on the constant-total-correlation
subclass, including finite protected lists and individual budgets. General
changing exposure rows remain unresolved.
[Finite synthesis, proof and scope](finite-exposure-depth.md)

Fix a topology T, its correlation rule κ, and the advertised budget B. Compare protocols with the same standard environment, the original restricted `ThyLive` communication rules, agreement, both termination properties, and hiding completion. A target (a, v, Q, q) fixes the learner, application value, quorum and delivery author. The quorum must have a member distinct from q. Its honest good execution has exactly Q live, exactly one proposal world, the Happy Termination antecedent, and an explicit delivery whose cone is honest, uses only Q, and satisfies `AfterProposal`. The schedule may choose the proposal author. [Target and Within](../ModalDistribution/LowerBound/TopologyDepthSynthesis.lean)

For each target take the **minimum** delivery depth over its good executions. For one protocol take the **maximum** of these minima over all targets. Finally take the **minimum** over protocols. The protocol must serve all targets at once. This minimum does not impose
`FastGuarantees`; attaining it while preserving those additional contracts
requires a separate construction. Choosing a different protocol for each value exchanges two quantifiers. On the two-out-of-three topology a protocol can privilege one value at depth three, while the same swing acceptor cannot receive two different values on the two side quorums both within depth three. Maximizing the fixed-instance optimum over a class of topologies is another operation. The positive-budget B + 3 bound is sharp for that class and can overestimate a particular instance. [Asymmetric witness](../ModalDistribution/LowerBound/AsymmetricProtocol.lean) · [Three-acceptor lower and matching upper bounds](../ModalDistribution/LowerBound/LocalThreeAcceptors.lean) · [Positive-budget upper bound](../ModalDistribution/LowerBound/FrozenRecoveryOptimality.lean) · [Fuse lower bound](../ModalDistribution/LowerBound/Theorem.lean)

## Update 03: computation within the delivery-invariant class

The new follow-up result stays within `DeliveryInvariant.Invariant` on **both**
branches of a halting reduction. Four participants, six fixed learner/value
names, fixed principal quorums and budget one give exact original slow optimum
**three for nonhalting and four for halting**. A separate two-prefix argument
excludes a uniform optimal compiler with computably enumerable finite
permissions, including one additionally required to preserve the fast contracts.

A second computable delivery-invariant instance has unrestricted optimum four,
while every binary payload restriction admits all its targets within three.
The comparison retains all learner names and quorums; it explicitly restricts
admissible proposal payloads. This counterexample is proved not exposure-based.

The finite exposure-table questions remain open here: neither a general exact
optimum algorithm nor an optimal executable compiler is proved, and binary
sufficiency in that narrower class is unresolved. The new executable finite
profile test decides the original environment under its stability premise;
it does not decide protocol feasibility.
[Question-by-question results, proofs and remaining gap](delivery-invariant-depth.md)

## Computability and additional exact instances

The full history-dependent class has no computable exact optimum function, even
when participants, values, quorums and budget are fixed and the correlation is
given by a terminating finite-history program. A five-participant, two-value,
budget-one family has exact optimum **three for nonhalting machines and five for
halting machines**. Its stability, null invariance, exact standard environment,
upper protocols and lower bounds are checked. The executable bounded interpreter
and its correlation evaluator are also checked; the undecidability consequence
uses the classical halting theorem. An effective uniformly optimal rule compiler
would enumerate the nonhalting machines by its finite early-delivery prefixes.
This argument needs only uniformly computably enumerable local permissions,
not decidable fairness. [Reduction and operational assumptions](effective-topology-depth.md)

This negative result concerns correlation programs that inspect event history.
It does not establish undecidability of a finite exposure truth table. The
following additional exact instances have constructive upper bounds:

| Instance | Exact minimax | Checked result |
|---|---:|---|
| Principal quorum `{0,1}` on three participants; total correlation; zero budget | 3 | [Principal.optimum_three](../ModalDistribution/LowerBound/PrincipalTopologyOptimum.lean) |
| Repaired crossed-fuse topology; budget one | 4 | [Crossed.optimum_four](../ModalDistribution/LowerBound/CrossedTopologyOptimum.lean) |
| Compulsory-hub star, now retaining the fast contracts and arbitrary values/individual budgets | 2 | [HubFast.Star.combined_budget](../ModalDistribution/LowerBound/HubFastStar.lean) |
| Exposure star with one actual row change, now retaining fast contracts | 2 | [HubFast.Exposure.combined and exact_change](../ModalDistribution/LowerBound/HubFastExposure.lean) |

The principal example's worst target uses a deliverer outside the minimal
quorum, in an eligible superset quorum. The hub construction preserves the
original fast-delivery guard while restricting hub echoes to agree with earlier
hub endorsements. Its [local interpreter and replay](../ModalDistribution/LowerBound/HubFastExecutable.lean)
are executable, with proved correspondence to the rules. The older slow-only
star below remains a separate construction.

## An exact synthesis criterion

For the finite, exposure-based class, `Synthesis.optimum_of_exposure` characterizes the instance optimum as the first feasible integer from 0 through B + 3. A nonempty target family raises the lower endpoint to two because `AfterProposal` gives the delivery a strict predecessor, and every world has depth at least one. With no eligible targets, the worst-target requirement is vacuous and its least bound is zero. The positive-budget theorem assumes a standard-environment seed and the original last-tuple environment stability. `Synthesis.optimum` also applies to the action-independent stable, null-invariant class. Both theorems quantify over every learner and value of the finite joint Lean sort. [Criterion and bounds](../ModalDistribution/LowerBound/TopologyDepthSynthesis.lean) · [Universal lower endpoint](../ModalDistribution/LowerBound/ZeroBudgetStar.lean)

The test for a candidate n uses a table whose entries are **finite hereditary histories**. There is one entry for each good target and one for each completion request. A completion request specifies an old history, a prospective live set, a list of visible old worlds, and a mode. In ordinary mode, a reply retains the old history, marks exactly the specified participants live, allows only their new actions, and adds no proposal. In hiding mode, new live-authored worlds may observe only the specified visible old worlds from the original prefix. These are precisely the two separate closure requirements in the abstract interface. [Request, Legal and Extends](../ModalDistribution/LowerBound/TopologyDepthSynthesis.lean) · [Ordinary completion](../ModalDistribution/LowerBound/Statement.lean) · [Hiding completion](../ModalDistribution/LowerBound/OneRound.lean)

Given the table, derive which event worlds are available by the following three rules. A world has a fixed author, label, and literal strict causal prehistory. A finite history is supported when each of its non-null worlds has a derivation.

1. Every actual world of a target reply is available.
2. A freely added proposal is available when every non-null world of the old history is already available. Its parameters are the old and new histories, the proposal world, and the exact one-world-extension relation from the protocol definition.
3. Every actual world of a completion reply is available once its old history is supported and admissible and its live/visibility request is legal.

Use the **least** relation generated by these rules. Thus two replies cannot justify one another solely by a cycle. An eligible good reply must admit a model in the specified environment satisfying full `ThyLive`, the semantic Happy and Cascade implications, and the target at depth at most n. Every due completion reply must admit the same terminal semantics and meet its extension conditions. Finally, reject a table if any admissible finite history assembled from available worlds violates Agreement. This last test includes grafts drawing their worlds from different replies. [Built, Supported, Due and Passes](../ModalDistribution/LowerBound/TopologyDepthSynthesis.lean)

The equivalence has two directions. Given a protocol, choose a concrete fair reply to every request for which it has one. Induction on a world's derivation proves that some execution on the specified (T, κ) admits that tuple. Local closure then admits every supported graft on this instance. Proposal freedom handles the second derivation rule, and the two completion fields handle the third. Correctness supplies the safety and terminal checks. Conversely, given a passing table, admit every history whose non-null worlds have derivations. These permissions are local, because they depend on the same world tuple in every execution. The free-proposal derivation provides proposal freedom. Each legal completion reply is itself supported by the third derivation rule, and the visible-list test suffices for an arbitrary visible set after restriction to the finite old history. Declare a model fair when it satisfies full `ThyLive` and the two semantic termination implications. The table proves fair extensions actually exist, and the graft test proves Agreement. This extraction applies to the repository's abstract protocol class, which permits semantic fairness predicates. [table_of_protocol, protocol_of_table and iff_protocol](../ModalDistribution/LowerBound/TopologyDepthSynthesis.lean)

Only the range of candidate **depths** is finite. Requests include arbitrarily long finite histories and their reply histories have unbounded size. The criterion is an exact mathematical function of the instance. The proof supplies neither a terminating decision procedure for the existence of a passing table nor a closed-form invariant of the quorum hypergraph. The next example evaluates the criterion using an explicit construction and matching lower bound. [first and first_spec](../ModalDistribution/LowerBound/TopologyDepthSynthesis.lean)

The fuse value is now stated directly for the same all-target objective:
`TopologyDepth.Fuse.finite_optimum` proves `D* = B+3` on the canonical finite
instance for every `B ≥ 1`. Its upper bound serves all targets with one
protocol; its lower bound uses the distinguished main-quorum target.
[Exact all-target fuse theorem](../ModalDistribution/LowerBound/FuseTopologyOptimum.lean)

## Finite exposure environments and payload scope

Under the original stability premise, exposure-based environment validity
depends only on the final set of sequential participants. A finite quorum
basis, finite covers of all participants and values, the exposure truth table
and individual budgets suffice for the executable `validProfiles` and
`environmentCheck`. The proofs retain the entire original budget function.
This finite environment test does not decide existence of a passing reply
table. [Exact evaluator and limits](delivery-invariant-depth.md)
· [finite_environment_spec](../ModalDistribution/LowerBound/ExposureProfileEnvironment.lean)

No proved binary reduction removes the finite-value hypothesis of the synthesis
theorems. For delivery-invariant programs, binary sufficiency is false even
when every pair is considered and all learner names and quorums remain fixed.
The analogous exposure-only question remains unresolved.
[Precise input restriction and counterexample](delivery-invariant-depth.md)

## The zero-budget classification

For any finite nonempty standard environment at budget zero satisfying the original last-tuple environment stability and null-layer invariance, the same synthesis test has an upper endpoint of four. Use the existing last-tuple protocol at budget zero. On each eligible quorum a proposer acts at depth one, the quorum echoes at depth two and votes at depth three, and the designated participant delivers at depth four. The generic backward-rule proof admits this prefix, stability admits its fully sequential history in the standard environment, and ordinary fair completion preserves its unique proposal and the chosen delivery. Thus for a nonempty target family the exact instance optimum is the first passing test among **2, 3, and 4**. The criterion leaves feasibility of a particular reply table as the unbounded problem described above. [Zero.prefix_backward, upper and optimum](../ModalDistribution/LowerBound/TopologyDepthZero.lean)

For a nondegenerate two-out-of-three topology with constant total correlation and at least two distinct values, the test returns **4**. Any protocol serving all targets within a common bound must handle two targets for the same learner and swing deliverer z. It must serve one value using {x,z}, and the other using {y,z}. The honest quorum restriction excludes the other side participant, and `AfterProposal` forces each world authored by z in either delivery cone to have depth at least two. The crossing-quorum lower bound therefore puts at least one of the two deliveries at depth four or later. The upper construction gives four to both targets and to every other target. [Zero.tri_lower and tri_optimum_four](../ModalDistribution/LowerBound/TopologyDepthZero.lean) · [one_round_depth](../ModalDistribution/LowerBound/OneRound.lean)

## A topology with optimum two

Take three participants 0, 1, and 2, two application values, and the minimal quorums {0,1} and {0,2} for both learners. Every quorum contains 0. Those two quorums intersect only at 0, so self-correlation forces 0 to be sequential through the standard environment condition. Conversely, a sequential 0 witnesses every required intersection, including at every possible strict past. The same argument works on any topology with a participant in every quorum and a permanently correlated pair of quorums whose intersection consists of that participant alone. [env_equiv and Star.environment](../ModalDistribution/LowerBound/ZeroBudgetStar.lean)

One protocol serves all application values. A proposal by 0 with no earlier world of 0 endorses its value. A delivery by 0 also endorses its value and requires an observed proposal with that value and agreement with every endorsement in 0's past. All proposals remain free, including later proposals by 0. A different participant delivers only after observing an endorsement. Sequentiality of 0 gives agreement of all endorsements. If a quorum is live, 0 is live. Under the two local forward obligations, an observed proposal prompts a live 0 to deliver some value, and an observed endorsement prompts a live participant to deliver its value for each learner. The original `ThyLive` event and knowledge schemes suffice for dissemination and hidden-delivery recovery. Finite saturation on the permitted visible prefix supplies ordinary and hiding completion. [Permissions, agreement, liveness and completion](../ModalDistribution/LowerBound/TopologyDepth.lean)

| Specified deliverer | First actual world, depth 1 | Second actual world, depth 2 |
|---|---|---|
| q ≠ 0 | 0 proposes v, with empty past. | q observes that initial proposal and delivers v. |
| q = 0 | A distinct p ∈ Q proposes v, with empty past. | 0 observes the proposal and delivers v, with no earlier endorsement. |

Fair completion retains the two worlds and adds no proposal. Every learner, value, quorum and designated deliverer attains the lower bound two. Inserting null observations of the proposal before delivery realizes every exact larger depth for the same protocol, including three. With total constant correlation all rows have depth zero. Swapping the two application values preserves executions, environments, and the entire fairness predicate, keeping learner names fixed. The HBB4 fast prerequisite fails at every possible view in these witnesses, since every possible view has a sequential 0 and the protocol never emits an echo. [Star.exact, Star.at_depth and Star.zero](../ModalDistribution/LowerBound/ZeroBudgetStar.lean) · [Permutation.star](../ModalDistribution/LowerBound/TopologyDepthSymmetry.lean)
This symmetry result concerns the stated star protocol and environment; it is
not a reduction from arbitrary payload domains to two values.

For a genuinely positive exposure-based instance, retain these quorums and put a ⋈ₕ b exactly when a = b or participant 1 is sequential in h. This correlation is coherent and has at most one row change. The exact environment at budget one still requires precisely that 0 be sequential on the fixed topology and correlation. Use the good quorum {0,2}. Add two null worlds by silent participant 1, one with empty past and one observing only 0's proposal. They are distinct, incomparable, and outside the measured delivery cone. Their coexistence removes the off-diagonal correlation at the final world. The fair run therefore has row depth exactly one and a slow delivery at depth two. The instance optimum over **all** eligible targets is also two, proved as the literal equality `Synthesis.first (Environment T κ 0) T 4 = some 2`, where the Lean parameter zero represents budget 0 + 1. [Exposure.environment_eq, stable, exact_change and optimum_two](../ModalDistribution/LowerBound/TopologyDepthExposure.lean)

Run the kernel checks from the repository root.

```sh
lake build ModalDistribution.LowerBound.TopologyDepthZero
```
