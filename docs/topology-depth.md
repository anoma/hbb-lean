# Optimal depth on a fixed topology

The optimum good-case delivery depth of one fixed topology can be much
smaller than the worst-topology bound: it is 2 on a star, 3 on a principal
three-participant topology and 4 on two-out-of-three. It is computable for
finite exposure tables, has a closed quorum formula under constant total
correlation, and is not computable once correlation may inspect the event
history.

| Class of instances | What is proved | Note |
|---|---|---|
| Any instance | The optimum equals the least depth at which a finite-history reply table passes (`Synthesis.iff_protocol`, `Synthesis.optimum_of_exposure`) | This note |
| Zero budget | The optimum is 2, 3 or 4 for a nonempty target family (`Synthesis.Zero.optimum`) | This note |
| Finite exposure tables | A terminating search computes the optimum and returns optimal runnable rules with a depth-three fast run (`ChangingExposureStartupOptimum.synthesize_optimal_protocol`); a computable number of payloads suffices at each depth (`SelectedPayloadCutoff.iff_full`) | [changing-exposure-depth.md](changing-exposure-depth.md), [optimal-fast-witness.md](optimal-fast-witness.md), [payload-target-cutoff.md](payload-target-cutoff.md) |
| Constant total correlation, one quorum system for every learner | 2 at the hub/pair boundary, 3 when every three quorums share two participants, 4 otherwise; `O(b³ n)` test; same answer for `Nat` payloads (`DepthThreeClassification.depthCheck_optimum`, `InfinitePayloadDepthClassification.nat_optimum`) | [constant-total-classification.md](constant-total-classification.md), [infinite-payload-results.md](infinite-payload-results.md) |
| Correlation computed from the event history | No computable optimum: a fixed family has optimum 3 or 5 as a machine does not halt or halts; inside the delivery-invariant class, 3 or 4 | [effective-topology-depth.md](effective-topology-depth.md), [delivery-invariant-depth.md](delivery-invariant-depth.md) |

## The objective

Fix a topology T, its correlation rule κ, and the advertised budget B. Compare protocols with the same standard environment, the original restricted `ThyLive` communication rules, agreement, both termination properties, and hiding completion. A target (a, v, Q, q) fixes the learner, application value, quorum and delivery author. The quorum must have a member distinct from q. Its honest good execution has exactly Q live, exactly one proposal world, the Happy Termination antecedent, and an explicit delivery whose cone is honest, uses only Q, and satisfies `AfterProposal`. The schedule may choose the proposal author. [Target and Within](../ModalDistribution/LowerBound/TopologyOptimum/TopologyDepthSynthesis.lean)

For each target take the **minimum** delivery depth over its good executions. For one protocol take the **maximum** of these minima over all targets. Finally take the **minimum** over protocols. The protocol must serve all targets at once. This minimum does not impose
`FastGuarantees`; attaining it while preserving those additional contracts
requires a separate construction. Choosing a different protocol for each value exchanges two quantifiers. On the two-out-of-three topology a protocol can privilege one value at depth three, while the same swing acceptor cannot receive two different values on the two side quorums both within depth three. Maximizing the fixed-instance optimum over a class of topologies is another operation. The positive-budget B + 3 bound is sharp for that class and can overestimate a particular instance. [Asymmetric witness](../ModalDistribution/LowerBound/HBB4Analysis/AsymmetricProtocol.lean) · [Three-acceptor lower and matching upper bounds](../ModalDistribution/LowerBound/HBB4Analysis/LocalThreeAcceptors.lean) · [Positive-budget upper bound](../ModalDistribution/LowerBound/Recovery/FrozenRecoveryOptimality.lean) · [Fuse lower bound](../ModalDistribution/LowerBound/FuseLowerBound/Theorem.lean)

## No computable optimum for history-reading correlation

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
For a finite exposure truth table the optimum is computable; see
[changing-exposure-depth.md](changing-exposure-depth.md).

## Exact values on particular topologies

These instances have constructive upper bounds and matching lower bounds:

| Instance | Exact minimax | Checked result |
|---|---:|---|
| Principal quorum `{0,1}` on three participants; total correlation; zero budget | 3 | [Principal.optimum_three](../ModalDistribution/LowerBound/TopologyOptimum/PrincipalTopologyOptimum.lean) |
| Repaired crossed-fuse topology; budget one | 4 | [Crossed.optimum_four](../ModalDistribution/LowerBound/TopologyOptimum/CrossedTopologyOptimum.lean) |
| Compulsory-hub star, with the fast contracts, arbitrary values and individual budgets | 2 | [HubFast.Star.combined_budget](../ModalDistribution/LowerBound/TopologyOptimum/HubFastStar.lean) |
| Exposure star with one actual row change, with the fast contracts | 2 | [HubFast.Exposure.combined and exact_change](../ModalDistribution/LowerBound/TopologyOptimum/HubFastExposure.lean) |

The principal example's worst target uses a deliverer outside the minimal
quorum, in an eligible superset quorum. The hub construction preserves the
original fast-delivery guard while restricting hub echoes to agree with earlier
hub endorsements. Its [local interpreter and replay](../ModalDistribution/LowerBound/TopologyOptimum/HubFastExecutable.lean)
are executable, with proved correspondence to the rules. The slow-only star
protocol described below is a separate, simpler construction.

## An exact synthesis criterion

For the finite, exposure-based class, `Synthesis.optimum_of_exposure` characterizes the instance optimum as the first feasible integer from 0 through B + 3. A nonempty target family raises the lower endpoint to two because `AfterProposal` gives the delivery a strict predecessor, and every world has depth at least one. With no eligible targets, the worst-target requirement is vacuous and its least bound is zero. The positive-budget theorem assumes a standard-environment seed and the original last-tuple environment stability. `Synthesis.optimum` also applies to the action-independent stable, null-invariant class. Both theorems quantify over every learner and value of the finite joint Lean sort. [Criterion and bounds](../ModalDistribution/LowerBound/TopologyOptimum/TopologyDepthSynthesis.lean) · [Universal lower endpoint](../ModalDistribution/LowerBound/TopologyOptimum/ZeroBudgetStar.lean)

The test for a candidate n uses a table whose entries are **finite hereditary histories**. There is one entry for each good target and one for each completion request. A completion request specifies an old history, a prospective live set, a list of visible old worlds, and a mode. In ordinary mode, a reply retains the old history, marks exactly the specified participants live, allows only their new actions, and adds no proposal. In hiding mode, new live-authored worlds may observe only the specified visible old worlds from the original prefix. These are precisely the two separate closure requirements in the abstract interface. [Request, Legal and Extends](../ModalDistribution/LowerBound/TopologyOptimum/TopologyDepthSynthesis.lean) · [Ordinary completion](../ModalDistribution/LowerBound/FuseLowerBound/Statement.lean) · [Hiding completion](../ModalDistribution/LowerBound/FuseLowerBound/OneRound.lean)

Given the table, derive which event worlds are available by the following three rules. A world has a fixed author, label, and literal strict causal prehistory. A finite history is supported when each of its non-null worlds has a derivation.

1. Every actual world of a target reply is available.
2. A freely added proposal is available when every non-null world of the old history is already available. Its parameters are the old and new histories, the proposal world, and the exact one-world-extension relation from the protocol definition.
3. Every actual world of a completion reply is available once its old history is supported and admissible and its live/visibility request is legal.

Use the **least** relation generated by these rules. Thus two replies cannot justify one another solely by a cycle. An eligible good reply must admit a model in the specified environment satisfying full `ThyLive`, the semantic Happy and Cascade implications, and the target at depth at most n. Every due completion reply must admit the same terminal semantics and meet its extension conditions. Finally, reject a table if any admissible finite history assembled from available worlds violates Agreement. This last test includes grafts drawing their worlds from different replies. [Built, Supported, Due and Passes](../ModalDistribution/LowerBound/TopologyOptimum/TopologyDepthSynthesis.lean)

The equivalence has two directions. Given a protocol, choose a concrete fair reply to every request for which it has one. Induction on a world's derivation proves that some execution on the specified (T, κ) admits that tuple. Local closure then admits every supported graft on this instance. Proposal freedom handles the second derivation rule, and the two completion fields handle the third. Correctness supplies the safety and terminal checks. Conversely, given a passing table, admit every history whose non-null worlds have derivations. These permissions are local, because they depend on the same world tuple in every execution. The free-proposal derivation provides proposal freedom. Each legal completion reply is itself supported by the third derivation rule, and the visible-list test suffices for an arbitrary visible set after restriction to the finite old history. Declare a model fair when it satisfies full `ThyLive` and the two semantic termination implications. The table proves fair extensions actually exist, and the graft test proves Agreement. This extraction applies to the repository's abstract protocol class, which permits semantic fairness predicates. [table_of_protocol, protocol_of_table and iff_protocol](../ModalDistribution/LowerBound/TopologyOptimum/TopologyDepthSynthesis.lean)

Only the range of candidate **depths** is finite. Requests include arbitrarily long finite histories and their reply histories have unbounded size. The criterion is an exact mathematical function of the instance. This criterion by itself is not a decision procedure; for finite exposure tables a finite syntax cutoff turns it into a terminating search ([changing-exposure-depth.md](changing-exposure-depth.md)), and for constant total correlation with one quorum system it reduces to a quorum formula ([constant-total-classification.md](constant-total-classification.md)). The next example evaluates the criterion using an explicit construction and matching lower bound. [first and first_spec](../ModalDistribution/LowerBound/TopologyOptimum/TopologyDepthSynthesis.lean)

The fuse value is stated directly for the same all-target objective:
`TopologyDepth.Fuse.finite_optimum` proves `D* = B+3` on the canonical finite
instance for every `B ≥ 1`. Its upper bound serves all targets with one
protocol; its lower bound uses the distinguished main-quorum target.
[Exact all-target fuse theorem](../ModalDistribution/LowerBound/TopologyOptimum/FuseTopologyOptimum.lean)

## Finite exposure environments and payload scope

Under the original stability premise, exposure-based environment validity
depends only on the final set of sequential participants. A finite quorum
basis, finite covers of all participants and values, the exposure truth table
and individual budgets suffice for the executable `validProfiles` and
`environmentCheck`. The proofs retain the entire original budget function.
The environment test alone does not decide feasibility; the finite search in
[changing-exposure-depth.md](changing-exposure-depth.md) does. [Exact evaluator](delivery-invariant-depth.md)
· [finite_environment_spec](../ModalDistribution/LowerBound/ExposureCorrelation/ExposureProfileEnvironment.lean)

For finite exposure tables a computable number of payloads suffices at each
candidate depth ([payload-target-cutoff.md](payload-target-cutoff.md)); whether
two payloads suffice is open. For delivery-invariant programs two payloads do
not suffice, even when every pair is considered and all learner names and
quorums remain fixed.
[Precise input restriction and counterexample](delivery-invariant-depth.md)

## The zero-budget classification

For any finite nonempty standard environment at budget zero satisfying the original last-tuple environment stability and null-layer invariance, the same synthesis test has an upper endpoint of four. Use the existing last-tuple protocol at budget zero. On each eligible quorum a proposer acts at depth one, the quorum echoes at depth two and votes at depth three, and the designated participant delivers at depth four. The generic backward-rule proof admits this prefix, stability admits its fully sequential history in the standard environment, and ordinary fair completion preserves its unique proposal and the chosen delivery. Thus for a nonempty target family the exact instance optimum is the first passing test among **2, 3, and 4**. The criterion leaves feasibility of a particular reply table as the unbounded problem described above. [Zero.prefix_backward, upper and optimum](../ModalDistribution/LowerBound/TopologyOptimum/TopologyDepthZero.lean)

For a nondegenerate two-out-of-three topology with constant total correlation and at least two distinct values, the test returns **4**. Any protocol serving all targets within a common bound must handle two targets for the same learner and swing deliverer z. It must serve one value using {x,z}, and the other using {y,z}. The honest quorum restriction excludes the other side participant, and `AfterProposal` forces each world authored by z in either delivery cone to have depth at least two. The crossing-quorum lower bound therefore puts at least one of the two deliveries at depth four or later. The upper construction gives four to both targets and to every other target. [Zero.tri_lower and tri_optimum_four](../ModalDistribution/LowerBound/TopologyOptimum/TopologyDepthZero.lean) · [one_round_depth](../ModalDistribution/LowerBound/FuseLowerBound/OneRound.lean)

## A topology with optimum two

Take three participants 0, 1, and 2, two application values, and the minimal quorums {0,1} and {0,2} for both learners. Every quorum contains 0. Those two quorums intersect only at 0, so self-correlation forces 0 to be sequential through the standard environment condition. Conversely, a sequential 0 witnesses every required intersection, including at every possible strict past. The same argument works on any topology with a participant in every quorum and a permanently correlated pair of quorums whose intersection consists of that participant alone. [env_equiv and Star.environment](../ModalDistribution/LowerBound/TopologyOptimum/ZeroBudgetStar.lean)

One protocol serves all application values. A proposal by 0 with no earlier world of 0 endorses its value. A delivery by 0 also endorses its value and requires an observed proposal with that value and agreement with every endorsement in 0's past. All proposals remain free, including later proposals by 0. A different participant delivers only after observing an endorsement. Sequentiality of 0 gives agreement of all endorsements. If a quorum is live, 0 is live. Under the two local forward obligations, an observed proposal prompts a live 0 to deliver some value, and an observed endorsement prompts a live participant to deliver its value for each learner. The original `ThyLive` event and knowledge schemes suffice for dissemination and hidden-delivery recovery. Finite saturation on the permitted visible prefix supplies ordinary and hiding completion. [Permissions, agreement, liveness and completion](../ModalDistribution/LowerBound/TopologyOptimum/TopologyDepth.lean)

| Specified deliverer | First actual world, depth 1 | Second actual world, depth 2 |
|---|---|---|
| q ≠ 0 | 0 proposes v, with empty past. | q observes that initial proposal and delivers v. |
| q = 0 | A distinct p ∈ Q proposes v, with empty past. | 0 observes the proposal and delivers v, with no earlier endorsement. |

Fair completion retains the two worlds and adds no proposal. Every learner, value, quorum and designated deliverer attains the lower bound two. Inserting null observations of the proposal before delivery realizes every exact larger depth for the same protocol, including three. With total constant correlation all rows have depth zero. Swapping the two application values preserves executions, environments, and the entire fairness predicate, keeping learner names fixed. The HBB4 fast prerequisite fails at every possible view in these witnesses, since every possible view has a sequential 0 and the protocol never emits an echo. [Star.exact, Star.at_depth and Star.zero](../ModalDistribution/LowerBound/TopologyOptimum/ZeroBudgetStar.lean) · [Permutation.star](../ModalDistribution/LowerBound/TopologyOptimum/TopologyDepthSymmetry.lean)
This symmetry result concerns the stated star protocol and environment; it is
not a reduction from arbitrary payload domains to two values.

For a genuinely positive exposure-based instance, retain these quorums and put a ⋈ₕ b exactly when a = b or participant 1 is sequential in h. This correlation is coherent and has at most one row change. The exact environment at budget one still requires precisely that 0 be sequential on the fixed topology and correlation. Use the good quorum {0,2}. Add two null worlds by silent participant 1, one with empty past and one observing only 0's proposal. They are distinct, incomparable, and outside the measured delivery cone. Their coexistence removes the off-diagonal correlation at the final world. The fair run therefore has row depth exactly one and a slow delivery at depth two. The instance optimum over **all** eligible targets is also two, proved as the literal equality `Synthesis.first (Environment T κ 0) T 4 = some 2`, where the Lean parameter zero represents budget 0 + 1. [Exposure.environment_eq, stable, exact_change and optimum_two](../ModalDistribution/LowerBound/TopologyOptimum/TopologyDepthExposure.lean)

## Verification

From the repository root, run `lake build`, then `lake exe axiom-audit`. The
audit checks that every declaration in the library depends only on `propext`,
`Classical.choice` and `Quot.sound`.
