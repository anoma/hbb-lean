# Computing depth when correlation ignores delivery labels

For correlation programs that ignore delivery labels, the optimal depth is not
computable: a halting reduction inside this class has optimum three when the
machine runs forever and four when it halts, and no effective compiler can
always produce an optimal runnable protocol. Two payload values also do not
determine the optimum in this class. For finite exposure tables, by contrast,
the optimum is computable; see [changing-exposure-depth.md](changing-exposure-depth.md).

The questions are stated in
[`exposure-depth-questions.md`](exposure-depth-questions.md).

## Status of the four questions

| Question | Result |
|---|---|
| 1. Exact optimum from a finite exposure table | Computable for finite participants and values, with changing rows and individual budgets. See [changing-exposure-depth.md](changing-exposure-depth.md). |
| 2. Mechanically constructed optimum protocol for finite exposure tables | Constructed, with runnable rules, all fast guarantees and a depth-three fast witness. See [changing-exposure-depth.md](changing-exposure-depth.md) and [optimal-fast-witness.md](optimal-fast-witness.md). |
| 3. Exact optimum and optimum compiler for delivery-invariant programs | Impossible in general: every input in the halting reduction below satisfies delivery invariance, stability and null-observation invariance. |
| 4. Reduction to two payload values | False for delivery-invariant programs, even when every pair is considered. Open for exposure tables; a larger computable payload cutoff is proved in [payload-target-cutoff.md](payload-target-cutoff.md). |

The optimum throughout is the original slow-delivery minimax in
[topology-depth.md](topology-depth.md). A target fixes a learner, payload,
quorum and designated delivery author. A single protocol serves every target.
Its good run has exactly that quorum live and one proposal; its measured
causal cone is honest, uses only the quorum, and satisfies `AfterProposal`.
The constructions preserve the original `ThyLive`. The negative examples
protect every learner of their finite type, so they also lie within the
finite-protected-list scope. The only additional input restriction is the
explicit binary-payload comparison in the final section.

## 1. Environment evaluation and exact examples for finite exposure tables

There is an executable characterization of the **standard environment**.
Under the original `LocalEnvStable` premise, two well-formed finite histories
with the same set of sequential participants have identical environment
validity, at the fixed topology, exposure correlation and entire budget function
`B : V → Nat`. Moreover, environment validity is preserved when that set grows.
These are `environment_iff_same_sequential` and
`environment_of_sequential_mono` in
[ExposureProfileEnvironment.lean](../ModalDistribution/LowerBound/ExposureCorrelation/ExposureProfileEnvironment.lean).

The proof uses the original stability hypothesis. Injectively recode events
into inert labels, apply stability to the resulting rule-respecting history,
and transfer back using exposure invariance. Thus this result does not assume
the stronger action-independent stability as an extra input.

For a candidate sequentiality profile `S`, construct a canonical initial
history: each participant outside `S` authors two distinct initial tuples,
with malformed labels `propose []` and `echo []`; participants in `S` author
none. It has exactly the profile `S` and at most twice as many tuples as
participants. These tuples are used to evaluate the environment, not asserted
to be permitted protocol actions. All strict pasts are empty, so environment
membership reduces to finite checks of symmetry, transitivity, quorum
intersection, causal monotonicity and the original individual budgets.
`InitialHistoryDepth.budget_iff` supplies the exact budget test.
[Initial-history depth lemmas](../ModalDistribution/LowerBound/ExposureCorrelation/InitialHistoryDepth.lean)

The executable interface accepts finite participant and value lists, a finite
quorum basis, a list of true exposure-table entries, and the budget function.
`fromRows` interprets every unlisted entry as false. `validProfiles` enumerates
and checks all Boolean profiles. Its output has length at most `2^n`, where
`n` is the participant-list length. `environmentCheck` computes the
sequentiality profile of a well-formed history and checks its canonical
history. The correspondence theorems are `canonicalCheck_spec`,
`environmentCheck_spec` and `finite_environment_spec`.
[Executable table, checks and guarded examples](../ModalDistribution/LowerBound/ExposureCorrelation/ExposureProfileEnvironment.lean)

The theorem assumes that the participant and value lists cover their entire
finite types, that the quorum basis is sound and covering, and that the
original environment stability holds. The executable functions do not inspect
those proofs. This is not a procedure for validating the stability promise,
and the present evaluator does not replace a finite value type by an infinite
one with merely a finite protected subset. The `2^n` bound counts candidate
profiles, not the running time of protocol synthesis.

A second checked finiteness result is that an honest causal cone at depth at
most `d` has at most `n*d` distinct literal world tuples. On a sequential
participant's chain, author and depth uniquely identify a tuple, giving an
injection into the finite list of participant/depth pairs.
[HonestConeFinite.distinct_worlds_bound_of_cap](../ModalDistribution/LowerBound/SyntaxTransport/HonestConeFinite.lean)

### From environment evaluation to the optimum

The environment evaluator alone does not decide whether a protocol attains a
given depth: that also requires completion replies for unboundedly many
finite histories that stay safe when grafted onto each other's prefixes, as
the three-acceptor hiding lower bound shows.
[Exact synthesis test](../ModalDistribution/LowerBound/TopologyOptimum/TopologyDepthSynthesis.lean)
· [Three-acceptor obstruction](../ModalDistribution/LowerBound/HBB4Analysis/LocalThreeAcceptors.lean)
That step is solved by a terminating finite search, which computes the exact
optimum and an optimal runnable protocol for every finite exposure table; see
[changing-exposure-depth.md](changing-exposure-depth.md).

The following exposure instances have exact optima. For the fuse row,
`Fuse.upper` constructs one protocol for all targets, and `Fuse.lower` uses
the main-quorum lower bound, giving a direct all-target minimax theorem
rather than only the pointwise `Local.fuse_gap` witness. [All-target fuse theorem](../ModalDistribution/LowerBound/TopologyOptimum/FuseTopologyOptimum.lean)

| Instance | Exact optimum | Checked result |
|---|---:|---|
| Compulsory-hub star, budget zero or one | 2 | [Star.exact](../ModalDistribution/LowerBound/TopologyOptimum/ZeroBudgetStar.lean), [Exposure.optimum_two](../ModalDistribution/LowerBound/TopologyOptimum/TopologyDepthExposure.lean) |
| Three participants, principal quorum `{0,1}`, total correlation, budget zero | 3 | [Principal.optimum_three](../ModalDistribution/LowerBound/TopologyOptimum/PrincipalTopologyOptimum.lean) |
| Two-out-of-three acceptors, total correlation, budget zero, two values | 4 | [Synthesis.Zero.tri_optimum_four](../ModalDistribution/LowerBound/TopologyOptimum/TopologyDepthZero.lean) |
| Repaired crossed fuses, budget one | 4 | [Crossed.optimum_four](../ModalDistribution/LowerBound/TopologyOptimum/CrossedTopologyOptimum.lean) |
| Fuse instance with `B+1` fuses, `B ≥ 1` | `B+3` | [Fuse.finite_optimum](../ModalDistribution/LowerBound/TopologyOptimum/FuseTopologyOptimum.lean) |

For nonempty target families, the general class intervals are
`2 ≤ D* ≤ B+3` at a positive common budget, and `2 ≤ D* ≤ 4` at zero budget.
[Positive budgets](../ModalDistribution/LowerBound/TopologyOptimum/TopologyDepthSynthesis.lean)
· [Zero budget](../ModalDistribution/LowerBound/TopologyOptimum/TopologyDepthZero.lean)

## 2. Exact optimum within the delivery-invariant class

The reduction satisfies `FrozenRecovery.Concrete.DeliveryInvariant.Invariant` on **every machine input**, in both the halting and nonhalting branches. For the original slow-delivery minimax,

\[
D^*(T,\kappa_{M,w},1)=
\begin{cases}
3,&M(w)\text{ does not halt},\\
4,&M(w)\text{ halts}.
\end{cases}
\]

The checked machine endpoints are `InvariantHistoryOptimality.Computable.Machines.optimum_three_iff_not_halts` and `optimum_four_iff_halts` in [InvariantHistoryMachines.lean](../ModalDistribution/LowerBound/Uncomputability/InvariantHistoryMachines.lean). The generic cap classification is

\[
\operatorname{Realizable}(n)
\iff 3\le n\;\land\;((\exists k\,R(k))\Rightarrow4\le n),
\]

proved by `InvariantHistoryOptimality.realizable_iff` in [InvariantHistoryReduction.lean](../ModalDistribution/LowerBound/Uncomputability/InvariantHistoryReduction.lean).

### Fixed instance and total correlation program

The participants are `Fin 4`; the common learner/application-value type is `Fin 6`. All six learners receive the correctness guarantees. Every budget is one. Quorums are all supersets of the following principal quorums:

| Learner | Principal quorum |
|---|---|
| 0 | `{0,2}` |
| 1 | `{1,2}` |
| 2 | `{0,1}` |
| 3 | `{0}` |
| 4 | `{1}` |
| 5 | `{2}` |

For a finite prehistory \(h\), define

\[
\begin{aligned}
\operatorname{Trigger}(h)&\iff
\exists z\in h,\ z.\mathrm{event}\ne\dagger\ \land
\exists u\in z.\mathrm{time},\ u.\mathrm{place}=2\ \land\ u.\mathrm{event}\ne\dagger,\\
\operatorname{Evidence}_R(h)&\iff
\exists z\in h\;\exists n\le\operatorname{depth}(z),\ R(n),\\
K_R(h)&\iff
(\neg\operatorname{Trigger}(h)\lor\operatorname{Evidence}_R(h))
\land\forall z\in h,\ K_R(z.\mathrm{time}),\\
\kappa_R(p,h,a,b)&\iff
a=b\ \lor\ (a<3\land b<3\land K_R(h)).
\end{aligned}
\]

The recursion uses strictly smaller stored predecessor histories. For a machine input, \(R(n)\) is the Boolean assertion that the machine halts within \(n\) interpreter steps. The implementation reads a finite binary transition program and finite input word; each correlation query performs only bounded simulation and finite-history recursion. `Computable.correlationb_eq_true` and `Computable.Machines.rule_correct` establish equality of the executable Boolean evaluator with the mathematical correlation on **every raw finite prehistory**, including nonhereditary prehistories. See [InvariantHistoryComputable.lean](../ModalDistribution/LowerBound/Uncomputability/InvariantHistoryComputable.lean) and the reused interpreter in [HistoryOptimalityMachines.lean](../ModalDistribution/LowerBound/Uncomputability/HistoryOptimalityMachines.lean).

### Every input satisfies the original hypotheses

The singleton learners force participants `0`, `1`, and `2` to be sequential. Conversely, their sequentiality supplies every required quorum intersection. Together with the globally proved coherence and depth-one bound, this characterizes the exact original standard environment. Participant `3` remains unrestricted. The declarations are `env_iff_sequential`, `environment_of_allowed`, `coherent`, and `depth_one` in [InvariantHistoryOptimality.lean](../ModalDistribution/LowerBound/Uncomputability/InvariantHistoryOptimality.lean).

That file proves `stable`, `tickInvariant`, `invariant`, and `seed` for every predicate \(R\), without a halting or nonhalting assumption. The invariance is stronger than required: `relabel` allows any change of non-null label contents that preserves which labels are null. Therefore slow-delivery padding from `[a,v]` to `[a,v,v]` preserves the correlation. `factorsThroughMask` also establishes the advertised masking property. The trigger depends on authors and causal membership, not delivery arguments or event symbols.

Null layers add no non-null action, so they add no trigger. Existing evidence persists. Conversely, a new null observation has the old history as its stored strict past, so the recursive clause prevents a null layer from restoring a clock that was false. These are the original null-layer invariance and rule-dependent environment-stability premises, with the original environment and original `ThyLive` theory.

### Matching upper and lower bounds

Without successful computation evidence, a true final clock implies that no trigger exists. The depth-three protocol uses principal-quorum echo certificates and requires a live participant `2` that has echoed to emit a later echo of the same value. This is a finite existential receipt requirement. For a cross-correlated pair, at least one principal quorum uses participant `2`. A delivery from that source observes a non-null echo by `2` and creates a trigger. If instead the live target quorum uses `2`, the source certificate supplies a live proposal observation; fairness forces an echo by `2`, and its receipt creates a trigger. Thus the problematic cross-cascade antecedents cannot all hold when the final clock is true. Principal quorums handle the remaining same-learner cascade obligations. `echo_correct`, `echo_hiding`, `echo_environment_eq`, and `upper_three` verify one protocol for all targets; `upper_four` applies the delivery-invariant recovery theorem to every input. See [InvariantHistoryUpper.lean](../ModalDistribution/LowerBound/Uncomputability/InvariantHistoryUpper.lean) and [EchoRepeatProtocol.lean](../ModalDistribution/LowerBound/Uncomputability/EchoRepeatProtocol.lean).

For the matching halting lower bound, consider learner `0`, value `0`, quorum `{0,2}` and learner `1`, value `1`, quorum `{1,2}`, both delivered by participant `2`. Suppose both honest, quorum-only cones have depth at most three and satisfy the original `AfterProposal` convention.

1. Every world authored by `2` in either cone has depth at least two. Consequently each actual world's strict past is trigger-free. The downward closures of participant `0`'s actions in the first cone and participant `1`'s actions in the second have no world authored by `2`.
2. Add a sufficiently deep null-only history at participant `3`, outside both measured cones, to witness the halting computation. Combine the first cone, the second cone's participant-`1` downward closure, and this evidence history. Participants `0`, `1`, and `2` remain sequential, establishing the exact standard environment.
3. Apply hiding completion with `{0,1}` live and only their downward closures and the evidence history visible. Every new world's strict past excludes participant `2`, so its clock remains true regardless of which new labels or proposals the completion chooses. The retained evidence makes the completed final clock true.
4. Correlation and cascade force a learner-`2` delivery of value `0` at participant `0`. Remove each old tuple outside the visible set, retain every new tuple, and combine the resulting hereditary history with the second original cone. Sequentiality of `0`, `1`, and `2` is preserved; the evidence is retained; the final clock is true. Agreement now compares learner `2`'s value `0` with learner `1`'s value `1`, a contradiction.

`Lower.crossing`, `Lower.shallow_pair`, and `Lower.lower_four` formalize this argument. If both original cones have depth at most two, their entire histories are trigger-free, so the same argument requires no computation evidence and proves the uniform lower bound three. See `Lower.lower_three` in [InvariantHistoryLower.lean](../ModalDistribution/LowerBound/Uncomputability/InvariantHistoryLower.lean).

### Effective formula and compiler consequences

An exact computable optimum would decide halting by testing whether its answer is four. A decidable test for feasibility at three would decide nonhalting. These computability consequences use the classical undecidability of halting for the finite binary machine language as an **external premise**; the repository checks the finite interpreter, total reduction, and exact protocol-side equivalences, not the external undecidability theorem. The external step is the classical halting theorem for finite binary Turing programs; see [Turing, *On Computable Numbers*, §§8–9](https://www.cs.virginia.edu/~robins/Turing_Paper_1936.pdf) and the explicit language explanation in [effective-topology-depth.md](effective-topology-depth.md).

The compiler obstruction requires a separate argument. Assume a total compiler returns executable local rules whose finite permitted executions are uniformly computably enumerable, together with correctness, hiding completion, the exact standard environment, and attainment of the original optimum. Enumerate pairs of finite executions and search for the two target deliveries above at depth at most three. The search tests finite tuple membership, labels, authors, honesty, quorum use, `AfterProposal`, and depth. It tests neither fairness nor environment validity.

For a nonhalting input, optimality supplies the two depth-three witnesses, and local closure transfers them to the canonical models with the fixed topology/correlation and an empty live set. For a halting input, the universal shallow-pair exclusion rules out every such pair, including pairs whose source execution histories fail the environment. This would enumerate nonhalting inputs; dovetailing that search with machine execution would decide halting. `EarlyPair`, `not_earlyPair_of_hit`, and `earlyPair_iff_none` are in [InvariantHistoryReduction.lean](../ModalDistribution/LowerBound/Uncomputability/InvariantHistoryReduction.lean). The machine-level `earlyPair_iff_not_halts` in [InvariantHistoryMachines.lean](../ModalDistribution/LowerBound/Uncomputability/InvariantHistoryMachines.lean) assumes only attainment of the selected optimum.

The result is about the **original slow optimum**. A compiler required to attain that optimum and additionally preserve the fast contracts is also excluded, because it would satisfy the preceding premises. No separate undecidability claim is made for a minimax whose competitors are restricted in advance to fast-preserving protocols, and no depth-three fast-preserving optimizer is asserted here. The three-versus-four threshold also concerns improvement over the invariant class's four-step bound; it is not an obstruction to the available four-step improvement over the original five-step budget-one upper bound.


### Certified bounds and finite queries

For this family, simulate the input machine for the supplied finite fuel.
`Computable.Machines.bounds` returns `(4,4)` when halting has been detected and
`(3,4)` otherwise. `bounds_correct` proves that the exact optimum lies in the
returned interval. Guarded evaluations check both outputs.
[Executable bounds](../ModalDistribution/LowerBound/Uncomputability/InvariantHistoryMachines.lean)

No fixed finite history-height cutoff determines the optimum in this class.
For every `k`, the rules obtained from `R(n) := k ≤ n` and `R(n) := False` agree
on every raw prehistory of height at most `k`, while their exact optima are
four and three. This is `Computable.finite_cutoff_optimum_gap`. It supplements
the program-input undecidability result with an explicit bounded-query
obstruction. [Checked cutoff gap](../ModalDistribution/LowerBound/Uncomputability/InvariantHistoryMachines.lean)

## 3. Two payload values do not suffice for delivery-invariant programs

A second fixed computable instance uses the same four participants, all six
learner names, the same principal quorums and budget one. Replace machine
evidence with the predicate

\[
\operatorname{Three}(h)\iff
\exists a,b,c\text{ pairwise distinct},\quad
\operatorname{Proposed}(h,a)\land\operatorname{Proposed}(h,b)
\land\operatorname{Proposed}(h,c),
\]

where `Proposed(h,v)` means that an actual tuple of `h` has the well-formed
proposal label for `v`. Retain the same trigger and hereditary clock, with
`K(h) = (¬Trigger(h) ∨ Three(h)) ∧ ∀z∈h, K(z.time)`.
[Payload evidence and delivery invariance](../ModalDistribution/LowerBound/Uncomputability/PayloadValueEvidence.lean)

This is a total delivery-invariant program. Its evaluator scans actual proposal
labels and finitely many triples of values, and recursively checks strict
pasts. `Values.Computable.correlationb_eq_true` proves the evaluator equal to
the specified relation on every raw finite prehistory.
[Executable payload clock](../ModalDistribution/LowerBound/Uncomputability/PayloadValueComputable.lean)

For every fixed pair `{a,b}`, a protocol serves every eligible target whose
payload belongs to that pair within depth three. Nevertheless, the full
unrestricted instance has optimum four:

\[
\forall a,b,\quad D^*_{\{a,b\}}\le3,
\qquad D^*_{\mathrm{full}}=4.
\]

The formal endpoint is
`PayloadHistoryClock.Values.binary_restrictions_do_not_determine_optimum`.
It proves an upper bound of three for each restricted problem, not equality
with three. The displayed strict separation follows from that upper
bound. [Binary separation theorem](../ModalDistribution/LowerBound/Uncomputability/PayloadPairUpper.lean)

### What the binary restriction means

The Lean signature uses the same type for learner names and proposal payloads.
Replacing `Fin 6` by `Fin 2` would change the topology. Instead, keep every
learner and quorum fixed. Restrict admissible proposal payloads and target
payloads, using exactly

\[
E_{a,b}(M)\iff E(M)\land
\forall w\in M.\mathrm{history},\ \forall v,\quad
w.\mathrm{event}=\operatorname{propose}(v)\Rightarrow v\in\{a,b\}.
\]

This is the definition `pairEnvironment a b` in the implementation.

Here `Pair a b` is the set `{a,b}`. `Inputs` quantifies over actual proposal
tuples. The `Protocol` interface retains unrestricted `propose_free`:
proposals outside the pair remain permitted executions, but they fall outside
the compared binary environment. This is an explicit payload-domain restriction;
it is not a claim about all unrestricted histories. Ordinary and hiding
completion for the constructed binary protocol add no proposals, so they
preserve the restriction. The target subtype retains all original quorum,
deliverer and good-run requirements.
[Definitions, completions and pair upper bound](../ModalDistribution/LowerBound/Uncomputability/PayloadPairUpper.lean)

On binary histories, `Three` is false. The repeated-echo protocol from the
nonhalting case therefore gives the upper bound. In the unrestricted problem,
three free initial proposals by participant `3`, with distinct payloads, give
the crossing proof its evidence. These proposals lie outside the measured
cones. The adversarial completion histories in a lower-bound argument need
not be good-case one-proposal runs. The hiding/grafting contradiction then
forces depth at least four, and the uniform recovery construction attains it.
[Three-proposal extension](../ModalDistribution/LowerBound/Uncomputability/PayloadValueEvidence.lean)
· [Lower bound](../ModalDistribution/LowerBound/Uncomputability/PayloadHistoryLower.lean)
· [Full exact optimum](../ModalDistribution/LowerBound/Uncomputability/PayloadValueLower.lean)

### Two payloads for exposure tables: open

The payload counterexample is proved **not exposure-based**.
`Values.Scope.not_exposure` gives two admissible histories with exactly the
same sequential participants but different core correlations. Thus the
counterexample does not remove the finite-value hypothesis of
`optimum_of_exposure`, nor settle whether two payloads determine the optimum
for every exposure table.
[Checked scope separation](../ModalDistribution/LowerBound/Uncomputability/PayloadValueScope.lean)

Naively merging three values into two is not a sound transfer by itself:
distinct incomparable proposal tuples may become the same tuple after
noninjective relabeling, changing participant sequentiality and hence an
exposure correlation. `ValueRelabelObstruction.Compression.correlation_changes`
checks such an example. Injective relabeling does preserve exposure. Neither
fact proves that exposure optima differ between two and more payload values;
whether two payloads suffice for exposure tables needs a complete
value-transfer theorem or an exposure-only counterexample, and is open. [Relabeling scope](../ModalDistribution/LowerBound/ExposureCorrelation/ValueRelabelObstruction.lean)

## 4. Reproduction and proof boundary

From the project root:

```sh
lake build
lake exe axiom-audit
```

`lake exe axiom-audit` checks that every declaration in the library depends
only on `propext`, `Classical.choice` and `Quot.sound`, which catches `sorry`
and custom axioms. Guarded evaluations in the build check the finite machine
bounds, the payload-clock separation, and literal exposure-table inputs.

The kernel-checked statements establish the reductions, exact protocol minima,
finite evaluator equivalences and compiler-search equivalence. The final
undecidability conclusion invokes the explicitly identified external halting
theorem. Whether two payloads determine the optimum for exposure tables is
open.
