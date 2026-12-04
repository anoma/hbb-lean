# Effective instance-optimal delivery depth

**Current result: update 07.** The exact optimizer now covers every finite
exposure table and finite value type, with changing rows, individual budgets,
original correctness/hiding/network guarantees and all fast contracts.
Exposure-only binary/infinite-value sufficiency remains open. The earlier
status statements below are historical.
[Current formula, compiler and scope](changing-exposure-depth.md)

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

## Answer and computational scope

On the full class in the question, there is **no total computable formula for
the instance optimum, no effective compiler producing an optimal executable
protocol on every instance, and no decidable necessary-and-sufficient test for
strict improvement over HBB4CLocal**. The obstruction already has five
participants, two protected learners/values, fixed quorum systems, and the
constant budget one. Each correlation is given by a finite program that
terminates on every finite history. All instances satisfy the original generic
environment-stability and null-invariance hypotheses.

The checked reduction has the exact value

\[
D^*(T,\kappa_{M,w},1)=
\begin{cases}
3,&M\text{ does not halt on }w,\\
5,&M\text{ halts on }w.
\end{cases}
\]

Here the score is the original slow-delivery minimax score from
[topology-depth.md](topology-depth.md). The quorum, deliverer, single-proposal,
honesty, exact live-set and `AfterProposal` conventions are unchanged. One
protocol must serve all targets. [Exact three/five classification](../ModalDistribution/LowerBound/HistoryOptimalityThree.lean)
· [Explicit finite machine inputs and reduction](../ModalDistribution/LowerBound/HistoryOptimalityMachines.lean)

“Finite input” here means finite participants, finite values and a finite program
for the correlation rule. A finite truth table for an **exposure-only** rule is
a narrower input class. This reduction does not prove that the narrower class
is undecidable, nor does it supply its general computable optimum. The new
exact exposure examples below strengthen the known cases without asserting
that missing classification.

## 1. The fixed quorum system and the executable correlation

The participants are `Fin 5`; learners and application values are `Fin 2`.
Learner zero has the principal quorum `{0,1}`. Learner one has the principal
quorum `{2}`. Thus a learner-zero quorum is any superset of `{0,1}`, and a
learner-one quorum is any superset of `{2}`. Both learners are protected and
both budgets are one. In particular the target with learner zero, value zero,
quorum `{0,1}` and deliverer one is always eligible.

Given a machine and its input, let `test n` mean that the machine has halted
within `n` interpreter steps. For a finite prehistory `h`, define

\[
E(h)\iff\exists t\in h\;\exists n\le\operatorname{depth}(t),\ \operatorname{test}(n).
\]

Write `S(h)` for the existence of an actual tuple in `h` whose label is a
learner-zero slow delivery and whose depth is strictly below five. Write
`Z(h)` for the existence of an actual tuple in `h` authored by participant
three. Define `K` by well-founded recursion on the stored predecessor histories:

\[
K(h)\iff
\bigl(\operatorname{Sequential}(2,h)\lor(S(h)\land Z(h)\land E(h))\bigr)
\land\forall t\in h,\ K(t.\operatorname{time}).
\]

The correlation is independent of the observer and has only these pairs:

\[
\kappa(p,h,a,b)\iff
(a=b=0)\lor(a=b=1\land K(h)).
\]

Every query terminates. The evidence test enumerates the finitely many tuples
of `h` and the finite range up to each tuple's depth. Recursive calls use
strictly smaller history height. Sequentiality and literal equality of
predecessor lists are evaluated by finite recursive comparisons. No call asks
whether the machine eventually halts.

`Computable.correlationb_eq_true` proves equality of the executable Boolean
test and this mathematical correlation on every raw finite prehistory,
including nonhereditary ones. `Machines.rule` specializes it to an explicit
finite binary Turing program and finite input word. Missing transitions and
transitions with no next state halt; omitted tape cells read as zero.
[Evaluator and specification](../ModalDistribution/LowerBound/HistoryOptimalityComputable.lean)
· [Finite transition interpreter](../ModalDistribution/LowerBound/HistoryOptimalityMachines.lean)

## 2. Every input remains in HBB4CLocal's original domain

These facts hold for every bounded test, independently of eventual success:

| Required premise | Reason | Checked declaration |
|---|---|---|
| Coherence | A true `K` at a history implies `K` at every actual predecessor; the relation is diagonal. | `Finite.coherent` |
| Budget one | Each learner has at most two distinct correlation rows. | `Finite.depth_one` |
| Null-observation invariance | A new observation stores the old whole history as its strict past; existing evidence persists. The recursive clause gives the reverse implication. | `Finite.tickInvariant` |
| Original environment stability | Original budget-one backward rules exclude slow deliveries below five, so the added activation clause is false on every relevant rule-respecting history. | `Finite.stable` |
| Nonempty standard environment | The empty history is an explicit seed. | `Finite.seed` |

These are the original premises, not substitutes requiring a stronger
environment. [Clock construction and proofs](../ModalDistribution/LowerBound/HistoryOptimalityObstruction.lean)

The original local protocol supplies a depth-five witness for every target.
More generally, `TopologyDepth.Synthesis.HBB4CLocal.upper` proves an all-target
`B+4` bound at every constant budget under the original stability, null
invariance and nonemptiness premises. [Generic original-protocol upper bound](../ModalDistribution/LowerBound/TopologyDepthLocalUpper.lean)

## 3. Why a halting computation forces five

Suppose the machine halts within `n` interpreter steps, and suppose an arbitrary
protocol admits an honest learner-zero delivery below five using only `{0,1}`
and satisfying `AfterProposal`.

1. Retain the delivery's causal cone. Add a null-only history at participant
   four with sufficient depth to witness `E`. Local closure admits these null
   tuples. They remain outside the measured delivery cone.
2. Add two free, incomparable proposals at participant two. Participant three
   has not acted. Consequently `K` is false at the new final history, while
   every actual strict past still has participant two sequential. The history
   satisfies the exact standard environment: a member of `{0,1}` is sequential,
   the second learner is not self-correlated at the final history, and coherence
   and the budget bound hold.
3. Choose a proposal author observed by the delivery and distinct from its
   author, as supplied by `AfterProposal`. Invoke hiding completion with that
   proposal author and participant three live. Make only the strict past of the
   presumed delivery visible.
   The fork at participant two and the null padding remain hidden. This visible
   set includes every old tuple of each live participant.
4. The original fair-observation requirement forces participant three to act.
   The old shallow delivery and computation evidence remain in the completed
   history. Every actual strict past still has participant two sequential.
   Therefore `K` is now true at the final history.
5. Learner one's singleton quorum now requires participant two to be sequential,
   contradicting its two retained incomparable proposals.

Thus every such delivery has depth at least five. The proof assumes hiding
completion and exact standard-environment equality. It does not need a
particular voting rule, correctness of the candidate, fairness of the measured
execution, or even environment validity of the original measured execution.
`Finite.lower_bound` is therefore strong enough to exclude any early permitted
prefix later used in the compiler argument. [Universal exclusion](../ModalDistribution/LowerBound/HistoryOptimalityObstruction.lean)

Together with the original-protocol upper bound this proves exact optimum five
when the computation halts. [Minimax reduction](../ModalDistribution/LowerBound/HistoryOptimalityReduction.lean)

## 4. Why nonhalting gives exact optimum three

If the bounded test never succeeds, the activation clause disappears. On every
hereditary history, `K(h)` is equivalent to participant two being sequential.
The standard environment then imposes the remaining condition that some
participant in `{0,1}` is sequential. The existing explicit principal-quorum
echo protocol has correctness, hiding completion and depth-three witnesses for
every target in this environment.

The matching lower bound uses learner zero, quorum `{0,1,4}` and designated
deliverer four. A depth-two delivery sees only initial tuples. Replace its
unique proposal by one of the other value, retain arbitrary initial auxiliary
tuples, and complete with `{0,1}` live. Graft back the original delivery cone. A
member of `{0,1}` distinct from the original proposer remains sequential, and
participant two remains absent. The resulting history satisfies the original
environment and has conflicting deliveries. This excludes depth two for that
target. The argument works for every bounded test, so three is a uniform lower
bound on the reduction family.

`Finite.Three.realizable_iff` states the complete cap classification:

\[
\operatorname{Realizable}(n)
\iff 3\le n\ \land\bigl((\exists k\ R(k))\Rightarrow5\le n\bigr).
\]

[Explicit upper protocol and matching lower bound](../ModalDistribution/LowerBound/HistoryOptimalityThree.lean)

The three/five equality is for the original slow-correctness comparison class.
The stronger construction `Finite.fast_upper_of_none` also preserves the
original fast contracts and serves all targets within four in the nonhalting
case. The depth-five exclusion applies to fast-enabled competitors as well.
Thus adding the fast requirements does not remove the strict-speedup
undecidability obstruction. No claim is made here that the strengthened
fast-preserving minimax is exactly three in the nonhalting case.
[Fast-preserving nonhalting upper bound](../ModalDistribution/LowerBound/HistoryOptimalityFast.lean)

## 5. Consequences for the four requested goals

### A computable exact formula

Given a finite machine and input, compute its correlation program and apply the
purported depth formula. Answer “halts” exactly when the returned number is
five. The checked three/five equation makes this a halting decider, which is
impossible.

The external computability fact is the usual diagonal theorem: if a machine
decided halting, a machine that loops exactly when the decider predicts that it
halts on its own code would contradict that prediction. The finite binary
instruction language used here has the same scope: encode each symbol of any
finite tape alphabet by a fixed-length binary block, encode blank by the zero
block, and implement each read, write and cell move by finitely many binary
steps and control states. This preserves halting.
[Turing, *On Computable Numbers*, §§8–9](https://www.cs.virginia.edu/~robins/Turing_Paper_1936.pdf)

Lean checks the finite interpreter, its correlation evaluator and the exact
reduction. This repository does not formalize the classical undecidability
theorem itself. `optimum_five_iff_halts` and `optimum_three_iff_not_halts` are the
precise checked endpoints to which that theorem is applied.
[Machine reduction endpoints](../ModalDistribution/LowerBound/HistoryOptimalityMachines.lean)

### An effective compiler of optimal protocols

Noncomputability of the number alone would not suffice for this conclusion.
The additional argument uses the requested operational meaning of “read and
run”: finite histories admitted by the output's local rules are uniformly
computably enumerable. Decidable permission checks are a stronger sufficient
condition.

Assume such a compiler always produces a correct, hiding-completable protocol
with the exact standard environment and the optimum score. Enumerate its finite
executions and search for a learner-zero delivery of value zero using `{0,1}`,
with an honest cone, `AfterProposal`, and depth at most four.

In the nonhalting case, optimality gives a depth-three witness, so this search
succeeds. In the halting case, the universal depth-five exclusion makes success
impossible. This would enumerate the nonhalting machines. Halting machines are
already enumerable by running them; running both searches in parallel would
decide halting, again a contradiction.

`Finite.earlyPrefix_iff_none` verifies the protocol-side equivalence. The search
checks neither fairness nor environment validity, and does not require a
decision procedure for them. Local closure transfers a witness history to the
canonical model with the fixed topology/correlation and no live participants.
The exclusion theorem applies to that canonical finite execution.
[Early-prefix equivalence](../ModalDistribution/LowerBound/HistoryOptimalityReduction.lean)

The result excludes effective compilers of executable local rules. It does not
exclude a noneffective semantic choice of an abstract `Protocol`, which the
earlier existence theorem already supplies. Requiring arbitrary values,
individual budgets and fast guarantees cannot restore an effective universal
compiler: the obstruction already occurs in a finite subcase of its required
domain.

### A matching lower bound on every input

A uniformly computable formula with matching upper and lower bounds would
compute the optimum, so it is excluded. Matching bounds for particular
instances remain possible. The new three/five family and the exact three- and
four-depth topologies below are such results. This does not assert that every
particular true lower bound is unprovable.

### A necessary-and-sufficient strict-speedup test

HBB4CLocal's all-target bound in the reduction family is five. Thus

\[
D^*<5\iff M\text{ does not halt on }w.
\]

No total computable condition on arbitrary history-dependent correlation
programs can be necessary and sufficient for this strict improvement. Any
formula extending to these programs must therefore be noneffective. The
matching clock is not merely an exceptional hand-picked counterexample: the
bounded-computation family gives a uniform obstruction to recognizing exactly
when its extra step is avoidable. [Speedup equivalence](../ModalDistribution/LowerBound/HistoryOptimalityMachines.lean)

## 6. Computable bounds and their limits

For finite participant and value lists, nonvacuous positive-budget exposure
instances satisfying the original stability and nonempty-environment premises
have the sharp universal interval `2 ≤ D* ≤ B+3`. On nonvacuous finite
zero-budget instances with the original generic premises it is
`2 ≤ D* ≤ 4`. On the full constant-budget class the original protocol gives
`D* ≤ B+4`. These are class bounds; they need not be the optimum of the supplied
instance. [Exposure bounds](../ModalDistribution/LowerBound/TopologyDepthSynthesis.lean)
· [Zero-budget bounds](../ModalDistribution/LowerBound/TopologyDepthZero.lean)
· [General upper bound](../ModalDistribution/LowerBound/TopologyDepthLocalUpper.lean)

For the reduction family, `3 ≤ D* ≤ 5` is sharp at both endpoints. There is a
complete executable bound evaluator for any chosen simulation budget `s`:

\[
(L_s,U_s)=
\begin{cases}
(5,5),&\text{the machine halts within }s\text{ interpreter steps},\\
(3,5),&\text{otherwise}.
\end{cases}
\]

`Machines.bounds_correct` proves these bounds. The immediate-halting program
has optimum five; the explicit looping program has optimum three. Both exact
claims are checked, including nonhalting of the looping program. Bounded
simulation alone returns the interval `(3,5)` for the loop: failure to halt by
the chosen cutoff is not a nonhalting certificate.
[Runnable bounds and endpoint examples](../ModalDistribution/LowerBound/HistoryOptimalityMachines.lean)

There is no input-independent finite history cutoff that repairs the search.
For every `k`, the correlation triggered by `R(n) := k ≤ n` agrees with the
never-triggered correlation on every raw prehistory of height at most `k`, yet
their optima are five and three. `Computable.finite_cutoff` proves the agreement.
[Finite-query limit](../ModalDistribution/LowerBound/HistoryOptimalityComputable.lean)

“The best computable upper bound” also has no pointwise least solution over all
computable functions on these program codes. If a computable upper bound is
strict at one input, hard-code the true finite optimum at that one input and
leave the function unchanged elsewhere. The resulting function is computable
and strictly better there. A pointwise least computable upper bound would
therefore equal the noncomputable optimum everywhere. The same argument rules
out a pointwise greatest computable lower bound. The formal patch lemmas are
`DepthBoundSelection.no_least_upper` and `no_greatest_lower`. This leaves room
for sharp class-wide bounds and for best bounds within a specified restricted
formula language. [Finite-patch theorem](../ModalDistribution/LowerBound/DepthBoundSelection.lean)

## 7. New exact finite-topology results

| Instance | Exact original slow minimax | Matching upper and lower proofs |
|---|---:|---|
| Compulsory-hub star, constant correlation | 2 | `HubFast.Star.optimum_two`, with a new executable fast-enabled protocol |
| Exposure star with one actual row change | 2 | Existing instance lower bound; new `HubFast.Exposure.combined` and `exact_change` |
| Three participants; every learner has principal quorum `{0,1}`; total correlation; budget zero | 3 | `TopologyDepth.Principal.optimum_three` |
| Three acceptors, any two form a quorum; total correlation; budget zero | 4 | `TopologyDepth.Synthesis.Zero.tri_optimum_four` |
| Repaired seven-learner crossed-fuse topology; budget one | 4 | `TopologyDepth.Crossed.optimum_four` |
| Fuse topology with `B+1` fuses, `B≥1` | `B+3` | Existing fuse lower bound and recovery upper bound |
| Fixed five-participant computation-clock family; budget one | 3 or 5, according to nonhalting or halting | `Finite.Three.realizable_iff`, `Machines.optimum_five_iff_halts` |

The principal example's worst target has a designated deliverer outside the
minimal quorum. Participant two is eligible in the superset quorum consisting
of all three participants. The lower bound retains arbitrary initial auxiliary
events, so it is not restricted to echo/vote protocols.
[Principal instance](../ModalDistribution/LowerBound/PrincipalTopologyOptimum.lean)

The crossed-fuse lower bound uses the always-correlated learners with principal
quorums `{f1,x,t}`, `{f2,y,t}` and `{x,y}`. Two conflicting targets, both delivered
by `t`, cannot both have depth below four. A hiding-and-grafting argument keeps
the necessary participants sequential in both histories and invokes cascade
through `{x,y}`. The upper bound is one existing frozen recovery protocol
chosen before every target. This closes the previously missing instance lower
bound; it is independent of the static voting-order audits.
[Crossed instance](../ModalDistribution/LowerBound/CrossedTopologyOptimum.lean)

## 8. An explicit optimum protocol on the star, with the requested contracts

The new hub protocol uses the compulsory sequential participant's initial
proposal, echoes and slow deliveries as endorsements. A later free proposal is
not an initial endorsement. Every later hub endorsement agrees with its earlier
endorsements; a different participant can slow-deliver a value endorsed by the
hub. The hub can slow-deliver an observed proposal when it agrees with its
earlier endorsements. This gives the two-world good prefix for each target,
with the proposal author chosen as allowed by the original convention.

The fast-delivery permission is exactly the original `seqEchoes` guard. To make
it compatible with early slow deliveries, the hub's **echo** permission is
restricted to agree with earlier hub endorsements. Thus the original fast
backward, agreement, cascade, historical forwarding and all-live termination
contracts are retained; equality with every original echo execution is not
claimed.

`HubFast.Star.combined_budget` gives, for one protocol and an arbitrary nonempty
value type:

- `Local.CorrectOn` for the finite protected learner list;
- ordinary and hiding completion;
- the original `ThyLive` and `FastGuarantees`;
- exact equality with the original standard environment using the entire
  budget function `B : V → Nat`;
- a depth-two good execution for every protected target.

`Star.actual_fast` proves actual fast deliveries under actual all-live,
single-value antecedents, in the same protocol that attains the measured slow
depth. The exposure specialization preserves the exact original budget-one
environment and has an honest depth-two slow cone while every row realizes one
change. Worlds outside that cone may be authored outside its quorum, as the
original convention permits.
[Rules, correctness and completion](../ModalDistribution/LowerBound/HubFastProtocol.lean)
· [Targets](../ModalDistribution/LowerBound/HubFastWitness.lean)
· [Pointwise budgets and fast runs](../ModalDistribution/LowerBound/HubFastStar.lean)
· [Exposure specialization](../ModalDistribution/LowerBound/HubFastExposure.lean)

`HubFast.Executable` provides total permission evaluation, one-action execution
and finite schedule replay, with equivalence and preservation proofs. Running
it requires decidable equality on the participant and value types; values need
not be finite. The checked replay uses protected learners `[7,9]` and value
`1000000`, first slow-delivers at depth two, then emits three echoes and six
fast deliveries. It returns eleven worlds and six fast deliveries. Fair and
hiding completion are proved separately; the replay is not an autonomous fair
network scheduler. [Executable rules and replay](../ModalDistribution/LowerBound/HubFastExecutable.lean)

## 9. Reproduction and scope boundary

From the project root, using the pinned Lean toolchain:

```sh
lake build
lake build ModalDistribution.LowerBound.HistoryOptimalityMachines
lake build ModalDistribution.LowerBound.HistoryOptimalityFast
lake build ModalDistribution.LowerBound.HubFastExecutable
lake build ModalDistribution.LowerBound.HubFastExposure
lake build ModalDistribution.LowerBound.CrossedTopologyOptimum
lake build ModalDistribution.LowerBound.PrincipalTopologyOptimum
```

The full build includes the axiom audit and guarded executable examples. The
mathematical reductions and all stated protocol results are kernel checked;
the final undecidability consequence uses the separately identified classical
halting theorem.

The full-domain obstruction described in this document is strengthened by
[update 03](delivery-invariant-depth.md): the exact optimum is not computable, and no uniform effective optimal
compiler exists, even for delivery-invariant correlation programs. The new exact values are three and four; its undecidable
threshold is strict improvement below four, not improvement below the original
budget-one HBB4CLocal bound of five. The exact optimum, optimal executable
compiler, and binary-payload sufficiency for finite exposure truth tables
remain unresolved here.
