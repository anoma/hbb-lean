# Computing the exact depth for finite exposure tables

For finite participants and a finite value type, the best achievable
worst-target depth is computable for every stable exposure table. A
terminating finite search returns that depth together with one runnable
protocol that attains it for every protected target. Correlation rows may
change with exposure, and every learner keeps its own budget.

Two further notes extend the same optimizer without changing the depth it
returns. [optimal-fast-witness.md](optimal-fast-witness.md) adds an honest
all-live fast delivery at depth three with one proposal.
[payload-target-cutoff.md](payload-target-cutoff.md) lets each depth test
score only a bounded number of payloads. The questions are stated in
[exposure-depth-questions.md](exposure-depth-questions.md).

## Result and scope

Inputs are a finite nonempty participant list, a finite nonempty
value/learner type with a covering list and decidable equality, a finite
protected learner list, an exact finite quorum basis for each learner, a
Boolean exposure table, and the whole budget function `B`. The theorem
assumes the original stability promise `LocalEnvStable` and a nonempty
original environment. It does not decide the stability promise.

The returned protocol has original correctness (`Local.CorrectOn`), hiding
completion, the exact original environment, the original `ThyLive`, and all
five original `FastGuarantees`. The lower bound ranges over every original
correct protocol with hiding completion, including protocols without fast
guarantees.
[Exact decision equivalence](../ModalDistribution/LowerBound/ExposureOptimum/ChangingExposureOptimum.lean) ·
[Combined optimal fast protocol](../ModalDistribution/LowerBound/ExposureOptimum/ChangingExposureOptimumFast.lean)

- **Computing the optimum.** Finite acceptance is equivalent to original
  realizability at every candidate depth.
- **Runnable optimal rules.** The selected finite seed history parameterizes
  local rules whose permission check is a terminating Boolean function.
- **Arbitrary delivery-invariant programs.** No uniform algorithm computes
  or optimally compiles them; both branches of the halting reduction are
  delivery-invariant. These histories are not exposure tables.
  [delivery-invariant-depth.md](delivery-invariant-depth.md)

## The objective

The scoring convention is the one in [topology-depth.md](topology-depth.md).
A target fixes a protected learner, a value, a whole quorum and a designated
member; the quorum must have another member. Its witness is a fair run with
exactly that quorum live, one actual proposal, and an honest quorum-only
slow-delivery cone satisfying `AfterProposal`. Quorum supersets and every
designated deliverer are scored. One protocol must serve all targets.

`SeedProtectedOptimum.RealizableOn` makes the protected list explicit.
Agreement is global; Happy Termination and Cascade Termination apply to the
protected learners. Ordinary completion, hiding completion, the environment
and `ThyLive` keep their original definitions. When the protected list covers
the whole value/learner type, `SeedProtectedOptimum.realizableOn_iff_original`
identifies this predicate with the original
`TopologyDepth.Synthesis.Realizable`.
[Protected objective](../ModalDistribution/LowerBound/SeedSearch/SeedProtectedOptimum.lean) ·
[Target attainment](../ModalDistribution/LowerBound/SeedCompiler/SeedTargetAttainment.lean)

The compiler preserves `FastGuarantees`: the `seqEchoes` backward guard,
fast agreement with the original `seqQuorum` premise, fast-to-slow cascade,
historical fast forwarding, and all-live fast termination. Its public echo
guard can delay an echo until finite continuation safety holds. The
additional depth-three fast run with exactly one proposal is proved for the
startup-enriched output in [optimal-fast-witness.md](optimal-fast-witness.md).
[Fast contracts](../ModalDistribution/LowerBound/GuardedRecovery/GuardedLearnerFastProtocol.lean) ·
[Public echo rule](../ModalDistribution/LowerBound/GuardedRecovery/GuardedLearnerFastRules.lean)

## The finite formula

Let `L` be the protected learner list. Define

\[
U=4+\max\bigl(\{B(a)-1:a\in L\}\cup\{0\}\bigr),
\]

where subtraction is natural-number subtraction (`rankCeiling B L + 4`).
A common positive budget gives `U = B + 3`; zero protected budgets give
`U = 4`. The pooled exposure protocol of
[heterogeneous-recovery.md](heterogeneous-recovery.md) realizes depth `U` in
the original environment, so this bound does not presuppose an optimal
protocol.
[Computed bound and original witness](../ModalDistribution/LowerBound/ExposureOptimum/ChangingExposureOptimumBounds.lean)

For each `d` from zero through `U`, enumerate the finite list `A_d` of
normalized seed assignments. An assignment chooses one candidate delivery
tuple for each target key. Target keys are protected learner, payload,
participant mask that is a quorum, and designated member with another quorum
member; supersets of basis quorums are included. With `t` keys and `n`
participants, put `K = t*n*d`. A candidate tuple has causal depth at most
`d`, predecessor lists of length at most `2K`, and labels from the finite
alphabet of null, proper proposals, proper slow deliveries and `K` reserved
auxiliary labels.

Parse the chosen tuples as the union `F` of their causal cones, rejecting
non-hereditary histories, and set

\[
A=F\cup\{\text{all initial null tuples and all initial proper proposals}\}.
\]

Acceptance checks original seed agreement, the required proposal provenance,
the finite continuation conditions described below, and every target witness.
The answer is

\[
\boxed{D^*(T,\kappa,B,L)=
 \min\{d\le U:\exists s\in A_d,\exists F,
   \operatorname{build}(s)=\operatorname{some}(F)
   \land\operatorname{accepted}(F,s)\}.}
\]

Every list and test in this expression is executable; it does not quantify
over arbitrary finite runs or protocols.
`ChangingExposureOptimumSearch.synthesize` implements it, and
`ChangingExposureOptimum.select_iff_realizableOn` proves the equivalence at
every depth. With no protected target the result is zero; otherwise it is
at least two.
[Executable search](../ModalDistribution/LowerBound/ExposureOptimum/ChangingExposureOptimumSearch.lean) ·
[Exact equivalence and minimum](../ModalDistribution/LowerBound/ExposureOptimum/ChangingExposureOptimum.lean)

## Why a finite syntax list covers every protocol

An honest depth-`d` cone has at most `n*d` distinct worlds. That alone does
not make the raw syntax finite: predecessor lists keep order and duplicate
entries, and there are infinitely many auxiliary labels. Two global
bijections remove both sources.

First, a membership-preserving permutation of predecessor lists bounds every
chosen list by `2K`. It is lifted recursively to all worlds, not only the
selected witnesses. Second, a permutation of event labels fixes null, proper
proposals and proper slow deliveries, and sends every chosen auxiliary label
into the reserved finite alphabet. Both preserve authors, causal
accessibility, sequentiality, hereditary transitivity and exact causal depth.
[List normalization](../ModalDistribution/LowerBound/SyntaxTransport/FiniteSeedEncoding.lean) ·
[Label normalization](../ModalDistribution/LowerBound/SyntaxTransport/FiniteSeedLabels.lean) ·
[Finite candidate theorem](../ModalDistribution/LowerBound/SyntaxTransport/FiniteSeedSyntax.lean)

The whole protocol is conjugated through these bijections. The transport
preserves local closure, free proposals, ordinary and hiding completion,
correctness, `ThyLive` and target witnesses. Because correlation is
exposure-based and sequentiality is unchanged, the transported protocol has
the same original environment, including the whole budget function.
[List protocol transport](../ModalDistribution/LowerBound/SyntaxTransport/HistoryAutomorphismTransport.lean) ·
[Label protocol transport](../ModalDistribution/LowerBound/SyntaxTransport/EventLabelProtocolTransport.lean) ·
[Seed transport](../ModalDistribution/LowerBound/SeedSearch/SeedNormalizationTransport.lean)

Proposal provenance is forced by correctness. Suppose a seed slow delivery
for a learner related at the empty history to a protected learner lacks its
delivered proposal in its strict past. With two distinct payloads, a
proposal-free cone could be completed after adding a different sole
proposal, contradicting Agreement and Happy Termination. Singleton and empty
value types are handled by separate explicit constructions.
[Restricted provenance](../ModalDistribution/LowerBound/ExposureOptimum/HonestExposureProvenance.lean) ·
[Singleton construction](../ModalDistribution/LowerBound/SeedSearch/SeedSingletonComplete.lean)

## Why unbounded histories have a finite exact test

The cutoff bounds recorded history information, not execution length.
Relative to the finite anchor `A`, the record stores:

1. Which participants are sequential.
2. Which exact anchor tuples are present and the anchor information needed
   for grafting a hidden seed cone.
3. For each participant, whether it has a tuple outside `A`.
4. Which world types are realized: an author, exact anchor membership in its
   causal cone, and which sequential authors' histories that cone covers.

Two histories with equal records can simulate each other's permitted
continuation steps. Exact anchor tuples remain exact. A new non-anchor tuple
with a nonempty strict past can be simulated by a fresh null tuple. Literal
past lists are padded to prevent accidental tuple equality; padding preserves
membership and the required sequentiality information.
[Record and exact equality theorem](../ModalDistribution/LowerBound/ContinuationKernel/FiniteContinuationState.lean) ·
[Step simulation](../ModalDistribution/LowerBound/ContinuationKernel/FiniteFrontierSimulation.lean) ·
[Extension simulation](../ModalDistribution/LowerBound/ContinuationKernel/FiniteContinuationSimulation.lean)

A finite exploration records one actual representative per reachable record.
It does not treat every bit pattern as realizable. Initial actions are
restricted to exact anchors. This matches the generated rules: every new
nonproposal action has a nonempty strict past, and all initial null and
proper proposal tuples are already in `A`.
[Finite representative exploration](../ModalDistribution/LowerBound/ContinuationKernel/FiniteRepresentativeReachability.lean) ·
[Exact anchored reachability](../ModalDistribution/LowerBound/ContinuationKernel/FiniteContinuationReachability.lean) ·
[Initial anchors](../ModalDistribution/LowerBound/ContinuationKernel/InitialContinuationAnchors.lean)

For every representative, learner and value, a node survives exactly when it
belongs to the greatest finite set satisfying three conditions: it is safe
against every relevant seed decision; every admitted continuation successor
survives; and required normalized continuations and correlated protected
learner transfers survive. Iterative deletion computes this set. The final
Happy and Cascade tests inspect only representative histories, finite live
masks, seed decisions, protected learners and values.
[Finite greatest fixed point](../ModalDistribution/LowerBound/ContinuationKernel/FiniteSafetyKernel.lean) ·
[Concrete node graph](../ModalDistribution/LowerBound/ContinuationKernel/FiniteContinuationKernel.lean) ·
[Exact Boolean acceptance test](../ModalDistribution/LowerBound/ContinuationKernel/FiniteContinuationChecksExecutable.lean)

Two fresh common-view null layers make the required completion records
independent of intermediate live actions. Recording only the set of exposed
participants would not establish this. The same normalization proof derives
necessary tests from an arbitrary original protocol and constructs completion
for the generated protocol.
[Normalization theorem](../ModalDistribution/LowerBound/ContinuationKernel/FiniteFrontierNormalization.lean)

## Correctness of the formula and compiler

For necessity, take any original protocol realizing depth `d`. Select its
honest single-proposal target cones and normalize them as above; the
normalized cones occur in `A_d`. Global agreement gives the seed-agreement
test. Original ordinary and hiding completion give the finite continuation
tests. Proposal provenance is required only for a seed learner related at
the empty history to a protected learner. No assumption that admitted rows
stay fixed is made.
[General normalization completeness](../ModalDistribution/LowerBound/ExposureOptimum/ChangingExposureOptimumComplete.lean) ·
[Necessity of continuation checks](../ModalDistribution/LowerBound/ContinuationKernel/FiniteContinuationChecksNecessary.lean)

For sufficiency, the compiler keeps the exact seed permissions and adds
learner-indexed echoes, ranked votes, frozen-row recovery and public fast
rules. Normal votes test the computed finite guard. Public and private echoes
check their author's earlier echoes; root certificates may use both labels.
New slow delivery checks seed safety. Finite saturation, followed by null
observation layers, proves ordinary and hiding completion in the original
environment. Every exact seed witness stays permitted, so recovery does not
increase its scored depth.
[Rules](../ModalDistribution/LowerBound/GuardedRecovery/GuardedLearnerFastRules.lean) ·
[Completion](../ModalDistribution/LowerBound/GuardedRecovery/GuardedLearnerTerminal.lean) ·
[Protocol and hiding](../ModalDistribution/LowerBound/GuardedRecovery/GuardedLearnerFastProtocol.lean) ·
[Finite input compiler](../ModalDistribution/LowerBound/GuardedRecovery/GuardedLearnerFastCompiler.lean)

`ChangingExposureOptimum.Fast.synthesize_optimal_protocol` combines the
successful finite search, the generated protocol, all target witnesses, the
original contracts and the universal lower bound. If any original protocol
attained a smaller cap, necessity would produce an accepted candidate at that
cap, contradicting the choice of the first successful cap.
[Combined theorem](../ModalDistribution/LowerBound/ExposureOptimum/ChangingExposureOptimumFast.lean)

## Running the generated rules

`ChangingExposureOptimum.Fast.rulesCheck` decides whether a supplied finite
history is permitted by the protocol returned by `synthesize`.
`ChangingExposureOptimum.Fast.perform` checks and appends one proper action.
Their specification proofs refer to that same protocol. The runtime
functions take the returned finite seed, participants, values, protected
learners, quorum bases, exposure table and budgets. They do not evaluate
semantic set codes, a fairness predicate or an unspecified safety oracle:
the executable evaluator replaces the semantic set-indexed class code with
equivalent finite masks.
[Output evaluator and specifications](../ModalDistribution/LowerBound/ExposureOptimum/ChangingExposureOptimumExecutable.lean) ·
[Finite permission checker](../ModalDistribution/LowerBound/GuardedRecovery/GuardedLearnerFastExecutable.lean) ·
[Finite recovery guards](../ModalDistribution/LowerBound/GuardedRecovery/FiniteRecoveryGuards.lean)

With finite input names encoded by integers, finite histories can be
enumerated and filtered by `rulesCheck`. This is the meaning of "runnable"
used here; it does not require deciding which permitted histories are fair.
The startup-enriched output of
[optimal-fast-witness.md](optimal-fast-witness.md) has its own `rulesCheck`
and `perform` with the same guarantees.

## Known exact values

With every learner protected,
`ChangingExposureOptimum.synthesized_depth_eq_original` identifies the
computed answer with `TopologyDepth.Synthesis.first` at the same bound, and
`ChangingExposureOptimum.known_depth` transfers every proved exact score to
the executable search. These answers are proved, not obtained by running the
exhaustive search on each example.
[Equality with the original score](../ModalDistribution/LowerBound/ExposureOptimum/ChangingExposureOriginalScore.lean)

| Instance | Computed answer | Exact proof |
|---|---|---|
| Star with a compulsory participant in every quorum | 2 | [Star exposure optimum](../ModalDistribution/LowerBound/TopologyOptimum/TopologyDepthExposure.lean) |
| Three participants; every learner has principal minimal quorum `{0,1}`; total zero-budget correlation | 3 | [Principal optimum](../ModalDistribution/LowerBound/TopologyOptimum/PrincipalTopologyOptimum.lean) |
| Three acceptors, any two a quorum; total zero-budget correlation; at least two values | 4 | [Three-acceptor optimum](../ModalDistribution/LowerBound/TopologyOptimum/TopologyDepthZero.lean) |
| Repaired crossed fuses, budget one | 4 | [Crossed optimum](../ModalDistribution/LowerBound/TopologyOptimum/CrossedTopologyOptimum.lean) |
| Fuse instance with `B+1` fuses, `B≥1` | `B+3` | [Fuse upper and lower bounds](../ModalDistribution/LowerBound/TopologyOptimum/FuseTopologyOptimum.lean) |

For constant total correlation with one quorum system shared by every
learner, a closed 2/3/4 criterion that needs no search is proved in
[constant-total-classification.md](constant-total-classification.md).

## Fixed rows and the bound of four

A learner with budget zero has, on every admitted history, the exposure row
it has at the empty history (`ZeroBudgetExposureRows.row_eq_empty`). For
constant total correlation every realized correlation depth is zero, and the
original environment with any individual budgets equals the zero-budget
environment (`ConstantTotalOptimumBounds.environment_eq_zero`). On such
instances the original protocol HBB4CLocal already delivers at depth four,
so the optimum is two, three or four for a nonempty target family
(`Synthesis.Zero.optimum`; see [topology-depth.md](topology-depth.md)), and
the general search above computes which. Constant total correlation with one
shared quorum system has a closed formula:
[constant-total-classification.md](constant-total-classification.md).
[Zero-budget rows](../ModalDistribution/LowerBound/ExposureCorrelation/ZeroBudgetExposureRows.lean) ·
[Constant-total environment equality](../ModalDistribution/LowerBound/ConstantTotal/ConstantTotalOptimumBounds.lean)

## Size and complexity bounds

The implementation is an exhaustive decision procedure. The following are
checked list-size and pass bounds, counting duplicate entries. They do not
assume constant-cost candidate checks or cached representative tables.
[Search-size proofs](../ModalDistribution/LowerBound/SeedSearch/SeedSearchSize.lean) ·
[Continuation-size proofs](../ModalDistribution/LowerBound/ExposureOptimum/ChangingExposureSearchSize.lean)

Write `n` for participant-list length, `m` for value-list length, `ℓ` for
protected-list length, and `t` for the target-key count. Then

\[
t\le\ell mn2^n,\qquad K=tnd,\qquad
q=1+m+m^2+K.
\]

Let

\[
L(x,0)=1,\quad L(x,j+1)=1+xL(x,j),\quad
C_0=0,\quad C_{i+1}=nqL(C_i,2K).
\]

Here `q` is the label-alphabet size and `L(x,j)` counts lists of length at
most `j` over `x` symbols. At cap `d`, exactly `C_d^t` bounded assignments
are enumerated before filtering; the outer search visits caps up to `U`
until one succeeds. For a candidate
with `f` anchor-list entries, the continuation record has width

\[
W=3n+2f+n2^{f+n},\qquad S=2^W.
\]

The representative exploration selects at most `S` histories. There are at
most `N=S m²` guard nodes. The deletion algorithm makes at most `N` passes
and `N²` node-retention tests. A representative with outer history-list
length `h` has at most `f+n2^h` immediate successors. Normalization
contributes at most `2^n(1+ℓ)` successors per node. Anchor length is at most
`t(1+2K)+n(1+m)`. Equality of recursive histories, environment checks,
lookup and recomputation add work to these counts; no polynomial runtime or
practical large-instance implementation is claimed.

The raw-history length `h` also has a checked bound. If `p_A` is the maximum
literal predecessor-list length of an anchor tuple, every selected
representative satisfies

\[
h+2\le(p_A+2)2^S,
\]

and its normalized outer-list length plus one is at most `(p_A+2)2^S+2n`.
The proof follows the actual representative selection loop: each selected
representative comes from an earlier one, and one step at most doubles the
relevant raw-list width and adds two. So the cut-enumeration bounds depend
only on finite input data.
[Representative growth](../ModalDistribution/LowerBound/ExposureOptimum/FiniteContinuationRepresentativeSize.lean)

## Open questions

1. **Two payloads.** Whether two payload values determine the optimum of a
   general exposure instance is open. For constant total correlation with
   one shared quorum system, every finite payload type with at least two
   values gives the same optimum as `Nat`
   ([constant-total-classification.md](constant-total-classification.md),
   [remaining-questions-results.md](remaining-questions-results.md)).
   Beyond that subclass, the strongest general reduction is the finite
   payload cutoff of [payload-target-cutoff.md](payload-target-cutoff.md),
   which is larger than two. Pairwise acceptance of one fixed seed family
   implies acceptance of the whole family
   (`FiniteContinuationPairChecks.checks_of_pairs`, in
   [optimal-fast-witness.md](optimal-fast-witness.md)), but pairwise
   feasibility may use different witnesses for the same payload, and no
   theorem selects one common family. No exposure-based counterexample is
   known; the delivery-invariant counterexample is not an exposure table.
2. **Infinite payloads.** The optimizer needs a finite list covering the
   value/learner type. An exact optimal compiler for infinitely many
   effectively encoded payloads exists for constant total correlation with
   one shared quorum system
   ([countable-constant-total-compiler.md](countable-constant-total-compiler.md)).
   For general changing exposure it is open; the outstanding steps are listed
   in [infinite-payload-results.md](infinite-payload-results.md). The pooled
   recovery protocol of [combined-recovery.md](combined-recovery.md) gives a
   verified upper bound for arbitrary value types, which need not equal the
   instance optimum.

## Verification

```sh
lake build
lake exe axiom-audit
```

`lake exe axiom-audit` checks that every declaration in the library depends
only on `propext`, `Classical.choice` and `Quot.sound`, so it rejects `sorry`
and custom axioms. Classical choice appears in proofs that an arbitrary
protocol has a normalized finite witness family; the search, parameter checks
and action checks are executable definitions.
