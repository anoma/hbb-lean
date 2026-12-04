# Computing the exact depth for finite exposure tables

**Update 09:** the finite optimizer now has a checked cutoff on scored payloads.
[Bound, reduced search and exact scope](payload-target-cutoff.md).
The original exact finite-exposure result below is retained.

**Update 08 closes the separate fast-witness issue in this update-07 note.**
The exact optimizer now has an honest all-live depth-three fast delivery
with exactly one actual proposal, without changing its slow optimum or
original guarantees. The two-value/infinite-value issue remains open.
[New theorem and proof](optimal-fast-witness.md)

Update 07. The questions are stated in
[`exposure-depth-questions.md`](exposure-depth-questions.md).

## Result and scope

For finite participants and finite values, the original protected worst-target
optimum is computable for every exposure table satisfying the original
stability assumption and having a nonempty original environment. Correlation
rows may change. Learners retain their individual budgets. A terminating
finite search returns one protocol attaining that optimum simultaneously for
every protected target, with original correctness, hiding completion,
`ThyLive`, and all five original `FastGuarantees`.
[Exact decision equivalence](../ModalDistribution/LowerBound/ChangingExposureOptimum.lean) ·
[Combined optimal fast protocol](../ModalDistribution/LowerBound/ChangingExposureOptimumFast.lean)

The scored runs are unchanged: each target fixes a protected learner, a value,
a whole quorum and a designated member; the quorum must have another member.
A witness has exactly that quorum live, one actual proposal, and an honest
quorum-only slow-delivery cone satisfying `AfterProposal`. Quorum supersets
are scored too. The lower bound quantifies over every original correct hiding
protocol, including protocols without fast guarantees.
[Original protected objective](../ModalDistribution/LowerBound/SeedProtectedOptimum.lean) ·
[Unchanged target attainment](../ModalDistribution/LowerBound/SeedTargetAttainment.lean)

| Question | Status after update 07 |
|---|---|
| Compute the original optimum on finite exposure tables and finite values | Yes. Finite acceptance is equivalent to original realizability at every candidate depth. |
| Construct optimal runnable local rules on those inputs | Yes. The selected finite seed parameterizes guarded ranked recovery with public fast echoes. |
| Compute or optimally compile arbitrary delivery-invariant programs | No uniform algorithm. Update 03's reduction remains invariant in both halting cases. |
| Reduce exposure instances to two payload values, including infinite values | Open. The finite-value theorem does not establish this reduction. |

The general compiler preserves `FastGuarantees`: backward permission,
fast agreement with the original `seqQuorum` premise, fast-to-slow cascade,
historical fast forwarding, and all-live fast termination. A separate
**depth-three fast witness with one actual proposal is not yet proved for
arbitrary changing rows**. Updates 04–06 retain that additional witness on
their respective classes. The general compiler's public echo guard can delay
an echo until finite continuation safety is established.
[Fast contracts](../ModalDistribution/LowerBound/GuardedLearnerFastContracts.lean) ·
[Concrete public echo rule](../ModalDistribution/LowerBound/GuardedLearnerFastRules.lean)

## The finite formula

Let `L` be the protected learner list. Define

\[
U=4+\max\bigl(\{B(a)-1:a\in L\}\cup\{0\}\bigr),
\]

where subtraction is natural-number subtraction. Thus a common positive
budget gives `U = B + 3`; zero protected budgets give `U = 4`. The existing
pooled exposure protocol supplies an original realization at `U`, so this
search bound does not assume the existence of an optimal protocol.
[Computed bound and original witness](../ModalDistribution/LowerBound/ChangingExposureOptimumBounds.lean)

For each `d` from zero through `U`, enumerate the finite normalized seed
assignments `A_d`. Each assignment chooses one bounded honest delivery cone
for each protected target. Build their literal union `F`, and set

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

This is an explicit finite-enumeration formula. It is not the earlier test
over all finite histories. `ChangingExposureOptimumSearch.synthesize` is its
executable implementation, and
`ChangingExposureOptimum.select_iff_realizableOn` proves the equivalence at
every depth. When no protected target exists the result is zero; otherwise
it is at least two.
[Executable search](../ModalDistribution/LowerBound/ChangingExposureOptimumSearch.lean) ·
[Exact equivalence and minimum](../ModalDistribution/LowerBound/ChangingExposureOptimum.lean)

## Why unbounded histories have a finite exact test

The cutoff is a bound on recorded history information, not an assumed bound
on execution length. Relative to the finite anchor `A`, the record stores:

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
[Record and exact equality theorem](../ModalDistribution/LowerBound/FiniteContinuationState.lean) ·
[Step simulation](../ModalDistribution/LowerBound/FiniteFrontierSimulation.lean) ·
[Extension simulation](../ModalDistribution/LowerBound/FiniteContinuationSimulation.lean)

A finite exploration records one actual representative per reachable record.
It does not treat every bit pattern as realizable. Initial actions are
restricted to exact anchors. This restriction matches the generated rules:
every new nonproposal action has a nonempty strict past, while all initial
null and proper proposal tuples have already been placed in `A`.
[Finite representative exploration](../ModalDistribution/LowerBound/FiniteRepresentativeReachability.lean) ·
[Exact anchored reachability](../ModalDistribution/LowerBound/FiniteContinuationReachability.lean) ·
[Initial anchors](../ModalDistribution/LowerBound/InitialContinuationAnchors.lean)

For every representative, learner and value, a node survives precisely when
it belongs to the greatest finite set satisfying three conditions: it is safe
against every relevant seed decision; every admitted continuation successor
survives; and required normalized continuations and correlated protected
learner transfers survive. Iterative deletion computes this set. The final
Happy and Cascade tests inspect only representative histories, finite live
masks, seed decisions, protected learners and values.
[Finite greatest fixed point](../ModalDistribution/LowerBound/FiniteSafetyKernel.lean) ·
[Concrete node graph](../ModalDistribution/LowerBound/FiniteContinuationKernel.lean) ·
[Exact Boolean acceptance test](../ModalDistribution/LowerBound/FiniteContinuationChecksExecutable.lean)

Two fresh common-view null layers make the required completion records
independent of intermediate live actions. Merely recording the set of exposed
participants would not establish this fact. The exact normalization proof is
used both to derive necessary tests from an arbitrary original protocol and
to construct completion for the generated protocol.
[Normalization theorem](../ModalDistribution/LowerBound/FiniteFrontierNormalization.lean)

## Correctness of the formula and compiler

For necessity, take any original protocol realizing depth `d`. Select its
honest single-proposal target cones and normalize their list syntax and
auxiliary labels by a global protocol isomorphism. The selected normalized
cones occur in `A_d`. Global agreement gives the seed-agreement test. Original
ordinary and hiding completion give the finite continuation tests. Proposal
provenance is needed only for a seed learner related at the empty history to
a protected learner. This does not assume that admitted rows stay fixed.
The proof also handles empty and singleton value types.
[General normalization completeness](../ModalDistribution/LowerBound/ChangingExposureOptimumComplete.lean) ·
[Necessity of continuation checks](../ModalDistribution/LowerBound/FiniteContinuationChecksNecessary.lean) ·
[Restricted provenance](../ModalDistribution/LowerBound/HonestExposureProvenance.lean)

For sufficiency, the compiler retains the exact seed permissions and adds
learner-indexed echoes, ranked votes, frozen-row recovery and public fast
rules. Normal votes test the computed finite guard. Public and private echoes
check their author's earlier echoes; root certificates may use both labels.
New slow delivery checks seed safety. Finite saturation, followed by null
observation layers, proves ordinary and hiding completion in the original
environment. The construction keeps every exact seed witness, so the added
recovery mechanism does not increase its scored depth.
[Rules](../ModalDistribution/LowerBound/GuardedLearnerFastRules.lean) ·
[Completion](../ModalDistribution/LowerBound/GuardedLearnerFastTerminal.lean) ·
[Protocol and hiding](../ModalDistribution/LowerBound/GuardedLearnerFastProtocol.lean) ·
[Finite input compiler](../ModalDistribution/LowerBound/GuardedLearnerFastCompiler.lean)

The theorem
`ChangingExposureOptimum.Fast.synthesize_optimal_protocol`
combines successful finite search, the actual generated protocol, all target
witnesses, the original contracts and the universal lower bound. In
particular, if any original protocol attained a smaller cap, necessity would
produce an accepted candidate at that smaller cap, contradicting the
selection of the first successful cap.
[Combined theorem](../ModalDistribution/LowerBound/ChangingExposureOptimumFast.lean)

## Running the generated rules

`ChangingExposureOptimum.Fast.rulesCheck` decides whether a supplied finite
history is permitted by the actual protocol returned by `synthesize`.
`Fast.perform` checks and appends one proper action. Their specification
proofs refer to that same protocol and finite compiler configuration.
The runtime functions take the returned finite seed, participants, values,
protected learners, quorum bases, exposure table and budgets. They do not
evaluate semantic set codes, a fairness predicate, or an unspecified safety
oracle. The semantic protocol definition uses a set-indexed class code;
the executable evaluator replaces that code with equivalent finite masks.
[Actual output evaluator and exact specifications](../ModalDistribution/LowerBound/ChangingExposureOptimumExecutable.lean) ·
[Concrete finite permission checker](../ModalDistribution/LowerBound/GuardedLearnerFastExecutable.lean) ·
[Finite recovery guards](../ModalDistribution/LowerBound/FiniteRecoveryGuards.lean)

With finite input names encoded by integers, finite histories can be
enumerated and filtered by `rulesCheck`. Thus the compiler meets the stated
computable-enumeration meaning of runnable. This does not require deciding
which permitted histories are fair.

## Known exact values

With every learner protected,
`ChangingExposureOptimum.synthesized_depth_eq_original` identifies the computed
answer with `TopologyDepth.Synthesis.first` at the same bound. `known_depth`
transfers every previously proved exact score to the executable search.
This is a proof of the answers below, not a claim that the enormous exhaustive
search was run on each example.
[Equality with the original score](../ModalDistribution/LowerBound/ChangingExposureOriginalScore.lean)

| Instance | Computed mathematical answer | Existing exact proof |
|---|---|---|
| Star with a compulsory participant in every quorum | 2 | [Star exposure optimum](../ModalDistribution/LowerBound/TopologyDepthExposure.lean) |
| Three participants; every learner has principal minimal quorum `{0,1}`; total zero-budget correlation | 3 | [Principal optimum](../ModalDistribution/LowerBound/PrincipalTopologyOptimum.lean) |
| Three acceptors, any two a quorum; total zero-budget correlation; at least two values | 4 | [Three-acceptor optimum](../ModalDistribution/LowerBound/TopologyDepthZero.lean) |
| Repaired crossed fuses, budget one | 4 | [Crossed optimum](../ModalDistribution/LowerBound/CrossedTopologyOptimum.lean) |
| Fuse instance with `B+1` fuses, `B≥1` | `B+3` | [Fuse upper and lower bounds](../ModalDistribution/LowerBound/FuseTopologyOptimum.lean) |

## Size and complexity bounds

The implementation is an exhaustive decision procedure. The following are
checked list-size and pass bounds, including duplicate entries. They do not
assume constant-cost candidate checks or cached representative tables.
[Search-size proofs](../ModalDistribution/LowerBound/SeedSearchSize.lean) ·
[Continuation-size proofs](../ModalDistribution/LowerBound/ChangingExposureSearchSize.lean)

Write `n` for participant-list length, `m` for value-list length, `ℓ` for the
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

At cap `d`, exactly `C_d^t` bounded assignments are enumerated before filtering.
The outer search visits caps through `U` until it succeeds. For a candidate
with `f` anchor-list entries, the combined record has width

\[
W=3n+2f+n2^{f+n},\qquad S=2^W.
\]

The representative exploration selects at most `S` histories. There are at
most `N=S m²` guard nodes. The deletion algorithm makes at most `N` passes
and `N²` node-retention tests. A representative with outer history-list
length `h` has at most `f+n2^h` immediate successors. Normalization contributes
at most `2^n(1+ℓ)` successors per node. Anchor length is bounded by
` t(1+2K)+n(1+m) `. These quantities describe why exhaustive evaluation can be
very large. Equality of recursive histories, exposure/environment checks,
lookup and repeated recomputation add work to these counts; no polynomial
runtime or practical large-instance implementation is asserted.

The raw-history length `h` above also has a checked finite bound. If `p_A` is
the maximum literal predecessor-list length of an anchor tuple, then every
selected representative satisfies

\[
h+2\le(p_A+2)2^S.
\]

Its normalized outer-list length plus one is at most
`(p_A+2)2^S+2n`. The proof follows the actual representative selection loop;
it does not postulate that an arbitrary execution has a short path. Each
selected representative is obtained from an earlier selected representative,
and one such step at most doubles the relevant raw-list width and adds two.
Thus the stated cut-enumeration bounds depend entirely on finite input data.
[Checked representative growth](../ModalDistribution/LowerBound/FiniteContinuationRepresentativeSize.lean)

## Remaining issues

The exposure-only two-value question is still open. No theorem here turns an
arbitrary optimal binary strategy into one common strategy for every payload.
Checking pairwise restrictions of a fixed finite seed is not enough: selecting
one compatible seed family for each pair does not select a common family for
all pairs. The delivery-invariant counterexample from update 03 does not
supply an exposure counterexample.
[Pair-locality theorem and its scope](../ModalDistribution/LowerBound/SeedPairLocality.lean) ·
[Delivery-invariant result](delivery-invariant-depth.md)

Consequently the exact algorithm and optimizer above require a finite list
covering the full value/learner type. The earlier pooled recovery protocol
still gives its verified bound for arbitrary value types; this is not an
exact instance optimizer for infinite values.
[Arbitrary-value recovery](combined-recovery.md)

A general depth-three fast witness for the new optimum compiler also remains
open, separately from the five checked fast contracts. These two issues remain
on the active work list.
