# An optimal compiler for effective countable payloads under constant total correlation

When every learner shares one quorum system and correlation is constant and
total, one executable procedure computes the optimal depth (2, 3 or 4) and
returns a single protocol attaining it for every payload, including unbounded
`Nat` payloads, with an exact Boolean test for its permitted histories. The
optimum equals the optimum for any finite payload type with at least two
values.

## Scope and exact optimum

Fix a finite participant type, one quorum system `L` used by **every** learner,
constant total correlation `κTop`, a nonempty finite list of protected learners,
and at least one protected target. Payloads may be natural numbers or another
effectively enumerable infinite type with decidable equality. The original
joint learner/payload sort is retained. Budgets may be any function
`B : V → Nat`; under constant total correlation every correlation row has
depth zero, so these budgets give the same original environment.
[Budget equivalence](../ModalDistribution/LowerBound/ConstantTotal/ConstantTotalOptimumBounds.lean)

The exact original worst-target depth is

\[
D^*=\begin{cases}
2,&\text{the hub condition or the two-participant condition holds},\\
3,&\neg\mathsf{Hub}\land\neg\mathsf{Pair}\land\mathsf{DoubleTriple},\\
4,&\text{otherwise}.
\end{cases}
\]

The hub condition means that a participant belongs to every quorum and two
quorums intersect only at that participant. The two-participant condition
means that the participant type has exactly two members and every quorum is
the entire participant type. All three tests can be performed on a finite
quorum basis. The procedure must test the depth-two conditions first: a hub
instance need not satisfy the triple-intersection condition.
Here `DoubleTriple` means that every three quorums have at least two
distinct participants in common.
[Finite criterion](../ModalDistribution/LowerBound/ConstantTotal/DepthThreeQuorumCheck.lean)
· [Finite classification](../ModalDistribution/LowerBound/ConstantTotal/DepthThreeClassification.lean)

`InfinitePayloadDepthClassification.depthCheck_optimum_budget` proves that the
computed number is attained by one correct, hiding-completable protocol and is
a lower bound for every protocol in the original protected comparison class.
`nat_optimum` specializes this result to natural-number payloads without any
additional supply input. `finite_payload_equality` proves equality with the
optimum on **every** finite type having at least two values and nonempty
protected targets, with the same common quorum system and total correlation.
Thus two distinct proposal payloads already suffice to determine the optimum
in this class; any larger finite number gives the same answer. A literal
finite joint sort retaining `ℓ` distinct protected learner identifiers must
also retain those identifiers, so it needs at least `max(2, ℓ)` elements.
The theorem also allows comparison with a two-element type using a nonempty
representative protected list, because every learner has the same quorum
system and the optimum is independent of the number of protected names.
[Infinite optimum and exact finite comparison](../ModalDistribution/LowerBound/ConstantTotal/InfinitePayloadDepthClassification.lean)

The equality is not a license to delete arbitrary learner constraints. Its
hypotheses say that every learner on both types uses precisely `L`, and every
pair is correlated. The separate joint-sort restriction example changes these
semantics and has exact values two and three.
[Restriction counterexample](../ModalDistribution/LowerBound/ConstantTotal/PayloadDomainRestrictionExact.lean)

## Finite input and effective payloads

The compiler uses:

- a complete participant list with decidable participant equality;
- a finite quorum basis for `L`, supplied as lists of participant identifiers;
- the finite protected learner list and one member used as an anchor;
- an effective payload enumeration and decidable equality;
- a function selecting a payload outside any supplied finite list.

For `Nat`, the last operation is implemented by
`RichSeedFamilyFast.Executable.natFresh`: one plus the maximum of the supplied
list. For another infinite effectively enumerated type, enumerate values until
one differs from every listed value. Finiteness of the list and infinitude of
the enumeration's range prove termination. `FreshSupply` records the operation
and its absence property; it does not assume that the complete payload type
has a finite enumeration.
[Fresh-value input and natural-number implementation](../ModalDistribution/LowerBound/ConstantTotal/RichSeedFamilyExecutable.lean)

No infinite learner-row table is required for this subclass. Every actual
correlation row is the full learner set. For an arbitrary history, the
environment is determined by its sequential participants: every pair of
quorums must have a sequential common member. The executable
`ConstantTotalEnvironmentCertificate.data participants bases` computes the
complete list of admitted profiles. `data_spec` proves equality with the
original full `Environment` for arbitrary payload types and arbitrary budgets;
the list has at most `2^n` entries. In particular, the procedure does not check
only the protected learners and silently drop the other learners' constraints.
[Complete environment evaluator](../ModalDistribution/LowerBound/ConstantTotal/ConstantTotalEnvironmentCertificate.lean)

The full environment equality is proved even when the budget function is
supplied semantically. The generated permission evaluator never evaluates that
function because the constant-total environment is independent of it.

## Selecting the protocol

The topology tests select the following rules.

| First successful condition | Slow optimum | Rules |
|---|---:|---|
| Hub condition | 2 | `HubFast.protocol` with the identified compulsory sequential participant |
| Exactly two participants, every quorum is both | 2 | `PairToken.Fast.protocol` |
| Every three quorums have at least two common participants | 3 | `RichSeedFamilyFast.compiledProtocol` |
| None of the above | 4 | The empty-seed echo/ready construction |

`ConstantTotalOptimalProtocol.synthesize_optimal_protocol` unifies all four
rows. It returns one protocol and a `Guarantees` record with protected
correctness, hiding completion, all five fast guarantees, the exact original
environment, original `ThyLive`, all slow targets within the computed optimum
and all-live fast targets at depth three. Its second conclusion proves
minimality against every original protected correct hiding-completable
protocol. Thus protocol selection and the matching lower bound are proved
together, including the depth-four branch.
[Unified optimal-protocol compiler](../ModalDistribution/LowerBound/ConstantTotal/ConstantTotalOptimalProtocol.lean)

The main executable entry point is
`ConstantTotalRuleCompiler.compile participants allP learners anchor bases supply`.
It returns the optimum `depth`, the selected `branch` and a terminating
`checkHistory` function. Its hub and pair witnesses are found by finite search;
the other branches use the computed triple-intersection test.
`ConstantTotalRuleCompiler.compile_spec` proves, for the deterministic
`selectedProtocol`, all original guarantees, exact equality of the returned
history checker with its execution predicate, and the optimum's lower bound.
Every part of this endpoint refers to the same selected protocol.
[Executable selector](../ModalDistribution/LowerBound/ConstantTotal/ConstantTotalRuleCompiler.lean)
· [Complete deterministic compiler specification](../ModalDistribution/LowerBound/ConstantTotal/ConstantTotalSelectedProtocol.lean)

The hub protocol works for arbitrary payload types. Its exact original
environment is identified by `HubFast.standard_environment_eq_budget`, and its
target witnesses cover every designated deliverer, including the hub itself.
`HubFast.fast_three` gives an all-live fast delivery of depth three on that same
protocol.
[Hub protocol and exact environment](../ModalDistribution/LowerBound/TopologyOptimum/HubFastStar.lean)
· [Hub fast witness](../ModalDistribution/LowerBound/ConstantTotal/HubFastDepthThree.lean)

The two-participant protocol keeps the original token-compatibility rule.
`PairToken.Fast.realizableOn_budget` supplies the protected depth-two upper
bound with no finite value cover. `PairToken.Fast.fast_three` gives the actual
same-protocol all-live fast witness. Its executable history check quantifies
only over event arguments written in the queried finite history.
[Arbitrary-payload pair branch](../ModalDistribution/LowerBound/ConstantTotal/PairTokenFastCountable.lean)

The depth-three branch is described below. The depth-four branch has no early
seed permissions: its slow good case is proposal, public echo, ready
attestation, slow delivery. Completion schedules the finite set of payloads
already written in the old history, together with protected learner names.
`EmptySeedFast.contracts`, `within_four` and `fast_three` prove the original
contracts, the all-target slow bound four and the actual all-live fast bound
three on that same defined protocol. It needs no fresh-value operation.
`EmptySeedFast.Executable.protocol_check_spec` directly identifies its Boolean
history evaluator with the protocol's executions.
[Empty-seed depth-four protocol](../ModalDistribution/LowerBound/ConstantTotal/EmptySeedFastProtocol.lean)
· [Empty-seed executable rules](../ModalDistribution/LowerBound/ConstantTotal/EmptySeedFastExecutable.lean)

## The depth-three protocol

### A finite list of templates, all payloads

`RichSeedTemplateEnumeration.enumerate` computes a finite list of templates.
Each template records a protected learner `a`, an entire quorum `Q`, a
designated deliverer `q ∈ Q`, and a chosen proposer `p ∈ Q` with `p ≠ q`.
The enumeration includes every quorum superset allowed by the supplied basis
and every eligible designated deliverer. It enumerates target keys once with
a placeholder payload and discards that payload when making the templates.
The result has no selected payload alphabet.

For every payload `v`, the template supplies this exact honest prefix:

1. At depth one, each participant in `Q \ {q}` emits an initial tuple. The
   proposer emits `propose[v]`; each other participant emits `vote 0[v]`.
2. At depth two, every participant in `Q` emits `vote 1[v]`, observing the
   **entire** initial layer.
3. At depth three, `q` emits `deliverSlow[a,v]`, observing both earlier layers.

The designated deliverer has no initial tuple. Its depth-two attestation and
depth-three delivery both observe the proposal, so the original
`AfterProposal` condition holds. The prefix has exactly one proposal, uses
only the target quorum and has an honest delivery cone.
`RichSeedTemplateEnumeration.coverage` proves that every original protected
target has such a template for its actual payload.
[Template enumeration and coverage](../ModalDistribution/LowerBound/ConstantTotal/RichSeedTemplateEnumeration.lean)
· [Literal prefix construction](../ModalDistribution/LowerBound/ConstantTotal/DoubleTripleSeedConstruction.lean)

The protocol permits every tuple belonging to one of these histories, for
every payload. This infinite family is a single fixed permission predicate;
it is not a separate protocol chosen after the target or payload is known.

### The infinite safety test is a finite computation

For a finite observed history `H`, let `args(H)` list all arguments of its
actual event tuples, including learner identifiers. To decide whether payload
`v` is safe against every candidate seed, choose
`z ∉ {v} ∪ args(H)` and test only candidate payloads in

\[
\{v,z\}\cup\operatorname{args}(H).
\]

For each template and each tested payload `u`, accept when `u = v` or when
grafting that candidate history onto `H` violates the original environment.
`RichSeedFamilySafety.safeCheck_spec` proves this test exactly equivalent to
the infinite semantic safety guard.

Every candidate tuple writes its own payload as an event argument. If `u` is
absent from `args(H)`, that candidate history and `H` have no tuple in common.
Hereditary closure then excludes every causal relation between their tuples.
Sequentiality of their union depends only on which participants author tuples
in both histories. A template's candidate author set is independent of its
payload. Consequently every absent payload induces the same graft sequential
profile and the same environment answer. One unused value tests all of them.
[Exact finite safety evaluator](../ModalDistribution/LowerBound/ConstantTotal/RichSeedFamilySafety.lean)

Actual seed membership is also decidable without enumerating all payloads.
For a queried tuple, test each template using each argument of that tuple as
the candidate payload. A permitted seed tuple supplies its own payload among
those arguments. `memberCheck_spec` proves exactness.

### Why completion still works

For one finite execution `M`, form the finite pool

\[
S=\text{protected learner names}\cup\operatorname{args}(M).
\]

Choose a dummy payload `z ∉ S` and form the finite union `F` of template
histories with payloads from `S ∪ {z}`. This history still uses the original
ambient type. The fixed global rules and the finite-seed rules agree on `M`:
seed membership agrees on its actual tuples, safety agrees at every public
echo, and every nonempty eligible slice has `seedDepth = 3` and `freshTag = 2`.

Invoke finite-pool completion on `F`, scheduling values only from `S`. Deep
null seals at the live participants exclude new early seed tuples at those
participants. Every later public-echo payload comes from an actual proper
proposal; ready, slow and fast certificates inherit such a payload. Learner
arguments come from the finite protected list. Thus every argument of the
completed history remains in `S`, and the dummy remains unused. The same finite
slice equivalence consequently translates the entire completed history back
to the fixed infinite-family rules.

`RichSeedFamilyFast.complete` proves ordinary completion by this argument;
`complete_hidden` proves hiding completion with the original visibility
condition. The argument preserves all old tuples literally and does not
rename, restrict or identify learners or payloads.
[Exact finite-slice equivalence](../ModalDistribution/LowerBound/ConstantTotal/RichSeedFiniteSlices.lean)
· [Argument-support preservation](../ModalDistribution/LowerBound/SeedCompiler/SeedReadyFastProtocol.lean)
· [Global protocol and completion](../ModalDistribution/LowerBound/ConstantTotal/RichSeedFamilyProtocol.lean)

### Exact guarantees and fast path

`RichSeedFamilyFast.compile_fast` returns one protocol with:

- `Local.CorrectOn` for precisely the supplied protected learner predicate;
- ordinary completion and hiding completion;
- exact equality with the original `Environment B (T L) κTop 0`;
- the original `ThyLive` for every fair execution;
- all five original `FastGuarantees`;
- every original protected slow target within depth three;
- for every protected learner, payload, proposer and designated receiver, an
  all-live, one-proposal fast execution with honest fast-delivery cone of depth
  exactly three.

The concrete returned protocol is `compiledProtocol`.
`compiledProtocol_guarantees` and `compiledProtocol_fast_three` state the
contracts for that same named protocol. When the depth-two boundary is false,
the classification gives the matching lower bound three.
[Complete compiler endpoint](../ModalDistribution/LowerBound/ConstantTotal/RichSeedFamilyCompiler.lean)
· [Same-protocol fast witness](../ModalDistribution/LowerBound/ConstantTotal/RichSeedFamilyFastWitness.lean)

## Runnable rule evaluation

The depth-three branch exposes three terminating operations:

| API in `RichSeedFamilyFast.Executable` | Result |
|---|---|
| `stepCheck` | Whether one specified local tuple is permitted |
| `rulesCheck` | Whether every non-null tuple of a supplied hereditary history is permitted |
| `perform` | Append a specified non-null event if permitted; otherwise return `none` |

`stepCheck_spec`, `rulesCheck_spec` and `perform_spec` identify these operations
with the global semantic `Step` and `Rules` predicates. `Rules` is literally
the compiled protocol's execution predicate. The tests use finite templates,
the complete environment certificate, finite participant and protected learner
lists, the quorum basis and the fresh-value operation. They do not quantify
computationally over all values. The public-echo consistency check inspects
only arguments of actual predecessor tuples.
[Executable local rules](../ModalDistribution/LowerBound/ConstantTotal/RichSeedFamilyExecutable.lean)

The direct finite-input wrapper is
`RichSeedCompiledExecutable.rulesCheck participants bases learners anchor supply H`.
It computes the templates and complete environment certificate itself.
`protocol_check_spec` proves that its result is true exactly for the named
`compiledProtocol`'s executions. The accompanying `perform` operation has the
same finite input and an exact local-permission specification.
[Direct compiled-protocol evaluator](../ModalDistribution/LowerBound/ConstantTotal/RichSeedCompiledExecutable.lean)

For natural numbers or another effectively enumerable payload type, enumerate
finite recursive history syntax, decide hereditary well-formedness, and filter
with `rulesCheck`. Every actual finite permitted history is eventually listed.
This has the operational meaning of “runnable” used in
[effective-topology-depth.md](effective-topology-depth.md). It does not claim
that the complete output list is finite or that runtime histories have a fixed
size bound.

A fresh-value operation alone does not imply that all actual values are
enumerable. In particular, the semantic protocol theorems can be instantiated
on uncountable types, while an actual-history enumerator is impossible there
because every payload has a permitted singleton free proposal. The runnable
claim explicitly requires the effective countable payload presentation above.
[Checked enumeration obstruction](../ModalDistribution/LowerBound/ConstantTotal/PayloadEnumerationObstruction.lean)

## Verification and remaining scope

```sh
lake build
lake exe axiom-audit
lake env lean --run scripts/rich-seed-nat-demo.lean 123456789012345678901234567890
lake env lean --run scripts/constant-total-compiler-demo.lean 123456789012345678901234567890
```

The runnable natural-number example computes a four-of-five quorum instance.
It reports optimum three, 25 payload-independent templates and 16 admitted
sequential profiles, then accepts the supplied proposal, a slow prefix at
depth three and a fast prefix at depth three. The payload is a command-line
natural number; the topology tables and template list do not depend on its
size or on a finite payload alphabet.
[Executable example](../scripts/rich-seed-nat-demo.lean) ·
[expected output](verification-rich-seed-demo.txt)

The all-branches example invokes the actual executable selector for a star,
the two-participant quorum, the three-participant principal quorum `{0,1}`,
four-of-five quorums and two-of-three quorums. It reports depths `2, 2, 3, 3, 4`
and checks a free proposal, an optimal slow prefix and a depth-three fast
prefix in each selected protocol.
[Executable compiler example](../scripts/constant-total-compiler-demo.lean)

Expected output of the all-branches example:
[verification-compiler-demo.txt](verification-compiler-demo.txt).
`lake exe axiom-audit` checks that every declaration in the library depends
only on `propext`, `Classical.choice` and `Quot.sound`, which catches `sorry`
and custom axioms.

These theorems cover a single common quorum system and constant **total**
correlation. For finite values, changing exposure rows have their own exact
optimizer ([changing-exposure-depth.md](changing-exposure-depth.md)). Open:
an optimal compiler for infinite payloads with changing exposure rows, or with
an arbitrary constant relation and different learner classes and quorum
systems, and a learner-preserving infinite-payload cutoff for general changing
exposure.
