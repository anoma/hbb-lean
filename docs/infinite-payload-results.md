# Infinite payloads: exact obstructions, coherent seeds and executable guards

## Scope of the result

The following statements are proved in this update:

1. Replacing the joint learner/payload sort by an arbitrarily large finite
   subset can change the optimum. The counterexample has three participants,
   one protected learner, zero budgets and constant total correlation. Both
   instances satisfy the original stability assumption and have a nonempty
   standard environment.
2. An enumerator of every permitted finite history implies a countable
   enumeration of payloads. Consequently no protocol with the repository's
   free-proposal requirement has such an enumerator for every infinite type.
   An explicit diagonal argument uses payload type `(Nat × Nat) → Bool`.
3. A cloneable unary prototype pair supplies a single coherent countable
   family of actual seed histories for any injective payload sequence. The
   copies chosen for an earlier finite prefix are retained literally when
   the prefix is extended.
4. For the canonical rich depth-three seed family with constant total
   correlation, exact membership and safety against every payload have
   terminating Boolean evaluators. Finite slices preserve both predicates
   on their supported histories and use the same late tag and depth bound.
5. For one quorum system used by every learner and constant total correlation,
   the exact optimum for natural-number payloads equals the optimum for every
   finite type with at least two values. The depth-three compiler is assembled:
   one runnable protocol serves every payload with the original correctness,
   hiding, network and fast guarantees, including an all-live fast delivery at
   depth three. The complete class uses the checked two/three/four criterion.

[Constant-total compiler, exact finite comparison and runnable example](countable-constant-total-compiler.md)

These statements do **not** establish a payload-only finite-alphabet theorem
that retains the original learner universe and environment. They also do
**not** establish the general optimal compiler for effectively encoded
countable payloads. The executable continuation guard and full compiler
assembly remain outstanding for general changing exposure rows.

## 1. A checked counterexample to restricting the joint sort

Fix a natural number `m`. Write `h = m + 2` and take:

- participants `P = {0,1,2}`;
- ambient learner/payload type `V = Nat`;
- protected learner list `[0]`;
- budget `B(a) = 0` for every learner;
- correlation `κ(p,E,a,b) = true` for every observer, exposure profile and
  pair of learners;
- minimal quorum `{0}` for learner `h`;
- minimal quorum `{0,1}` for every learner other than `h`.

The input is a finite program with one exceptional learner identifier. It
is constant correlation, hence exposure-based. It is not a literal finite
truth table over the infinite joint sort.

### Original instance: exact optimum two

Every quorum includes participant `0`. Applying the standard environment's
quorum-intersection condition to learner `h` twice and quorum `{0}` forces
`0` to be sequential. Conversely, a sequential `0` witnesses every required
quorum intersection, at the final history and every strict causal past.
The correlation is constant, so all row depths are zero and its coherence
conditions hold. Thus the exact standard environment is the set of models
on the specified topology and correlation in which `0` is sequential.

The existing hub protocol therefore works without any finite-payload
hypothesis. For deliverer `q ≠ 0`, participant `0` proposes `v` and `q`
observes that proposal before delivering. For deliverer `q = 0`, a distinct
participant in the target quorum proposes and `0` observes it before
endorsing and delivering. These runs have depth two and satisfy
`AfterProposal`; fair completion preserves the chosen proposal and delivery.

`extended_compiler` preserves `Local.CorrectOn`, hiding completion, all five
`FastGuarantees`, the original environment and original `ThyLive`.
`extended_lower` applies the universal `AfterProposal` lower bound. Hence
`D* = 2` on the original `Nat` instance. `extended_stable` and
`extended_nonempty` prove the required input hypotheses.
[Checked original instance](../ModalDistribution/LowerBound/PayloadDomainRestriction.lean)

### Finite restriction: exact optimum three

Restrict the **joint** sort along `Fin(h).val : Fin(h) → Nat`. The exceptional
learner `h` is absent. Every retained learner has minimal quorum `{0,1}`.
The protected learner `0` and at least two payloads remain.

The standard environment now permits any history with either participant
`0` or participant `1` sequential. Consider protected learner `0`, payload
`v`, quorum `{0,1,2}` and deliverer `2`. In a proposed depth-two witness,
let `p` be the unique proposal's author. Choose
`r ∈ {0,1} \ {p}`. The singleton sequential profile `{r}` suffices for the
standard environment, while `r` is neither the proposer nor the deliverer.
The checked quorum obstruction gives delivery depth at least three.
It retains arbitrary initial auxiliary tuples and uses only correctness for
the protected learner; it does not assume every learner is protected.

`principal_lower` proves the lower bound for an arbitrary value type with
two distinct values. `restricted_topology` proves literal equality of the
restricted topology with the principal-quorum topology. Finally,
`restriction_gap m` states the depth-two feasibility difference for every
`m`. `principal_stable` and `principal_nonempty` verify the retained input.
[Checked restriction gap](../ModalDistribution/LowerBound/PayloadDomainRestriction.lean)

Every three retained quorums intersect at participants `0` and `1`. The
new constant-total classification therefore supplies the matching depth-three
protocol. `restricted_three` proves this upper bound, and `restriction_exact`
states both exact endpoints together: the infinite original instance has
optimum two and its finite joint-sort restriction has optimum three, for
every `m`.
[Checked exact restriction values](../ModalDistribution/LowerBound/PayloadDomainRestrictionExact.lean)

Since `m` is arbitrary, the retained finite sort can exceed any proposed
cardinality threshold depending only on `n`, `ℓ` and `d`. What fails is the
operation that deletes learner identifiers together with payload values.
The theorem does not contradict `SelectedPayloadCutoff.iff_full`, which
retains every learner, every free proposal and the complete environment.

A valid payload reduction must explicitly retain the original learner
semantics. Including the exceptional learner in the finite description
removes this particular counterexample; increasing the number of retained
payloads without that requirement does not.

## 2. Finite data that an infinite-payload compiler must preserve

With `n` finite participants, the original stability assumption makes
standard-environment validity depend only on the final sequential profile.
The existing theorem `ExposureProfileEnvironment.finite_environment_spec`
computes this table when the joint value/learner sort is finite.
For an infinite sort, a finite input interface can supply:

1. The participant list, finite protected learner list, protected quorum
   bases and protected budgets.
2. A Boolean table `admitted : 2^P → Bool`, together with its proved
   equivalence to the **original full** environment on histories with that
   sequential profile. There are at most `2^n` entries.
3. The protected learners' full correlation rows at each observer and
   sequential profile, and the equality/incidence information used by the
   recovery rules. The range has at most `n 2^n ℓ` indexed rows before
   deduplication. A row may have infinitely many learner members. An
   implementation needs a decidable identifier for row equality and an
   effective membership test wherever the rules use membership.
4. An effective payload encoding with decidable equality and effective
   access to fresh values, for a compiler based on finite-string histories.

Items 2 and 3 have different roles. Item 2 must reflect constraints imposed
by **all** learners, including unprotected learners. Item 3 must use the
actual full row sets; intersecting rows with the protected learner list can
identify two distinct rows and change recovery labels.

The row-range bound and supported-row code are already proved in
`FiniteExposureRows.rows_complete` and `exposureCode_supported`. Their
logical constructor `Code.ofList` uses equality of full sets and is
noncomputable. Merely listing finitely many set-valued rows does not supply
a decision procedure for equality of those sets.
[Full-row code](../ModalDistribution/LowerBound/FiniteExposureRowCode.lean)
· [Environment reduction](../ModalDistribution/LowerBound/ExposureProfileEnvironment.lean)

The new `FiniteEnvironmentCertificate.Data.check` is executable from item 2.
`check_spec` proves that it decides the original `Environment` on arbitrary
payload types with decidable equality, under the supplied full-profile
specification and original stability assumption. `ofInstance_spec` and
`ofInstance_length` prove existence of such a list with at most `2^n` rows.
The `ofInstance` constructor is explicitly noncomputable when its semantic
inputs provide no effective environment test.
[Checked infinite-type environment evaluator](../ModalDistribution/LowerBound/FiniteEnvironmentCertificate.lean)

This is a sufficient description of the information needed by the proposed
family compiler architecture, not a theorem that its remaining compiler
obligations have been discharged. In particular, if the original rule is
provided only as a terminating program over infinitely many learner names,
this update does not claim a procedure that derives the full admitted-profile
table or decides equality of its infinite row sets.

## 3. An enumeration obstruction for arbitrary infinite types

`PayloadEnumerationObstruction.HistoriesListable` is deliberately weaker
than computational enumerability. It asks only for a sequence of finite
lists whose union includes every permitted finite history on a fixed
topology and correlation. The sequence need not be computable and may list
additional histories.

For any protocol, locality admits the empty history. Free proposals then
admit, for every payload `v`, the singleton history consisting of one
proposal `[v]` by a fixed participant with empty causal past. If the permitted
histories have a countable finite-list cover, list all event arguments of
all histories in its nth list. Every `v` occurs in one of those finite lists.
This proves `values_listable`.

To obtain an explicit impossible payload type, let

\[
V=(\mathbb N\times\mathbb N)\to\{\mathsf{false},\mathsf{true}\}.
\]

Suppose `rows : Nat → List V` covers `V`. Define `f(n,j)` to be the negation
of `rows(n)[j](n,j)` when the jth entry exists, and `false` otherwise. If
`f = rows(n)[j]`, evaluation at `(n,j)` gives `f(n,j) = not f(n,j)`, a
contradiction. This is the complete checked diagonal proof
`bool_functions_not_listable`. The theorem `no_enumerable_protocol` combines
it with `values_listable`.
[Checked enumeration obstruction](../ModalDistribution/LowerBound/PayloadEnumerationObstruction.lean)

The obstruction concerns enumeration of actual histories carrying actual
payload values. Enumerating schemas with an uninterpreted payload parameter
would be a different meaning of “runnable.” The obstruction does not apply
to `Nat`, finite byte strings or other effectively encoded countable payload
types. For those types the substantive optimal-compiler question remains.

## 4. One coherent family for countably many payloads

The previous `FiniteUnaryCopies.fresh_clone` theorem adds a clone for any
new payload to a previously chosen finite list of clones. It preserves the
literal common tuples, common raw predecessor lists and common auxiliary
labels, and makes each required private identity distinct from those of the
previous clones.

The new `CountableUnaryCopies.countable_family` theorem turns this finite
extension property into one countable family. Its recursion constructs
prefixes `A_0 ⊆ A_1 ⊆ ...`. Prefix `A_k` has one clone for every payload
index below `k`; extending a prefix prepends one new clone and retains all
old records literally. Any two chosen clones occur together in a sufficiently
large prefix, where their required pair relation is known.

`CountableUnaryCopies.unary_family` instantiates this argument with
`fresh_clone`. Given an injective sequence `payload : Nat → V`, it returns
`copies : Nat → Clone source target sourceValue` satisfying

\[
\operatorname{value}(\operatorname{copies}(i))=\operatorname{payload}(i),
\]

and

\[
i\ne j\implies
\operatorname{PairPattern}(\operatorname{copies}(i),\operatorname{copies}(j)).
\]

There is no `values : List V` covering the ambient sort in this theorem.
If the payload sequence also covers `V`, every payload has a copy. The
construction uses classical choice and is explicitly an existence theorem.
It does not by itself give an executable seed-membership test, an executable
continuation guard, completion, or a runnable optimal protocol.
[Checked countable family](../ModalDistribution/LowerBound/CountableUnaryCopies.lean)

## 5. Exact remaining compiler obligations

For general changing exposure rows, the following work remains after these
results:

- Construct an effectively indexed infinite family with a decidable test
  for membership of an actual finite tuple.
- Replace the existing continuation kernel's finite ambient-value and
  initial-proposal lists by a finite evaluator that is exact for the family.
- Prove the guard's ordinary-extension, normalized-cascade and happy-start
  laws against the original full environment.
- Assemble family completion, hiding completion, the original `ThyLive`,
  all fast contracts, the depth-three all-live fast witness, and all optimal
  slow targets into one protocol.
- Prove equality with a finite **payload-only** calculation that explicitly
  retains the learner and environment data above.

A possible route to the second obligation is to test a continuation against
one finite opposing seed at a time. Project the query history onto that seed
by retaining its exact tuples and replacing other labels by null. The
projection has a finite anchor list even when the complete seed family is
infinite. Pairwise acceptance suggests taking the conjunction of these
single-opponent kernels. Turning that infinite conjunction into a proved
finite computation is still required; the route is not asserted as a theorem.

## 6. Executable guards for the infinite canonical rich family

The exact finite-evaluation equivalence is now proved for constant total
correlation. This result keeps the ambient learner and payload sort unchanged.
It does not require that sort to be finite.

A template records a finite participant list, a proposer, a deliverer in that
list, and a protected learner. For each payload `v`, its canonical history is
the rich three-layer history from `DoubleTripleSeedConstruction`. Let `F∞`
permit the tuples belonging to any history obtained from a listed template
and any payload. For a finite query history `H`, let `args(H)` be the list of
all arguments of its actual event tuples, including learner arguments.

Given a queried payload `v` and a value `z` with

\[
z\notin\operatorname{args}(H),\qquad z\ne v,
\]

the infinite-family safety guard is equivalent to testing the finitely many
candidate histories whose payload is in

\[
\{v,z\}\cup\operatorname{args}(H).
\]

The tests use the exact original `Environment`, evaluated by
`FiniteEnvironmentCertificate.Data.check`. Each tested candidate either has
the queried payload or its graft with `H` must fail that environment. The
`RichSeedFamilySafety.safeCheck_spec` theorem proves this Boolean evaluator
equivalent to `SeedFamilySafety.Safe` for `F∞`. For natural-number payloads,
`NatPayload.check` computes a fresh value as one plus the maximum of `v` and
`args(H)`; `NatPayload.check_spec` proves its correctness. The tested payload
list has exactly `args(H).length + 2` entries before removing duplicates.

The proof uses exact tuple membership. Every tuple of a canonical candidate
history records its payload as an event argument. A candidate with payload
absent from `args(H)` therefore has no tuple in common with `H`. Because both
histories are hereditary, no tuple from either history is causally before a
tuple from the other. The union is sequential at a participant precisely when
`H` is sequential there and that participant does not author tuples in both
histories. The author set of a canonical candidate depends on its template,
not its payload. Thus all absent payloads induce the same graft sequential
profile, and the full environment certificate gives them the same admissibility
answer. One unused payload tests all of them.

Actual membership in `F∞` is also decidable. `memberCheck` tests each listed
template at each argument of the queried tuple; `memberCheck_spec` proves
that this finite test is exact. The payload-marking property ensures that a
tuple permitted by the family supplies its own payload among those arguments.

These results remove the infinite-membership and infinite-safety-quantifier
obstacles for this particular canonical family. The completed protocol
assembly is described below; the results do not prove a general
changing-exposure payload cutoff.
[Checked infinite-family guard evaluator](../ModalDistribution/LowerBound/RichSeedFamilySafety.lean)

`RichSeedFiniteSlices.finiteHistory` forms the union of the candidate histories
for the finite template list and a selected finite payload list, using the
original ambient type. `member_iff` proves exact agreement with infinite-family
seed membership when the queried tuple's arguments belong to that list.
`safe_iff_finiteHistory` proves exact agreement of the finite and infinite
safety guards when the list covers the query-history arguments, the queried
payload and one unused payload. For nonempty lists of eligible templates and
payloads, `depth_eq_three` and `tag_eq_two` prove that every such slice has
`seedDepth = 3` and `freshTag = 2`. `shaped`, `clean` and `unary` supply the
remaining literal-seed hypotheses used by the finite compiler. These slice
theorems do not delete or rename any learner.
[Checked finite-slice transfer](../ModalDistribution/LowerBound/RichSeedFiniteSlices.lean)

## 7. The assembled constant-total compiler

The finite-slice transfer is now used by `RichSeedFamilyFast.protocol` for
ordinary and hiding completion. Its finite completion pool is the protected
learner list together with all actual old event arguments. A dummy value is
added only to the finite seed family. Deep null seals exclude new seed tuples
at live authors, and late-action provenance keeps every new event argument
in the original pool. Consequently the dummy remains unused and the same
finite-slice equivalence applies to the completed history.

`RichSeedFamilyFast.compiledProtocol` computes its finite template list from
the original participant, protected learner and quorum data.
`compile_fast` proves `Local.CorrectOn`, hiding completion, all five fast
guarantees, the exact original environment, original `ThyLive`, every original
slow target within three, and an all-live fast delivery of depth three on that
same protocol for every payload. `RichSeedFamilyFast.Executable.rulesCheck_spec`
provides exact terminating permission evaluation, using `natFresh` for natural
numbers or a supplied effective fresh operation for another infinite type.
[Compiler endpoint](../ModalDistribution/LowerBound/RichSeedFamilyCompiler.lean)
· [Executable rules](../ModalDistribution/LowerBound/RichSeedFamilyExecutable.lean)
· [Direct finite-input evaluator](../ModalDistribution/LowerBound/RichSeedCompiledExecutable.lean)

`InfinitePayloadDepthClassification.depthCheck_optimum_budget` gives the
exact two/three/four value for one common quorum system and constant total
correlation. `finite_payload_equality` proves equality with every finite
payload type having at least two values and nonempty protected targets;
`nat_optimum` is the concrete infinite-payload specialization.
The original ambient type is retained by the protocol construction. If a
literal finite joint sort must retain `ℓ` distinct protected learner names,
it needs at least `max(2, ℓ)` elements; the two-payload threshold does not
remove those learner identifiers.
[Checked optimum and finite-type equality](../ModalDistribution/LowerBound/InfinitePayloadDepthClassification.lean)

`ConstantTotalOptimalProtocol.synthesize_optimal_protocol` unifies the hub,
two-participant, rich depth-three and empty-seed depth-four branches. It returns
one protocol with all original guarantees, every slow target within the
computed optimum, every all-live fast target at depth three, and a matching
lower bound against all protocols in the original comparison class.
[Unified optimal-protocol compiler](../ModalDistribution/LowerBound/ConstantTotalOptimalProtocol.lean)

The executable `ConstantTotalRuleCompiler.compile` returns the optimum depth,
the deterministically selected branch and its exact Boolean history checker.
`compile_spec` proves that this actual output describes one protocol with all
the stated guarantees and the matching lower bound.
[Executable compiler and deterministic specification](../ModalDistribution/LowerBound/ConstantTotalSelectedProtocol.lean)

For effective countable payload encodings, finite recursive history syntax
can be enumerated and filtered with the exact Boolean permission test. For
uncountable actual payload types, the obstruction in section 3 still applies:
a fresh-value operation is insufficient to make all values enumerable.

## Verification

```sh
lake build ModalDistribution.LowerBound.PayloadEnumerationObstruction
lake build ModalDistribution.LowerBound.CountableUnaryCopies
lake build ModalDistribution.LowerBound.PayloadDomainRestriction
lake build ModalDistribution.LowerBound.PayloadDomainRestrictionExact
lake build ModalDistribution.LowerBound.FiniteEnvironmentCertificate
lake build ModalDistribution.LowerBound.RichSeedFamilySafety
lake build ModalDistribution.LowerBound.RichSeedFiniteSlices
lake build ModalDistribution.LowerBound.RichSeedTemplateEnumeration
lake build ModalDistribution.LowerBound.RichSeedFamilyCompiler
lake build ModalDistribution.LowerBound.RichSeedFamilyExecutable
lake build ModalDistribution.LowerBound.RichSeedCompiledExecutable
lake build ModalDistribution.LowerBound.InfinitePayloadDepthClassification
lake build ModalDistribution.LowerBound.ConstantTotalOptimalProtocol
lake build ModalDistribution.LowerBound.ConstantTotalSelectedProtocol
```

These modules have `#print axioms` guards. Their principal theorems
use only `propext`, `Classical.choice` and `Quot.sound`; the diagonal
non-listability theorem uses only `propext`.
