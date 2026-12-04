# Exact synthesis when admitted exposure rows are fixed

**Current result: update 07.** The exact optimizer now covers every finite
exposure table and finite value type, with changing rows, individual budgets,
original correctness/hiding/network guarantees and all fast contracts.
Exposure-only binary/infinite-value sufficiency remains open. The earlier
status statements below are historical.
[Current formula, compiler and scope](changing-exposure-depth.md)

**Later result, update 06:** exact synthesis now needs fixed rows only on the
protected scope and its related rows. Unrelated unprotected rows may change.
[Latest scope and checked compiler](protected-exposure-depth.md)

Update 05. The questions are stated in
[`exposure-depth-questions.md`](exposure-depth-questions.md).

## Result

The original best worst-target depth is computable for every finite exposure
instance whose correlation relation is fixed on its admitted histories.
A terminating finite check recognizes this condition. Every instance with
zero budgets passes; positive advertised budgets can pass as well. The
correlation table can differ on histories excluded by the original environment.
It need not be total, and learners can have empty correlation rows.
[Scope check](../ModalDistribution/LowerBound/SeedClassFixedRowsCheck.lean) ·
[Zero-budget row theorem](../ModalDistribution/LowerBound/ZeroBudgetExposureRows.lean)

The algorithm returns one executable protocol that attains the original
optimum for every target of the chosen protected learner list. The same
protocol has `Local.CorrectOn`, hiding completion, the exact original
environment and individual budgets, the original `ThyLive`, and HBB4CLocal's
`FastGuarantees`. It also has an honest all-live fast witness at depth three,
with one actual proposal and specified proposal and delivery authors.
The headline declarations are `StaticExposureSynthesis.checked_rows` and
`StaticExposureSynthesis.zero_budget`.
[Complete endpoint](../ModalDistribution/LowerBound/StaticExposureSynthesis.lean)

If a protected target exists, the answer is 2, 3 or 4. If no protected target
exists, the answer is 0. Minimality is against every correct original protocol
with hiding completion, including competitors without fast guarantees.
[Successful search and minimality](../ModalDistribution/LowerBound/SeedClassOptimumBounds.lean)

| Follow-up question | Status after this update |
|---|---|
| Compute the optimum on every finite exposure table | Solved for tables passing the fixed-admitted-row check, including every zero-budget instance. Changing admitted rows remain unresolved. |
| Mechanically build an optimal runnable protocol | Solved on that same finite-value class, retaining the original environment, protected objective and fast path. |
| Compute or optimally compile arbitrary delivery-invariant programs | Impossible uniformly, by the checked reduction in update 03. Both branches of that reduction are delivery-invariant. |
| Reduce the exposure optimum to two payload values, including infinitely many values | Unresolved. No exposure-only binary reduction or counterexample is claimed. |

The delivery-invariant negative result and its separate payload counterexample
are unchanged. The counterexample is not exposure-based.
[Delivery-invariant results](delivery-invariant-depth.md)

## Exact scope and conventions

Inputs are finite nonempty participant and value/learner types with covering
lists and decidable equality, a finite protected learner list, exact finite
quorum bases, a Boolean exposure table, and the individual budget function.
The original stability promise and a nonempty original environment are
assumptions. The new check decides fixed admitted rows under those promises;
it does not decide the stability promise itself.
[Finite table semantics](../ModalDistribution/LowerBound/ExposureProfileEnvironment.lean) ·
[Checked endpoint assumptions](../ModalDistribution/LowerBound/StaticExposureSynthesis.lean)

Targets and scoring are unchanged. A target specifies a protected learner,
payload, entire quorum and designated member, and the quorum has another
member. One protocol must provide an existential fair good run for every
target, with exactly that quorum live, exactly one proposal world, and an
honest quorum-only slow-delivery cone satisfying `AfterProposal`.
Quorum supersets and every designated deliverer are included. Agreement is
global; Happy Termination and Cascade Termination are required for the
protected list. `SeedProtectedOptimum.realizableOn_iff_original` identifies
this objective with the earlier all-learners objective when all learners are
protected.
[Objective](topology-depth.md) ·
[Protected objective and equivalence](../ModalDistribution/LowerBound/SeedProtectedOptimum.lean)

The separate fast witness uses value-independent initial startup announcements.
Those announcements need not follow the proposal. Consequently the fast
witness does not assert the slow target's `AfterProposal` property. The
optimizer's scored slow witnesses retain that property without alteration.
[Fast witness](../ModalDistribution/LowerBound/SeedClassFastWitness.lean)

## A finite check for the admitted-row condition

Let `R` be the table's relation at the empty history, evaluated at a selected
observer. Empty histories have every participant sequential. Enumerate the
finite sequentiality profiles and retain exactly those admitted by the
original environment evaluator. For each retained profile, every observer
and every ordered pair of learners, compare the table entry with `R`.

`SeedClassFixedRowsCheck.check_iff_fixedRows` proves that this Boolean check
passes exactly when the generated class code describes the relation at every
original admitted history. Symmetry and transitivity of `R` follow from the
nonempty original environment. The code assigns each nonempty row its first
related index in the value list; an empty row gets `none`. The code, class
representatives and list of class indices are executable functions.
[Finite check and equivalence](../ModalDistribution/LowerBound/SeedClassFixedRowsCheck.lean) ·
[Class code](../ModalDistribution/LowerBound/SeedClassFiniteCode.lean) ·
[Finite relation algorithm](../ModalDistribution/LowerBound/FiniteCorrelationClasses.lean)

This condition is about the original admitted histories. The compiler keeps
the table unchanged. Replacing the table globally by `R` could admit additional
histories and is not part of the construction.

For a zero-budget learner, every row at an admitted history equals its row at
the empty history. Thus all-zero budgets imply that the finite check passes.
Conversely, if the check passes, every possible hereditary past of an admitted
history has the same row. Its realized correlation depth is zero. It follows
that the original environment equals its zero-budget version with **the same
correlation program**. This equality supplies the upper bound four even when
the input advertises larger, unequal budgets.
[Zero-budget implication](../ModalDistribution/LowerBound/ZeroBudgetExposureRows.lean) ·
[Exact environment equality and bound](../ModalDistribution/LowerBound/SeedClassBounds.lean)

## The computable formula and algorithm

Write `A_d` for the finite normalized seed-assignment list from update 04.
Let `C(F)` be the conjunction of the class parameter check and the original
target-coverage check. The computed depth is

\[
\min\{d\in\{0,1,2,3,4\}:\exists s\in A_d,
  \operatorname{build}(s)=\operatorname{some}(F)\ \land\ C(F)\}.
\]

Every list and test in this expression is executable. It quantifies over a
specified finite syntax list, with explicit bounds on depth, predecessor-list
length and event labels. It does not quantify over arbitrary finite runs or
protocols. The set is nonempty under the stated promises.
[Search definitions](../ModalDistribution/LowerBound/SeedClassOptimumSearch.lean) ·
[Exact feasibility equivalence](../ModalDistribution/LowerBound/SeedClassOptimum.lean) ·
[Bounded successful search](../ModalDistribution/LowerBound/SeedClassOptimumBounds.lean)

The procedure is:

1. Run the admitted-row check and compute the finite class code.
2. Enumerate candidate depths 0 through 4. At each depth, enumerate one
   normalized candidate tuple per original target key, checking the original
   honest witness conditions.
3. Parse their union as a hereditary seed history. Check class-local proposal
   provenance, seed agreement for related learners, finite Happy/Cascade
   completion tests, and every original target.
4. Return the first accepted depth and seed history. Executably retain one
   actual witness cone per target and compile the class-specific continuation
   and fast rules.

The concrete entry points are `SeedClassOptimumSearch.synthesize` and
`SeedClassOptimumSearch.Fast.perform`. `perform_spec` and the underlying
`rulesCheck_spec` prove exact correspondence with the permitted local actions
and finite histories. Finite permitted histories can therefore be computably
enumerated; no fairness decider is used.
[Compiled output and execution](../ModalDistribution/LowerBound/SeedClassOptimumFast.lean) ·
[Full rule checker](../ModalDistribution/LowerBound/SeedClassFastExecutable.lean)

The syntax enumeration and its exact size recurrence are unchanged from
update 04. For participant, value and protected-list lengths `n`, `m`, `ell`,
and target-key count `t`, one has `t ≤ ell*m*2^n*n`. At cap `d`, put
`K=t*n*d`, `A=1+m+m*m+K`, and define

\[
L(a,0)=1,\quad L(a,r+1)=1+aL(a,r),\qquad
W(0)=0,\quad W(j+1)=nA\,L(W(j),2K).
\]

There are exactly `W(d)^t` candidate assignments at that cap. Summing these
counts over caps 0 through 4 bounds the number of candidate tests. Each test
uses explicit finite enumeration of seed cuts, live sets, admitted profiles
and target witnesses. These counts include duplicate list entries and do not
treat a candidate test as a constant-time operation. The algorithm establishes
computability; no practical runtime claim is made for exhaustive search.
[Counting theorem](../ModalDistribution/LowerBound/SeedSearchSize.lean) ·
[Finite tests](../ModalDistribution/LowerBound/ExposureSeedFiniteTest.lean)

## Completeness and the matching lower bound

Start with any original correct hiding protocol attaining cap `d`. Select one
actual witness for each target. A seed slow delivery needs proposal provenance
only if its correlation class meets the protected list. For those classes,
Happy Termination and global Agreement force the delivered proposal into its
strict past. Seed deliveries in unrelated unprotected classes do not create
an extra assumption. Seed agreement is likewise required exactly for related
learners whose two cones can be grafted in the original environment.
[Provenance](../ModalDistribution/LowerBound/SeedClassProvenance.lean) ·
[Witness extraction](../ModalDistribution/LowerBound/SeedClassWitnessExtraction.lean) ·
[Necessary agreement](../ModalDistribution/LowerBound/SeedClassParameters.lean)

The global predecessor-list and auxiliary-label bijections from update 04
normalize the selected family into the finite candidate list. Conjugating the
entire original protocol through those bijections preserves the exact
environment, correctness, hiding completion and the target depths. Restricted
proposal provenance also survives. The normalized protocol supplies every
finite compiler check. Singleton values use the separate explicit singleton
construction.
[Normalization](../ModalDistribution/LowerBound/SeedNormalizationTransport.lean) ·
[Unconditional completeness](../ModalDistribution/LowerBound/SeedClassOptimum.lean)

Thus acceptance at `d` is equivalent to the original `RealizableOn` predicate
at `d`. If the algorithm returns `d`, an original protocol with a smaller
worst-target depth would supply an accepted candidate at a smaller cap,
contradicting the first accepted cap. This is the matching lower bound for
each instance in the checked class; it does not restrict the competitor to
the compiler's own rule format.
[Exact equivalence and lower bound](../ModalDistribution/LowerBound/SeedClassOptimumBounds.lean)

## Why the compiler completes

Each nonempty correlation class has its own private echo and ready labels.
An echo requires the proposed value, compatibility with the author's earlier
echoes for that class, and the finite seed-safety predicate. A ready action
requires a class echo quorum. A new slow delivery requires a ready quorum of
its learner. Learners with empty rows can deliver an observed proposal
directly. Any actual Agreement or Cascade edge forces both learners to have
the same nonempty class key, so the direct empty-row branch cannot violate an
edge obligation.
[Local rules and agreement](../ModalDistribution/LowerBound/SeedClassRules.lean)

The finite completion tests settle seed/new interactions. Deep null
observations and finite saturation provide ordinary and hiding completions
with the original `ThyLive`. Every selected seed action remains permitted,
which preserves its original slow latency.
[Completion](../ModalDistribution/LowerBound/SeedClassTerminal.lean) ·
[Protocol](../ModalDistribution/LowerBound/SeedClassProtocol.lean) ·
[Exact target preservation](../ModalDistribution/LowerBound/SeedClassTargets.lean)

The fast extension uses public echoes alongside the private class echoes.
Their non-equivocation guards coordinate fast deliveries with every protected
class. It keeps the original `seqEchoes` guard and the original fast progress
contracts. Executable pruning derives the class-local unary seed condition
needed by the startup proof, without adding an optimizer acceptance premise.
Fresh initial announcements then permit the depth-three fast witness.
[Fast rules](../ModalDistribution/LowerBound/SeedClassFastRules.lean) ·
[Pruning](../ModalDistribution/LowerBound/SeedClassWitnessPruning.lean) ·
[Startup safety](../ModalDistribution/LowerBound/SeedClassStartupSafety.lean) ·
[Actual compiled protocol](../ModalDistribution/LowerBound/SeedClassOptimumFast.lean)

## Remaining work

An admitted relation that changes with exposure is outside this theorem.
The finite environment evaluator, syntax normalization and necessary seed
tests already apply more generally. Sufficiency of a finite continuation
criterion is still required there: a hidden seed graft can remove one
correlation edge while retaining another, so pointwise seed safety need not
propagate to every later Cascade obligation.
[Precise changing-row gap](finite-exposure-depth.md#the-unresolved-changing-row-step)

The compiler also takes a finite covering list of values. This update proves
neither that two payload values determine the exposure optimum nor that the
finite optimizer extends to infinitely many payloads. The combined recovery
protocol's existing infinite-value upper bound remains a separate result.
[Combined recovery](combined-recovery.md)

## Reproduction

```sh
lake build
lake build ModalDistribution.LowerBound.StaticExposureSynthesis
lake build ModalDistribution.LowerBound.StaticExposureExecution
python3 scripts/check-update-05.py
```

The native examples exercise an empty correlation relation: synthesis returns
zero for the empty target family, direct slow delivery occurs at depth two,
and public echo followed by fast delivery occurs at depth three. The latter
two examples exercise local rules and are not nontrivial target-optimum tests.
Endpoint axiom guards allow only `propext`, `Classical.choice` and `Quot.sound`.
[Native execution checks](../ModalDistribution/LowerBound/StaticExposureExecution.lean) ·
[Axiom audit](../ModalDistribution/AxiomAudit.lean)
