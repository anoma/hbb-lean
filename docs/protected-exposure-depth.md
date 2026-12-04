# Exact synthesis when protected exposure rows are fixed

**Current result: update 07.** The exact optimizer now covers every finite
exposure table and finite value type, with changing rows, individual budgets,
original correctness/hiding/network guarantees and all fast contracts.
Exposure-only binary/infinite-value sufficiency remains open. The earlier
status statements below are historical.
[Current formula, compiler and scope](changing-exposure-depth.md)

Update 06. The questions are stated in
[`exposure-depth-questions.md`](exposure-depth-questions.md).

## Result and remaining questions

The terminating optimizer now applies whenever the protected learners' rows,
and the rows related to those learners, are fixed on originally admitted
histories. Rows outside that scope may change. In particular, **zero budgets
on the protected learners suffice**; unprotected learners may have positive,
unequal budgets and changing exposure rows. A finite profile check recognizes
the more general fixed-scope condition.
[Scope and zero-budget implication](../ModalDistribution/LowerBound/SeedClassScopedRows.lean) ·
[Executable check](../ModalDistribution/LowerBound/SeedClassScopedRowsCheck.lean)

`ProtectedExposureSynthesis.checked_rows` and `protected_zero` return the
actual result of a terminating finite search and one executable protocol
attaining the original protected worst-target optimum. The protocol retains
global Agreement, protected Happy and Cascade Termination, hiding completion,
the original correlation program and individual budgets, the original
`ThyLive`, and `FastGuarantees`. The same protocol has an honest depth-three
fast witness with one actual proposal and specified proposal and delivery
authors. Minimality compares against all original correct hiding protocols,
including competitors without fast guarantees.
[Complete endpoints](../ModalDistribution/LowerBound/ProtectedExposureSynthesis.lean)

| Question | Status after update 06 |
|---|---|
| Compute the original optimum for every finite exposure table | Exact algorithm for the fixed protected-scope class, including every instance with zero protected budgets. General changing protected rows remain open. |
| Mechanically construct an optimal runnable protocol | Complete on the same finite-value class, with the original contracts and fast path. The general exposure compiler remains open. |
| Compute or optimally compile arbitrary delivery-invariant programs | No uniform algorithm, by update 03's reduction whose two branches are both delivery-invariant. |
| Determine the exposure optimum from two payload values, including infinite values | Open. The delivery-invariant counterexample does not answer this exposure-only question. |

The negative result for delivery-invariant programs is unchanged.
[Reduction and its scope](delivery-invariant-depth.md)

## Scope is checked on the original environment

Let `L` be the protected learner list and `R` the empty-history relation.
Compute the restriction of `R` to its equivalence classes meeting `L`.
`ProtectedZeroBudgetRows.code` assigns a class index to precisely the
nonempty rows of this restriction and assigns `none` to the remaining rows.
For every profile admitted by the **original** environment, the check compares
the table's row with this coded relation at every observer, for every learner
that is protected or has a class index. It imposes no row-equality condition
on an uncoded unprotected learner.
[Computed relation and code](../ModalDistribution/LowerBound/ProtectedZeroBudgetRows.lean) ·
[Check equivalence](../ModalDistribution/LowerBound/SeedClassScopedRowsCheck.lean)

The input assumptions remain finite nonempty participant and value/learner
types with covering lists and decidable equality, a finite protected list,
exact finite quorum bases, a Boolean exposure table, individual budgets,
original `LocalEnvStable`, and a nonempty original environment. The scope
check decides row fixation under those promises. It does not decide the
stability promise. The original table is never replaced by its restricted
relation, including at histories the original environment excludes.
[Endpoint assumptions](../ModalDistribution/LowerBound/ProtectedExposureSynthesis.lean)

If a protected learner has budget zero, its admitted row equals its row at
the empty history. Symmetry and transitivity then fix the whole admitted row
of every learner related to it, even if that learner is unprotected and has a
positive budget. This proves that zero protected budgets automatically pass
the scope check.
[Related zero-budget row theorem](../ModalDistribution/LowerBound/ProtectedZeroBudgetRows.lean)

Conversely, under the fixed-scope condition, replacing only protected budgets
by zero leaves the original environment exactly equal. Unprotected budgets
remain unchanged. The heterogeneous recovery theorem on that reduced budget
function gives an original protected upper bound of four. This is how the
finite optimizer obtains its bounded search interval when the input advertises
larger protected budgets.
[Exact environment equality and upper bound](../ModalDistribution/LowerBound/SeedClassScopedBounds.lean)

## Formula, compiler and matching lower bound

For each cap `d`, use the same explicit finite normalized seed assignments
`A_d` as update 04. The answer is

\[
\min\{d\in\{0,1,2,3,4\}:\exists s\in A_d,
  \operatorname{build}(s)=\operatorname{some}(F)
  \ \land\ \operatorname{AcceptedScope}(F,s)\}.
\]

`AcceptedScope` checks restricted proposal provenance, original seed
agreement, the finite Happy/Cascade obligations, and all original protected
targets. Every test ranges over explicit finite lists. The original target
convention, including every quorum superset and designated deliverer,
one actual proposal, exactly the target quorum live, honest quorum-only cone,
and slow `AfterProposal`, is unchanged.
[Executable search](../ModalDistribution/LowerBound/SeedClassScopedOptimumSearch.lean) ·
[Exact acceptance checker](../ModalDistribution/LowerBound/SeedClassScopedExecutable.lean) ·
[Target convention](topology-depth.md)

One change from update 05 is essential: early seed decisions are compared
using the **actual original correlation at their admitted cone graft**.
Unprotected rows can change and are not described by the fixed class code.
Checking only that code would omit a required global Agreement obligation.
`OriginalSeedAgreement` and its exact Boolean evaluator make this comparison
using the original table and budgets.
[Original seed agreement](../ModalDistribution/LowerBound/SeedClassScopedParameters.lean)

The continuation uses class-specific echo and ready rules for protected
classes and the direct-proposal rule for protected empty rows. The proofs
need fixed rows only on the protected or coded scope. Early/early safety
uses `OriginalSeedAgreement`; other safety and completion arguments use the
scoped row theorems. The executable fast rules are reused unchanged, with
new safety, completion and startup proofs for this weaker scope.
[Scoped correctness and hiding](../ModalDistribution/LowerBound/SeedClassScopedProtocol.lean) ·
[Fast correctness and hiding](../ModalDistribution/LowerBound/SeedClassScopedFastProtocol.lean)

For completeness, start with any original correct hiding protocol attaining
cap `d`. Select actual witnesses for all protected targets. Original global
Agreement supplies the necessary seed-pair condition, including unprotected
decisions in those cones. Restricted provenance and finite completion tests
follow from the original protected correctness contract. The existing global
syntax normalization maps these witnesses into `A_d` while preserving all
original guarantees. Thus finite acceptance at `d` is equivalent to original
`RealizableOn` at `d`, not merely feasibility in the compiler's rule family.
[Witness extraction](../ModalDistribution/LowerBound/SeedClassScopedWitnessExtraction.lean) ·
[Completeness and exact equivalence](../ModalDistribution/LowerBound/SeedClassScopedOptimum.lean)

The first accepted cap is therefore both achievable and a lower bound for
every competitor. The search succeeds by four. Its answer is 2, 3 or 4 if a
protected target exists, and 0 otherwise.
[Successful search and global minimality](../ModalDistribution/LowerBound/SeedClassScopedOptimumBounds.lean)

The search result itself parameterizes
`SeedClassScopedOptimumSearch.Fast.protocol` and its executable `perform`.
The compiler prunes to one witnessed cone per target; pruning introduces no
additional acceptance condition. `compiled`, `compiled_fast_three` and
`perform_spec` prove the output's contracts and identify the local rule
checker. Consequently its permitted finite histories can be computably
enumerated. No fairness decision procedure is assumed.
[Actual output compiler and evaluator](../ModalDistribution/LowerBound/SeedClassScopedOptimumFast.lean)

The fast witness uses value-independent initial startup announcements. It
asserts one actual proposal and an honest fast-delivery cone, but does not
assert the separate slow-target `AfterProposal` condition. The scored slow
witnesses retain that condition.
[Fast witness proof](../ModalDistribution/LowerBound/SeedClassScopedFastWitness.lean)

The exact finite syntax-size recurrence from update 04 still applies, now
summed over caps 0 through 4. It counts candidate assignments, including
duplicates; a candidate test also performs finite enumeration and is not a
constant-time operation. This proves termination without a practical runtime
claim for exhaustive enumeration.
[Size recurrence](../ModalDistribution/LowerBound/SeedSearchSize.lean) ·
[Formula and recurrence explained](static-exposure-depth.md)

## A checked strict extension of update 05

The new example has two participants and two learner/value names. Only learner
`false` is protected. Its budget is zero, its correlation row is empty, and
its minimal quorum is both participants. Learner `true` has budget one and
minimal quorum `{0}`. Its only correlation is with itself, exactly while
participant `0` is sequential.

Every history with this topology and correlation satisfies the original
environment. The example proves stability, proves that a protected target
exists, and computes the scope checks:

| Check | Result |
|---|---|
| New protected-scope check | `true` |
| Update 05's all-rows-fixed check | `false` |

`not_fixed_rows` proves that the example is outside the old class.
This is a scope-check execution and theorem; no large exhaustive optimizer
run on this example is claimed.
[Complete example and guarded execution](../ModalDistribution/LowerBound/ProtectedExposureExecution.lean)

## Checked ingredients for the remaining changing-row question

Three further results are included without claiming that they finish general
exposure synthesis:

- Ordinary completion preserves every participant's final sequentiality
  status. The underlying lemma needs only inclusion of the old history,
  new actions by live authors, and sequentiality of those authors in the
  extension. For exposure correlation this also preserves the final relation.
  [Completion profile theorem](../ModalDistribution/LowerBound/OrdinaryCompletionProfiles.lean)
- For a fixed finite seed history, a finite Boolean summary of world types
  transfers hereditary cuts with the same seed membership and full-history
  coverage for ambient-sequential authors. The summary uses
  `n + n*(2^f*2^n)` bits for `n` listed participants and `f` seed-list entries.
  It preserves nonempty cuts. It does not assert preservation of a cut's own
  sequentiality at authors already nonsequential in the ambient history.
  [Cut theorem](../ModalDistribution/LowerBound/FiniteFrontierTypes.lean) ·
  [Executable summary and width](../ModalDistribution/LowerBound/FiniteFrontierExecutable.lean)
- The finite seed Happy/Cascade tests are local to unions of two exact
  slow-delivery cones: tests for every such pair imply the tests for the whole
  seed history. Original learner names, budgets and protected scope are
  retained. This does not prove that two payload values suffice for the
  optimum or that pairwise choices admit one common witness strategy.
  [Pair locality and necessity](../ModalDistribution/LowerBound/SeedPairLocality.lean)

## Reproduction

```sh
lake build
lake build ModalDistribution.LowerBound.ProtectedExposureExecution
python3 scripts/check-update-06.py
```

The archive has its own build log, source/link audit and file-hash manifest.
Updates 04 and 05 remain separate immutable archives.
[Build record](verification-run-update-06.txt) ·
[Source and documentation audit](verification-source-update-06.json)
