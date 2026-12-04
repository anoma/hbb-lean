# A finite cutoff for the payload targets of an exposure instance

For a fixed finite exposure instance and candidate depth `d`, scoring a
computable number `C(n, ell, d)` of distinct payloads suffices: a protocol
that serves every target with those payloads can be turned into one that
serves every payload at the same depth. The exact optimizer uses this cutoff
in each depth test and returns the same depth and the same final protocol.

The original correctness, hiding completion, environment, budgets, proposal
freedom and `ThyLive` are kept throughout.
[Exact cutoff theorem](../ModalDistribution/LowerBound/PayloadCutoff/SelectedPayloadCutoff.lean) ·
[Executable search and full endpoint](../ModalDistribution/LowerBound/PayloadCutoff/PayloadCutoffSearch.lean)

The cutoff is larger than two, so this is not a two-payload theorem, and it
does not give an infinite-payload compiler. It restricts which targets are
scored, not which proposals an execution may use, and it does not replace the
ambient value type. Those distinctions matter because the formal signature
uses one type for both learner identifiers and payloads. The questions are
stated in [exposure-depth-questions.md](exposure-depth-questions.md); the
open parts are listed at the end of this note.

## Exact statement

Fix the finite participant type, finite ambient value type `V`, topology
`T`, exposure table, learner budgets `B`, and finite protected list.
Let `R_K(d)` mean that one protocol has all the original guarantees for
**every ambient payload**, and has the original depth-`d` good-case witness
for every protected target whose payload belongs to `K`. In particular:

- `CorrectOn` ranges over every ambient payload;
- the environment is exactly the original exposure environment;
- `propose_free` permits every ambient payload;
- only the target-witness quantifier is restricted to `K`.

This is `SelectedPayloadDepth.RealizableOn`. Targets are scored as in
[changing-exposure-depth.md](changing-exposure-depth.md): protected learner,
payload, whole quorum including supersets, and designated deliverer.
[Definition and basic implications](../ModalDistribution/LowerBound/PayloadCutoff/SelectedPayloadDepth.lean)

For a duplicate-free list `K`, `SelectedPayloadCutoff.iff_full` proves

\[
|K|\ge C(n,\ell,d)
\quad\Longrightarrow\quad
R_K(d)\iff R_V(d).
\]

Here `n` is the participant-list length and `ell` the protected-list length.
No bound on the stored predecessor-list lengths of a competitor's execution
is assumed. The nonempty-environment and stability hypotheses of the
optimizer remain in force.

If `V` has fewer than `C(n, ell, d)` distinct values, the test scores all of
them. The implementation chooses

```text
testPayloads(n, ell, d, values) =
  take C(n, ell, d) (deduplicate values).
```

`SelectedPayloadCutoff.testPayloads_iff_full` proves exact feasibility
equivalence for every finite cardinality. Empty and singleton ambient types
use the full selector, so the final endpoint assumes no two distinct values.

## The explicit arithmetic bound

Define

\[
L(a,0)=1,\qquad L(a,k+1)=1+aL(a,k).
\]

For depth `d`, set

\[
t=\ell\,2^n n,\qquad N=tnd,
\]

and

\[
S=(N+1)^2\,
 L(n,N)\,
 L(2+\ell+N,N)\,
 L(L(2,N),N)\,
 L(N,N)\,
 L(N,t).
\]

Finally set

\[
r=2^{(2N)^2},\qquad
F(r,0)=1,\qquad F(r,k+1)=1+rF(r,k),
\]

\[
\boxed{C(n,\ell,d)=S\,F(r,r+1).}
\]

`FiniteUnaryExtractionSize.cutoff_eq_exactBound` identifies this expression
with the bound used by the extractor, and
`FiniteUnaryExtractionSize.cutoff_le_powerBound` proves

\[
C(n,\ell,d)\le S(r+1)^{r+1}.
\]

These are computable bounds; enumerating the resulting search space is not
claimed to be practical.
[Arithmetic equality and upper bound](../ModalDistribution/LowerBound/PayloadCutoff/FiniteUnaryExtractionSize.lean)

## Why the cutoff is valid

### 1. Normalize the selected witnesses without assuming unselected targets

The selected-target sanitizer starts from `R_K(d)`, not full feasibility.
It extracts one accepted seed history serving exactly the selected targets.
Proper slow labels mention only protected learners. Every proposal and every
proper slow label in a target cone uses that target's payload. Auxiliary
labels are reserved empty-argument votes. An initially unrelated learner can
use direct depth-two seeds; this does not increase an already feasible cap.
[Selected extraction](../ModalDistribution/LowerBound/PayloadCutoff/SelectedPayloadSeeds.lean)
· [Unary sanitization](../ModalDistribution/LowerBound/PayloadCutoff/SelectedUnarySeedSanitization.lean)
· [Inactive learner construction](../ModalDistribution/LowerBound/ExposureOptimum/InactiveLearnerSeeds.lean)

For each selected payload, fix one ordered list of target roots. Its length
is at most `t`: it includes every quorum subset and designated deliverer
satisfying the target definition. Every root cone has at most `n*d` distinct
tuples, so each payload family has at most `N` distinct tuples.
[Ordered selected families](../ModalDistribution/LowerBound/PayloadCutoff/SelectedUnarySeedFamilies.lean)
· [Finite diagram bounds](../ModalDistribution/LowerBound/PayloadCutoff/FiniteUnaryDiagram.lean)

### 2. Retain the identities that local rules can inspect

A finite diagram of a payload family records authors, label kinds, protected
learner indices, causal membership, equality of raw predecessor lists, and
ordered target-root indices. Auxiliary labels and raw predecessor lists have
separate indexed positions, called slots. The finite list of possible diagram
codes has exactly `S` entries, including codes no history realizes.
[Encoder](../ModalDistribution/LowerBound/PayloadCutoff/FiniteUnaryDiagram.lean)
· [Diagram realization](../ModalDistribution/LowerBound/SyntaxTransport/FiniteSeedDiagram.lean)

A pair of payload families is colored by which of their slot values are
equal. There are at most `r` colors. A finite Ramsey argument extracts three
families with the same diagram and one common pair color. In such a triple,
cross-family equality can identify only equal slot indices, so every slot is
either literally shared or private to its payload family.
[Finite extraction](../ModalDistribution/LowerBound/PayloadCutoff/FiniteHomogeneousTriple.lean)
· [Equality-pattern theorem](../ModalDistribution/LowerBound/PayloadCutoff/FiniteSlotCloning.lean)
· [Selected protocol to prototypes](../ModalDistribution/LowerBound/PayloadCutoff/SelectedUnaryProtocolExtraction.lean)

### 3. Make actual copies at the same depth

The intersection of two distinct single-payload histories is hereditary and
has only null or reserved auxiliary labels. It can stay literally fixed while
proper payload positions are renamed. Learner positions stay fixed, even when
a learner identifier equals one of the payloads.
[Common history](../ModalDistribution/LowerBound/PayloadCutoff/UnarySeedCommonCore.lean)
· [Payload-only event permutation](../ModalDistribution/LowerBound/SyntaxTransport/PayloadEventAutomorphism.lean)

Private auxiliary labels receive fresh reserved ranks. Private predecessor
lists receive fresh lengths while keeping their member tuples. Global syntax
bijections preserve depth, authors, causal membership, all protected labels
and equality of raw predecessor lists. This builds an actual finite history
for each requested payload, with the same shared/private equality pattern as
the prototype pair.
[Fresh labels](../ModalDistribution/LowerBound/PayloadCutoff/FiniteUnaryFreshLabels.lean)
· [Fresh copy](../ModalDistribution/LowerBound/PayloadCutoff/FiniteUnaryFreshCopy.lean)
· [Finite family of copies](../ModalDistribution/LowerBound/PayloadCutoff/FiniteUnaryCopies.lean)

Each pair of copies is the image of the accepted prototype pair under one
list automorphism, one auxiliary-label permutation and one payload-slot
permutation. Acceptance transfers to the pair's **own** initial anchors; the
proof does not assume two different anchor graphs are equal.
[Pair acceptance](../ModalDistribution/LowerBound/PayloadCutoff/FiniteUnaryCloneAcceptance.lean)

### 4. Assemble one protocol for all targets

For one fixed finite family, acceptance is equivalent to acceptance of every
pair, including diagonal pairs. Each single copy is accepted by the same
transport. The copied values are distinct, so equal-value pairs are the same
stored copy. The family union is therefore accepted, and the compiler of
[changing-exposure-depth.md](changing-exposure-depth.md) supplies one
protocol serving every target at the original cap.
[Exact pair equivalence](../ModalDistribution/LowerBound/PayloadCutoff/FiniteSeedAcceptanceAssembly.lean)
· [Target transport](../ModalDistribution/LowerBound/PayloadCutoff/FiniteUnaryCloneTargets.lean)
· [Protocol assembly](../ModalDistribution/LowerBound/PayloadCutoff/FiniteUnaryCloneProtocol.lean)

## Runnable optimum and protocol generation

The proof-selected copies are not the runtime implementation. The runtime
functions in `PayloadCutoffSearch` are complete finite searches:

1. For each cap from zero through `rankCeiling B learners + 4`, construct
   `testPayloads` and enumerate only their target-root assignments. Each
   assignment is checked against the full ambient finite environment and
   continuation kernel.
2. Select the first cap whose selected-target test succeeds.
3. At that cap, run the full-target seed selector of
   [changing-exposure-depth.md](changing-exposure-depth.md) once.
4. Apply the executable pruning and startup transformation of
   [optimal-fast-witness.md](optimal-fast-witness.md).

`PayloadCutoffSearch.check_spec` proves every depth test equivalent to
original full feasibility. `PayloadCutoffSearch.firstCap_optimum` gives the
matching lower bound against every original correct hiding protocol.
`PayloadCutoffSearch.rawSynthesize_eq` proves the raw output literally equal
to `ChangingExposureOptimumSearch.synthesize`, and
`PayloadCutoffSearch.synthesize_eq` proves the final output literally equal
to `ChangingExposureStartupOptimum.synthesize`, on valid inputs. The final
protocol keeps individual budgets, the exact environment, all five fast
contracts, `ThyLive`, all optimal slow targets and the honest
single-proposal fast run of depth three.
[Search implementation and proofs](../ModalDistribution/LowerBound/PayloadCutoff/PayloadCutoffSearch.lean)

The cutoff reduces the number of selected target roots to at most
`t * min(|V|, C(n, ell, d))`. Syntax enumeration, environment checks and guard
checks still use the full ambient finite value list, and the final seed
search uses the full target list. No overall runtime bound independent of
`|V|` is claimed.
[Selected-target enumeration](../ModalDistribution/LowerBound/PayloadCutoff/SelectedPayloadOptimumSearch.lean)

Because the computed optimum is unchanged, the proved exact instances of
[changing-exposure-depth.md](changing-exposure-depth.md#known-exact-values)
carry over: star `2`, principal quorum `3`, three acceptors `4`, crossed
fuses `4`, and `B+1` fuses `B+3`.

## Proved ingredients for infinite payloads

These results are proved but not assembled into an optimal compiler for
general exposure tables with infinitely many payloads:

- Completion scheduling can saturate only a finite pool of payloads read
  from the starting histories and protected learner list, keeping the local
  rules and full fairness obligations.
  [Finite-pool completion](../ModalDistribution/LowerBound/GuardedRecovery/GuardedLearnerProtocol.lean)
- A finite list of actual full exposure rows can be coded without an
  injection from every subset of an infinite value type into the naturals.
  Recovery actions explicitly require a supported row; the family rules and
  slow/fast agreement proofs use this qualification.
  [Row code](../ModalDistribution/LowerBound/ExposureCorrelation/FiniteExposureRowCode.lean)
  · [Family rules](../ModalDistribution/LowerBound/GuardedRecovery/GuardedLearnerRules.lean)
  · [Slow agreement](../ModalDistribution/LowerBound/GuardedRecovery/GuardedLearnerAgreement.lean)
  · [Fast agreement](../ModalDistribution/LowerBound/GuardedRecovery/GuardedLearnerPublicSafety.lean)
- Hereditary seed predicates may have infinitely many members. Their exact
  safety test agrees with the original test on every finite hereditary
  slice. A uniform seed-depth bound supplies finite null seals preserving the
  original graft environment for all such slices.
  [Seed families](../ModalDistribution/LowerBound/SeedCompiler/SeedFamily.lean)
  · [Safety](../ModalDistribution/LowerBound/SeedCompiler/SeedFamilySafety.lean)
  · [Uniform depth seals](../ModalDistribution/LowerBound/SeedCompiler/SeedFamilySeals.lean)

## Open questions

Both questions below are answered for constant total correlation with one
quorum system shared by every learner: every finite payload type with at
least two values has the same optimum as `Nat`, and one runnable optimal
protocol serves all effectively encoded payloads
([constant-total-classification.md](constant-total-classification.md),
[countable-constant-total-compiler.md](countable-constant-total-compiler.md),
[remaining-questions-results.md](remaining-questions-results.md)).
They are open for general exposure tables, including constant non-total
correlation and learners with different quorum systems.

1. **Two payloads.** Whether scoring two payloads determines the optimum of
   a general exposure instance. The cutoff above is larger than two, and no
   exposure-based counterexample separating two from three or more payloads
   is known. Restricting the allowed proposal set to `K` is a different
   statement from restricting only the scored targets. Restricting the joint
   learner/payload type is known to fail: an arbitrarily large finite
   restriction can change the optimum from 2 to 3
   ([infinite-payload-results.md](infinite-payload-results.md)).
2. **Exact infinite-payload compilation.** A runnable infinite family of
   copied seeds, a finite evaluator for its continuation guard, and the full
   family completion and compiler proof are still needed; the precise list
   is in [infinite-payload-results.md](infinite-payload-results.md). The
   pooled recovery upper bound of [combined-recovery.md](combined-recovery.md)
   applies to arbitrary value types but need not equal the instance optimum.

The delivery-invariant undecidability result and its binary-restriction
counterexample are separate; their histories are not exposure tables.
[delivery-invariant-depth.md](delivery-invariant-depth.md)

## Verification

```sh
lake build
lake exe axiom-audit
```

`lake exe axiom-audit` checks that every declaration in the library depends
only on `propext`, `Classical.choice` and `Quot.sound`, so it rejects `sorry`
and custom axioms.
