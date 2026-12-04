# A finite cutoff for the payload targets of an exposure instance

The questions are stated in
[`exposure-depth-questions.md`](exposure-depth-questions.md).

**Update 09.** For a fixed finite exposure instance and a candidate depth
`d`, it suffices to score a computable number `C(n, ell, d)` of distinct
payloads. One protocol must serve every selected payload, protected learner,
whole quorum and designated deliverer. If it does, another protocol serves
every payload in the same instance at the same depth. The original
correctness, hiding completion, environment, budgets, proposal freedom and
`ThyLive` are retained throughout.
[Exact cutoff theorem](../ModalDistribution/LowerBound/SelectedPayloadCutoff.lean)

The terminating optimizer now uses this cutoff in each depth test. It
computes the original optimum and returns exactly the same final protocol
parameters as update 08, including executable rules and the honest
one-proposal fast delivery at depth three.
[Executable search and full endpoint](../ModalDistribution/LowerBound/PayloadCutoffSearch.lean)

**This does not prove a two-payload theorem or an infinite-payload optimal
compiler.** The cutoff is larger than two. The theorem restricts which
targets are scored; it does not restrict which proposals an execution may
use or replace the ambient value type. Those distinctions are essential
because the formal signature uses the same type for learner identifiers and
payloads. The remaining questions are stated at the end of this document.

## Exact statement and unchanged conventions

Fix the original finite participant type, finite ambient value type `V`,
topology `T`, exposure table, learner budgets `B`, and finite protected list.
Let `R_K(d)` mean that one protocol has all the original guarantees for
**every ambient payload**, and has the original depth-`d` good-case witness
for every protected target whose payload belongs to `K`. In particular:

- `CorrectOn` still ranges over every ambient payload;
- the environment is exactly the original exposure environment;
- `propose_free` still permits every ambient payload;
- only the final target-witness quantifier is restricted to `K`.

This is `SelectedPayloadDepth.RealizableOn`.
[Definition and basic implications](../ModalDistribution/LowerBound/SelectedPayloadDepth.lean)

For a duplicate-free list `K`, the checked theorem is

\[
|K|\ge C(n,\ell,d)
\quad\Longrightarrow\quad
R_K(d)\iff R_V(d).
\]

Here `n` is the participant-list length and `ell` is the protected-list
length. The lists may use the same finite instance data as the existing
optimizer. No bound on the stored predecessor-list lengths of a competitor's
original execution is assumed. The original nonempty-environment and
stability hypotheses remain in force.
[SelectedPayloadCutoff.iff_full](../ModalDistribution/LowerBound/SelectedPayloadCutoff.lean)

If `V` has fewer than `C(n, ell, d)` distinct values, the test scores all of
them. The implementation chooses

```text
testPayloads(n, ell, d, values) =
  take C(n, ell, d) (deduplicate values).
```

`testPayloads_iff_full` proves exact feasibility equivalence in all finite
cardinalities. The executable search uses the preceding full selector for
empty and singleton ambient types; no two-distinct-values assumption is
hidden in its final endpoint.
[Cutoff and small-type cases](../ModalDistribution/LowerBound/SelectedPayloadCutoff.lean)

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

The exact list-counting theorem identifies this expression with the bound
used by the actual extractor. It also proves

\[
C(n,\ell,d)\le S(r+1)^{r+1}.
\]

These are computable bounds for the proof and search. They do not assert
that enumerating the resulting search space is practical.
[Arithmetic equality and upper bound](../ModalDistribution/LowerBound/FiniteUnaryExtractionSize.lean)

## Why the cutoff is valid

### 1. Normalize the selected witnesses without assuming unselected targets

The selected-target sanitizer begins with `R_K(d)`, not full feasibility.
It extracts one accepted seed history serving exactly the required selected
targets. Proper slow labels mention only protected learners. Every proposal
and every proper slow label in an individual target cone uses that target's
payload. Auxiliary labels are reserved empty-argument votes. An initially
unrelated learner can use its checked direct depth-two seeds; this step does
not increase an already feasible target cap.
[Selected extraction](../ModalDistribution/LowerBound/SelectedPayloadSeeds.lean)
· [Unary sanitization](../ModalDistribution/LowerBound/SelectedUnarySeedSanitization.lean)
· [Inactive learner construction](../ModalDistribution/LowerBound/InactiveLearnerSeeds.lean)

For each selected payload, fix one ordered list of target roots. Its length
is at most `t`: the list includes every quorum subset and every designated
deliverer satisfying the target definition. Every root cone has at most
`n*d` distinct tuples, so each payload family has at most `N` distinct
tuples. The extraction proves these bounds for the original honest cones.
[Ordered selected families](../ModalDistribution/LowerBound/SelectedUnarySeedFamilies.lean)
· [Finite diagram bounds](../ModalDistribution/LowerBound/FiniteUnaryDiagram.lean)

### 2. Retain the identities that local rules can inspect

The finite diagram records authors, label kinds, protected learner indices,
causal membership, equality of raw predecessor lists, and ordered target-root
indices. Auxiliary labels and raw predecessor lists have separate indexed
slots. The finite list of possible diagram codes has exactly `S` entries,
including codes that no actual history realizes.
[Encoder](../ModalDistribution/LowerBound/FiniteUnaryDiagram.lean)
· [Diagram realization](../ModalDistribution/LowerBound/FiniteSeedDiagram.lean)

A pair of payload families is colored by equality of their slot values.
There are at most `r` colors. The checked finite Ramsey argument extracts
three same-diagram families with one common pair color. In such a triple,
cross-family equality can identify only equal slot indices. Thus every slot
is either literally common or private to its payload family.
[Finite extraction](../ModalDistribution/LowerBound/FiniteHomogeneousTriple.lean)
· [Equality-pattern theorem](../ModalDistribution/LowerBound/FiniteSlotCloning.lean)
· [Actual selected protocol to prototypes](../ModalDistribution/LowerBound/SelectedUnaryProtocolExtraction.lean)

### 3. Make actual copies at the same depth

The intersection of two distinct unary payload histories is hereditary and
has only null or reserved auxiliary labels. It can therefore remain literally
fixed while proper payload positions are renamed. Learner positions remain
fixed, even when a learner identifier equals one of the payloads.
[Common history](../ModalDistribution/LowerBound/UnarySeedCommonCore.lean)
· [Payload-only event permutation](../ModalDistribution/LowerBound/PayloadEventAutomorphism.lean)

Private auxiliary labels receive fresh reserved ranks. Private predecessor
lists receive fresh lengths, while keeping exactly their original member
tuples. Global syntax bijections preserve depth, authors, causal membership,
all protected labels and equality of raw predecessor lists. This constructs
an actual finite history for each requested payload, with the same
common/private equality pattern as the prototype pair.
[Fresh labels](../ModalDistribution/LowerBound/FiniteUnaryFreshLabels.lean)
· [Fresh copy](../ModalDistribution/LowerBound/FiniteUnaryFreshCopy.lean)
· [Arbitrary finite family of copies](../ModalDistribution/LowerBound/FiniteUnaryCopies.lean)

Each pair of copies is the image of the accepted prototype pair under one
list automorphism, one auxiliary-label permutation and one payload-slot
permutation. Acceptance transfers to the pair's **own** initial anchors;
the proof does not assume that two different anchor graphs are equal.
[Pair acceptance](../ModalDistribution/LowerBound/FiniteUnaryCloneAcceptance.lean)

### 4. Assemble one protocol for all targets

For one fixed finite family, acceptance is equivalent to acceptance of every
pair, including diagonal pairs. Each single copy is accepted by the same
transport. The copied values are distinct, so equal-value pairs are the
same stored copy. The family union is therefore accepted, and the existing
compiler supplies one protocol serving every target at the original cap.
[Exact pair equivalence](../ModalDistribution/LowerBound/FiniteSeedAcceptanceAssembly.lean)
· [Target transport](../ModalDistribution/LowerBound/FiniteUnaryCloneTargets.lean)
· [Complete protocol assembly](../ModalDistribution/LowerBound/FiniteUnaryCloneProtocol.lean)

## Runnable optimum and protocol generation

The proof-selected copies are not the runtime implementation. The runtime
functions are complete finite searches:

1. For each cap from zero through `rankCeiling B learners + 4`, construct
   `testPayloads` and enumerate only their target-root assignments. Each
   assignment is still checked against the full ambient finite environment
   and continuation kernel.
2. Select the first cap whose selected-target test succeeds.
3. At that one cap, run the existing full-target seed selector once.
4. Apply the executable pruning and startup transformation from update 08.

`check_spec` proves that every depth test is equivalent to original full
feasibility. `firstCap_optimum` gives the matching lower bound against every
original correct hiding protocol. `rawSynthesize_eq` and `synthesize_eq`
prove literal equality of the final outputs with the preceding exact
optimizer on valid inputs. The final protocol keeps individual budgets,
the exact environment, all five fast contracts, `ThyLive`, all optimal slow
targets and the honest unique-proposal fast witness of depth three.
[Search implementation and proofs](../ModalDistribution/LowerBound/PayloadCutoffSearch.lean)

The cutoff reduces the number of selected target roots to at most
`t * min(|V|, C(n, ell, d))`. Syntax enumeration, environment checks and guard
checks still use the full ambient finite value list. The final seed search
also uses the full target list. This release does not claim an overall
runtime bound independent of `|V|`.
[Selected-target enumeration](../ModalDistribution/LowerBound/SelectedPayloadOptimumSearch.lean)

Because the computed optimum is unchanged, the checked exact instances
remain: star `2`, principal quorum `3`, three acceptors `4`, crossed fuses
`4`, and `B+1` fuses `B+3`.
[Earlier exact-instance proof map](changing-exposure-depth.md)
· [Exact equality of searches](../ModalDistribution/LowerBound/PayloadCutoffSearch.lean)

## Checked steps toward infinite payloads

The following additional results are available, without an assembled optimal
infinite-payload compiler:

- Completion scheduling can saturate only a finite pool of payloads read
  from the starting histories and protected learner list. The local rules
  and full fairness obligations are retained.
  [Finite-pool completion](../ModalDistribution/LowerBound/GuardedLearnerFastValueProtocol.lean)
- A finite list of actual full exposure rows can be coded without an
  injection from every subset of an infinite value type into the naturals.
  Recovery actions explicitly require a supported row. The new family rules
  and slow/fast agreement proofs use this qualification.
  [Row code](../ModalDistribution/LowerBound/FiniteExposureRowCode.lean)
  · [Family rules](../ModalDistribution/LowerBound/GuardedLearnerFamilyRules.lean)
  · [Slow agreement](../ModalDistribution/LowerBound/GuardedLearnerFamilyAgreement.lean)
  · [Fast agreement](../ModalDistribution/LowerBound/GuardedLearnerFamilyPublicSafety.lean)
- Hereditary seed predicates may have infinitely many members. Their exact
  safety test agrees with the original test on every finite hereditary
  slice. A uniform seed-depth bound supplies finite null seals preserving
  the original graft environment for all such slices.
  [Seed families](../ModalDistribution/LowerBound/SeedFamily.lean)
  · [Safety](../ModalDistribution/LowerBound/SeedFamilySafety.lean)
  · [Uniform depth seals](../ModalDistribution/LowerBound/SeedFamilySeals.lean)

## Remaining open questions

1. **Two payloads.** The bound above does not reduce to two. No exposure-only
   counterexample separating two from three or more payloads is proved.
   Changing the allowed proposal set to `K` is also a different statement
   from restricting only the scored targets, and is not identified with it.
2. **Exact infinite-payload compilation.** A runnable infinite family of
   copied seeds, a finite evaluator for its continuation guard, and the
   full family completion/compiler proof still need to be assembled. The
   earlier arbitrary-value recovery upper bound remains available, but it
   need not equal the instance optimum.

The delivery-invariant undecidability and its binary-restriction
counterexample remain separate results; their histories are not exposure
tables. [Delivery-invariant results](delivery-invariant-depth.md)

## Verification

```sh
lake build
python3 scripts/check-update-09.py
```

The root build imports the new cutoff, search and supporting theorems.
Main theorem axiom guards permit only `propext`, `Classical.choice` and
`Quot.sound`; no proof holes or declared axioms are added.
[Build record](verification-run-update-09.txt)
· [Source and document checks](verification-source-update-09.json)
