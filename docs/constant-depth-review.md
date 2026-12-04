# Review of the constant-total classification

A source review of the constant-total 2/3/4 classification and its
infinite-payload compiler found that the theorem statements match the original
protected correctness, hiding completion, target and fast-path conventions.
This note records the exact scopes and computational qualifications.

Reviewed modules:

- `TripleQuorumLower.lean`
- `ProtectedDepthTwoLower.lean`
- `DoubleTripleSeedSafety.lean`
- `DoubleTripleSeedConstruction.lean`
- `DoubleTripleFiniteAssembly.lean`
- `DoubleTripleFastCompiler.lean`
- `DepthThreeQuorumCheck.lean` and `DepthThreeClassification.lean`
- `PayloadEnumerationObstruction.lean`
- `RichSeedFamilySafety.lean`, `RichSeedFiniteSlices.lean`, and `RichSeedFamilyRules.lean`
- `RichSeedFamilyProtocol.lean`, `RichSeedFamilyCompiler.lean`, and `RichSeedFamilyFastWitness.lean`
- `RichSeedFamilyExecutable.lean` and `RichSeedTemplateEnumeration.lean`
- `ConstantTotalEnvironmentCertificate.lean` and `InfinitePayloadDepthClassification.lean`
- `PairTokenFastCountable.lean` and `HubFastDepthThree.lean`
- `EmptySeedFastProtocol.lean` and `EmptySeedFastExecutable.lean`

## Scope and conventions

The lower bounds use the original `SeedProtectedOptimum.RealizableOn` predicate and require only one protected learner and two distinct payloads. The participant list is finite. Payload finiteness is not needed for the lower bounds.

The finite upper compiler uses a finite covering payload list and a separate finite protected learner list. The lists are not identified. Agreement remains global; Happy and Cascade guarantees apply to the protected learner list. Constant total correlation and a single shared quorum system are essential hypotheses of this construction.

The initial commitments are auxiliary `.vote 0 [v]` events. One initial world is the unique proper proposal. The designated deliverer is excluded from the entire initial layer. Its first attestation is at depth two and observes the proposal; its delivery is at depth three and also observes the proposal. Therefore the original `AfterProposal` predicate holds literally. Other authors' auxiliary events before seeing the proposal are permitted by the original convention. No stronger convention requiring all authors to observe the proposal first is used.

`SeedTargetEnumeration.enumerate` enumerates all participant masks, tests whether each mask is a quorum, and retains every eligible designated deliverer. The compiler consequently covers quorum supersets, not only the supplied minimal basis.

The direct `seedHistory` definition computes the first distinct proposer per target key and unions the concrete histories. It performs no search over arbitrary history syntax. The correctness proofs invoke the seed-ready completion compiler after discharging its finite checks analytically.

The same returned protocol in `DoubleTripleFastCompiler.compile_fast` has the original environment with its whole budget function, hiding completion, the original `ThyLive`, all five `FastGuarantees`, slow depth-three target witnesses, and all-live one-proposal fast depth-three witnesses. The fast witnesses do not acquire the slow `AfterProposal` condition; that distinction matches the original convention.

## Main proof check

A hypothetical competing seed graft with a sequential live-quorum author must expose that author's exact attestation before its deep seal. That attestation observes the whole initial commitment layer of the competing seed. Any participant in the three-quorum intersection other than the competing deliverer therefore has an initial commitment to the competing payload and an attestation to the original payload in the source history. The source's live sequentiality equates those values. The requirement of two distinct common participants supplies a participant other than the competing deliverer.

This argument permits a competing graft to expose an author that was sequential in the source. It does not incorrectly assume that live sequentiality survives arbitrary grafting. This point distinguishes the proved condition from the insufficient condition that every triple intersection is merely nonempty.

The lower-bound exchange likewise uses two distinct sequential profiles when necessary. For a minimal pair intersection `J`, the source can keep only the second designated deliverer sequential in `J`, while the final graft keeps only the first sequential in `J`. Minimality of `J` proves that each profile satisfies the original environment. The proof retains arbitrary auxiliary worlds from both branches.

## Cost and remaining limits

For a distinct quorum basis of size `b`, the depth classifier checks pairs for a compulsory hub and triples for two common participants. A bit-mask implementation uses `O(input size + b^3 n)` bit operations up to ordinary implementation constants, so `b ≤ 2^n` gives a single-exponential bound in the participant count after the finite input is read. Protected learner and payload counts do not enter the numerical test except for the empty-target and two-payload premises.

The direct seed construction enumerates at most `ℓ m 2^n n` target keys for `ℓ` protected learners and `m` finite payloads. Every key contributes a three-layer history. No search over arbitrary history syntax is needed on this constant-total subclass. The running time of an individual interpreter permission check still depends on the finite seed history and supplied quorum table.

The checked finite compiler does not by itself prove the general infinite-payload compiler or an efficient classification for changing exposure rows. Those require separate endpoints.

## Infinite payloads: the assembled constant-total result

`InfinitePayloadDepthClassification.depthCheck_optimum` proves the same
attained minimum for an ambient value type equipped with `FreshSupply V`.
Its hypotheses are:

- a nonempty finite participant type, given by a covering list;
- decidable participant and value equality;
- one semifilter `L` used by **every** learner, including unprotected values;
- constant total correlation;
- a finite protected learner list with one specified member;
- a finite quorum basis with soundness and coverage proofs;
- at least one eligible protected target;
- a function selecting a value outside any supplied finite value list.

The fresh-value function supplies two distinct values for the lower bound.
No finite covering list of ambient values occurs in this endpoint. The
separate target premise excludes the vacuous single-participant case.
Repeated participants, protected learners, and basis entries are permitted
by the semantic theorems; complexity bounds should use normalized input or
include the length of these lists.

`depthCheck_optimum_budget` retains any advertised budget function on the
whole ambient type. It uses equality of the original constant-total
environments, not deletion of unprotected learner constraints.
`depthCheck_eq_firstOn` identifies the answer with the protected minimax
definition. `finite_payload_equality` equates that minimum with the finite
value-type minimum for the same participant semifilter, provided the finite
type has two distinct values and a nonempty protected target family.

Because learners and payloads still use the same type, two distinct
proposal payloads do not mean that an arbitrary fixed list of learner names
can be represented in a two-element ambient type. A finite comparison
alphabet must retain the learner identifiers required by that instance.
The formula is independent of the number of protected learners once that
list is nonempty.

[Infinite exact classification](../ModalDistribution/LowerBound/ConstantTotal/InfinitePayloadDepthClassification.lean)

## Why the finite-slice transfer is exact

The infinite seed family has a finite template list. A template fixes a
quorum list, proposer, designated deliverer, and protected learner. Its
payload ranges over all values. Every tuple in a template history has its
payload among its own event arguments. Thus any candidate payload absent
from all arguments of a finite query history gives a history disjoint from
that query history.

For two such absent payloads, a participant is sequential in the union
precisely under the same conditions: it must be sequential in the query
history and cannot author tuples in both disjoint histories. The template's
author set is independent of the payload. The exact original exposure
environment is consequently equal on the two unions. Testing all actual
arguments, the query payload, and one additional fresh payload therefore
decides the infinite `Safe` predicate. This is a proved equivalence, not a
bounded approximation.

The protocol completes a finite execution using the pool
`learners ++ arguments oldHistory`. It builds a finite seed slice with all
payloads in that pool plus one unused payload. The extra payload is used
only in seed-safety tests. The value-pool scheduling theorems prove that
every argument in the completed history remains in the original finite
pool. In particular, hiding completion does not insert a proposal for the
extra seed-safety payload. Its absence therefore remains valid in every
local past where the completion's echo guard is checked.

All nonempty eligible slices have seed depth exactly three and fresh tag
exactly two. Enlarging the slice changes neither value. `slice_rules`
transports the exact local rule predicate in both directions; it does not
rename payloads or replace literal worlds. The original environment,
learner topology, correlation, live marks, and `ThyLive` statement remain
those of the ambient type.

The finite template enumeration tests all participant masks, and therefore
serves full target quorums as well as basis quorums. The placeholder payload
used while enumerating keys is discarded when the template is constructed.
Every actual target payload is then supplied to the selected template.

[Exact infinite safety test](../ModalDistribution/LowerBound/ConstantTotal/RichSeedFamilySafety.lean)
· [Finite-slice equalities](../ModalDistribution/LowerBound/ConstantTotal/RichSeedFiniteSlices.lean)
· [Ambient protocol and completion](../ModalDistribution/LowerBound/ConstantTotal/RichSeedFamilyProtocol.lean)
· [All-target compiler](../ModalDistribution/LowerBound/ConstantTotal/RichSeedFamilyCompiler.lean)

## All three branches preserve the fast path

| Branch | Same-protocol slow witness | Actual fast-depth-three witness | Executable permission specification |
|---|---|---|---|
| Compulsory hub with a singleton pair intersection | `HubFast.within_two` | `HubFast.fast_three` | `HubFast.Executable.permittedCheck_spec` |
| Exactly two participants, universal quorum | `PairToken.Fast.within_two` | `PairToken.Fast.fast_three` | `PairToken.Fast.Executable.rulesCheck_spec` |
| Double triple intersections | `RichSeedFamilyFast.compiledProtocol_guarantees` | `RichSeedFamilyFast.compiledProtocol_fast_three` | `RichSeedFamilyFast.Executable.rulesCheck_spec` |
| Remaining cases | `EmptySeedFast.within_four` | `EmptySeedFast.fast_three` | `EmptySeedFast.Executable.protocol_check_spec` |

The exceptional pair protocol schedules only the finitely many values
proposed in the input history, so its protected optimum
(`PairToken.Fast.realizableOn_budget`) needs no finite value cover.

The executable depth-four branch uses the empty seed history. Its late
layers are a proposal at depth one, public echoes at depth two, ready
messages at depth three, and slow delivery at depth four. The fresh tag is
one, so the ready symbol is `vote 2` with one payload argument. Its empty
seed-safety predicate is vacuous. The same protocol admits the proposal,
parallel echo layer, and fast delivery at depth three. The pooled
recovery protocol is a separate proof of the arbitrary-value
depth-four upper bound; no executability claim for its noncomputable tag
numbering is needed by this direct branch.

For all branches, the slow target cone satisfies the original
`AfterProposal`, has exactly one actual proposal, uses only its target
quorum, and has sequential authors. Ordinary completion preserves that
proposal and the designated tuple. Each stated fast witness is an
all-live fair execution with one actual proposal and an honest designated
fast cone at depth exactly three. Fast witnesses are not required to
satisfy the additional slow-target `AfterProposal` condition.

The rich-family ready symbol is `vote 3`, and its startup symbol is
`vote 4` with no arguments. Its seed commitment and attestation symbols
remain `vote 0` and `vote 1`, each with one payload argument. Public
proposal, echo, slow-delivery and fast-delivery symbols are unchanged.
The distinctions between these labels are checked in the safety and
executable-equivalence proofs.

## Effective enumeration and its necessary limit

The Boolean history checks terminate with decidable value equality and
finite quorum input. The rich-family branch additionally uses an effective
fresh-value operation and an exact finite environment table. On this
constant-total subclass, `ConstantTotalEnvironmentCertificate.data`
computes that table from participant masks and pairwise quorum
intersections; its `data_spec` covers the full original environment.
It does not use the noncomputable general `ofInstance` construction.

For `Nat` payloads, a fresh value is one more than the maximum of the finite
argument list. With an effective enumeration of the ambient values, finite
hereditary history syntax is effectively enumerable, and filtering it by
the exact Boolean rule test enumerates all permitted histories. An
effective bijective coding transfers this argument to finite strings. A
fresh-value function alone is not an enumeration of the type, and the
semantic `FreshSupply` assumption alone is not a runnable-protocol
certificate.

`PayloadEnumerationObstruction.values_listable` proves a necessary
condition using only protocol locality and proposal freedom. For every
payload, a singleton history proposing that payload is permitted. Reading
the finitely many arguments from any countable cover of permitted histories
therefore gives a countable finite-list cover of the whole value type.
`bool_functions_not_listable` gives an explicit diagonal proof that
`(Nat × Nat) → Bool` has no such cover. Thus a literal history enumerator
cannot exist uniformly for every infinite Lean type, independently of
latency or correctness. This does not obstruct the positive `Nat` result.

[Enumeration obstruction](../ModalDistribution/LowerBound/ConstantTotal/PayloadEnumerationObstruction.lean)
· [Computable full environment table](../ModalDistribution/LowerBound/ConstantTotal/ConstantTotalEnvironmentCertificate.lean)
· [Infinite-family Boolean rules](../ModalDistribution/LowerBound/ConstantTotal/RichSeedFamilyExecutable.lean)
· [Depth-four Boolean rules](../ModalDistribution/LowerBound/ConstantTotal/EmptySeedFastExecutable.lean)

## Remaining scope

These endpoints settle the constant-total, one-quorum-system subcase for
finite alphabets with at least two values and for effectively enumerable
infinite payloads with decidable equality and effective freshness. They do
not establish an infinite-payload cutoff, an infinite-payload compiler, or a
complexity lower bound for arbitrary changing exposure tables. With finite
values those tables have an exact terminating optimizer; see
[changing-exposure-depth.md](changing-exposure-depth.md). They also do not classify
constant non-total correlation with several unrelated learner classes.
The cardinality obstruction answers the literal unrestricted-type demand;
it is not a computational hardness result for finite exposure input.
