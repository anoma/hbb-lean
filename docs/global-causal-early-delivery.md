# Early delivery for arbitrary globally causal correlation

For every globally causally monotone correlation function, one protocol satisfying the literal abstract interface delivers at depth `B + 3` on every quorum with two distinct members, for every value. So that interface, whose fairness includes observation of silent participants' events, cannot force `B + 4`.

The full fixed-signature result is kernel-checked as
`EncodedCausal.Witness.exists_protocol` in
[`EncodedCausalWitness.lean`](../ModalDistribution/LowerBound/EarlyDelivery/EncodedCausalWitness.lean).
It supplies a concrete `Protocol`, correctness, finite completion, standard
coverage, and a fair exact `B + 3` witness for every value and nonsingleton
quorum, while preserving the caller's original signature and correlation.
The canonical construction is in
[`CausalProtocol.lean`](../ModalDistribution/LowerBound/EarlyDelivery/CausalProtocol.lean).

This result concerns the literal abstract interface in
[`Statement.lean`](../ModalDistribution/LowerBound/FuseLowerBound/Statement.lean).
Its fairness includes observation of silent participants' events. Its
environment covers every standard model but also admits histories beyond the
coherence or depth budget. Neither `HidingCompletion` nor the reverse
implication `env → Coherent ∧ DepthLE B` is part of this result.

## 1. Quantifiers

Fix finite participant and value/learner sorts, a nonempty participant sort,
a budget `B`, a topology `T`, and a correlation function `κ` that is globally
causally monotone. The relation may inspect the observing participant and the
entire literal prehistory, including event labels and list order. Global
symmetry and transitivity are not assumed.

`EncodedCausal.protocol_covers` proves, for every model `M`,

```text
M.learner = T ∧ corrOf M = κ ∧
EnvOK M ∧ Coherent M ∧ DepthLE M B  →  Proto.env M.
```

There is no execution-validity premise in that implication. Conversely,
`Proto.env M` always implies `EnvOK M`.

If any `EnvOK` model on `(T,κ)` exists, then every learner `l`, value `v`, and
quorum `Q` of `l` with two distinct members has a fair execution containing a
live delivery with:

- a cone using only `Q`;
- every participant sequential in that cone;
- `AfterProposal`;
- exact depth `B + 3`;
- a live quorum, unique proposed value `v`, and an actual live observer of it.

The last three existence statements do not require the measured execution
to satisfy coherence or `DepthLE B` separately from `Proto.env`. That is the
measured class in the original lower-bound interface. Consequently those
hypotheses cannot force every correct protocol to require `B + 4`.

## 2. Fixed canonical vocabulary

Use `BudgetDepth.Rounds.signature V`. The abstract delivery symbol remains
its existing `deliverSlow`. The auxiliary HBB vocabulary reads that atom as
the rank-`B` vote:

```text
auxiliary.voteSymb n = if n = B then deliverSlow else vote n
auxiliary.deliverSlowSymb = vote B.
```

This changes no event tuple or correlation input. The allowed non-null atoms
are proposals, echoes, internal votes at ranks below `B`, and the fixed
abstract delivery at rank `B`. Raw `vote B`, higher ranks, fast delivery, and
malformed argument lists are forbidden.

## 3. Local rules

A prehistory is standard when its model with fixed `T,κ` satisfies `EnvOK`,
coherence, and budget `B`. Standardness does not inspect live designations.
It restricts to every possible time, as checked by `Causal.standard_prefix`.

Let `C(p,h)` be the symmetric-transitive closure of `κ(p,h)`, without adding
reflexivity. Define compatibility of a prospective delivery `(l,v)` to mean:
every already observed delivery `(a,u)` with `C(p,h)(l,a)` has `u = v`.

Every proposal is unrestricted. Echoes observe a same-valued proposal and
obey original echo non-equivocation. Normal votes obey the original HBB
rank-zero or successor prerequisite and original same-participant `VoteNE`.
A normal decision-rank vote also obeys compatibility.

A delivery with a nonstandard strict past has an additional permission:
it may observe a same-valued proposal and satisfy compatibility directly.
Normal voting remains permitted there with its original prerequisites and
the same compatibility guard. No delivery bypasses compatibility.

`Context.Allowed` in
[`CausalRules.lean`](../ModalDistribution/LowerBound/EarlyDelivery/CausalRules.lean)
states these rules on an exact acting world, its strict past, and the fixed
interpretations. This makes locality immediate. `proposal_allowed` proves
free proposals. Causal induction proves proposal provenance for every vote
or delivery, including recovery deliveries.

## 4. Exact environment

`Context.Admissible` is the inductively generated family of histories with
these bases and extension operations:

1. Every standard history is a base.
2. Every history with at most one proposed value is a base.
3. A full-history append preserves admissibility.
4. A parallel layer of null worlds, each with the entire previous history
   as strict past, preserves admissibility.

The protocol environment requires fixed `T,κ`, `EnvOK`, and admissibility.
The single-proposal bases provide honest witnesses; they impose no restriction
on arbitrary standard prefixes with conflicting proposals.

`EnvironmentOperations.envOK_flat` proves preservation of `EnvOK` under the
nonempty full-history layers used here. Global causal monotonicity places a
new final relation below the relation at any newly added world's old full
past. That old possible world supplies the quorum-intersection witness, and
the extension preserves every participant's sequentiality status. Empty null
layers leave the literal history unchanged.

The construction does not assert preservation of coherence or the budget for
arbitrary `κ`.

## 5. Agreement

`Causal.strong` proves a pointwise invariant: at every final observer,
deliveries related by the symmetric-transitive correlation closure have the
same value.

For a standard base, every local past is standard, so all decision atoms are
ordinary rank-`B` votes. The checked conflicting-rank theorem contradicts
opposed values at that rank under budget `B`. Coherence equates the closure
with the original relation.

For a single-proposal base, causal provenance forces every delivered value
to equal that proposed value.

For a full append `t=(p,E,H)`, global causal monotonicity gives
`κ(q,H+t) ⊆ κ(p,H)` at every final observer `q`. Closure preserves inclusion.
Old deliveries therefore agree by the previous invariant, and a new delivery
agrees with relevant old deliveries by its compatibility guard. Null layers
add no deliveries and obey the same inclusion argument.

These cases prove the invariant for every admissible execution. Finally
correlated deliveries are related by the closure at any one observer, giving
`Protocol.Agreement` without a fairness premise.

## 6. Fairness and completion

Canonical fairness comprises restricted `ThyLive`, complete event observation,
and the two model-local termination implications. The semantic implications
are not assumptions of the completion theorem.

`Causal.Construction.saturated_extension` maximizes the finite number of
participant/action pairs already present. Enabled echoes observe a proposal
and require no previous own echo. In a standard history, enabled votes use
final `UoO` and their ordinary prerequisites. In a nonstandard history, an
enabled delivery uses its proposal and compatibility guard.

`enabled_allowed` proves that each enabled action is locally permitted.
A conflicting decision atom would make `UoO` demand a rank above `B`, excluded
by `vote_rank_bound`. This proves the normal delivery compatibility guard.

After each action, two null layers establish restricted `ThyLive` and full
observation. They retain the exact old worlds and preserve sequentiality and
`EnvOK`. Every non-null step makes a missing pair present. Eligibility may
change as correlation changes; the finite maximum argument requires no
monotonicity of eligibility.

At saturation, a standard history satisfies Happy Termination by proposal
provenance and echo/quorum rank induction. A decision vote supplies final
`UoO` for Cascade, starting the target's same rank induction. In a nonstandard
history, provenance supplies the proposal, and the pointwise agreement
invariant supplies the compatibility needed for Cascade. These arguments are
checked in [`CausalLiveness.lean`](../ModalDistribution/LowerBound/EarlyDelivery/CausalLiveness.lean).

`Causal.completion` therefore supplies a fair extension for every permitted,
environment-valid prefix and every chosen set of sequential live participants.
Only those participants add worlds; no proposal is added; the fixed topology
and correlation function are preserved. `Causal.protocol_correct` checks all
three correctness properties of the resulting concrete `Protocol`.

## 7. Exact witness

Choose distinct `q₀,q₁ ∈ Q`. Let `q₀` propose `v` at depth one, every member
of `Q` echo at depth two, and every member vote at ranks `0,…,B` in parallel
layers. Each layer observes the entire preceding history. The rank-`B`
action at `q₁` is the fixed abstract delivery and has depth `B + 3`.

All values are `v`, so every local compatibility guard holds. All participants
are sequential. `GlobalCausalEnvironment.envOK_of_globally_causal` derives
`EnvOK` from the existence of any environment-valid model. The single-proposal
base admits this witness even if its correlation is nonstandard.

Completion with exactly `Q` live retains the measured tuple and its strict
past, all cone properties, and the unique proposal. This is the full theorem
`Causal.Witness.fair_exact`, for every natural budget including zero.

## 8. Encoding within an arbitrary fixed signature

[`FixedSignatureEncoding.lean`](../ModalDistribution/LowerBound/EarlyDelivery/FixedSignatureEncoding.lean)
checks the explicit arity encoding:

```text
Propose(v)    ↦ ⟨σ.proposeSymb,[v]⟩
Deliver(l,v)  ↦ ⟨σ.deliverSymb,[l,v]⟩
Echo(v)       ↦ ⟨σ.proposeSymb,[v,v,v]⟩
Vote_n(l,v)   ↦ ⟨σ.proposeSymb,[l,v] ++ replicate (n+2) v⟩.
```

The argument lengths distinguish these atoms even when the two fixed abstract
symbols coincide. Only these well-formed labels have an asserted inverse.
[`HistoryRelabel.lean`](../ModalDistribution/LowerBound/SyntaxTransport/HistoryRelabel.lean)
checks recursive relabeling, exact membership and signer preservation,
accessibility, sequentiality, hereditary histories, possible times, and causal
depth. Original correlation is evaluated on the corresponding original
encoded prehistory, so no label-independence assumption is introduced.

[`EncodedCausalProtocol.lean`](../ModalDistribution/LowerBound/EarlyDelivery/EncodedCausalProtocol.lean)
transports the complete protocol, including arbitrary-prefix completion.
`protocol_correct`, `completion`, and `protocol_covers` have no assumed
completion or correctness premise. Coverage admits every standard original
model, including models with malformed labels; executions themselves require
well-formed labels. The encoded environment requires fixed `T,κ`, `EnvOK`,
and either standardness or admissibility of the decoded history.

The auxiliary source correlation is `κ` evaluated on the encoded source
prehistory. `EncodedCausal.causallyMonotone`, `standard_decode`, and the
`EnvOK`, coherence, and depth transport lemmas justify the canonical source
construction. Roundtrips are required only on permitted labels. Completion
retains each original tuple, with its literal original strict past.

The target fairness explicitly requires live sequentiality, full observation,
and the two model-local termination implications. `fair_encode` proves them
from the completed canonical execution. The literal interface imposes these
structural requirements without requiring a syntactic transport of `ThyLive`.
`EncodedCausal.Witness.fair_exact` transports the complete good-case witness;
`exists_protocol` packages correctness, all-model standard coverage,
`env → EnvOK`, and every nonsingleton-quorum/value witness. Its existence
premise is any original `EnvOK` model, without a well-formedness, execution,
or coherence restriction.

## 9. Other interfaces

The exposure-based construction in
[`early-delivery-scope.md`](early-delivery-scope.md) has the stronger guarantee
that completions and witnesses remain standard. Its narrower correlation
hypothesis makes sequentiality-preserving layers preserve the budget.

The original-communication fuse construction in
[`own-vote-recovery.md`](own-vote-recovery.md) also has hiding completion.
The globally causal generic compiler deliberately uses full event observation.
With hiding completion, the clock construction in
[`hiding-clock-bound.md`](hiding-clock-bound.md) forces any prescribed depth
`N ≥ 3` at positive budget. Those are different sets of hypotheses.
