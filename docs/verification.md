# Verification and proof map

The protocol constructions listed here are kernel-checked Lean developments.
They include concrete `Protocol` records, their completion proofs, and their
correctness theorems. The driver candidate has a checked obstruction to fair
completion.

## Original communication on the fuse topology

[`OwnVoteWitness.lean`](../ModalDistribution/LowerBound/OwnVoteWitness.lean)
exports `HBB4.OwnVoteRecovery.finiteProtocol_correct`,
`finiteProtocol_hidingCompletion`, and `finite_depth_tight`. For every `B ≥ 1`,
the protocol uses the original restricted `ThyLive` communication schemes and
attains exact depth `B + 3`. Its witness has a live quorum, a unique proposal,
and an actual live observer of that proposal.

The local permissions, ordinary and hiding completion, Agreement, Happy
Termination, and Cascade Termination are checked in
[`OwnVoteRecovery.lean`](../ModalDistribution/LowerBound/OwnVoteRecovery.lean).
The shared retained-hidden-history construction is in
[`HiddenObservation.lean`](../ModalDistribution/LowerBound/HiddenObservation.lean).

## Exposure-based topologies

[`ExposureProtocol.lean`](../ModalDistribution/LowerBound/ExposureProtocol.lean)
contains `Exposure.protocol`, `protocol_correct`, `protocol_covers`, and
`Construction.completion` for arbitrary finite topologies with correlation
`F(Seq(h),a,b)`. `Exposure.exact_witness` in
[`ExposureWitness.lean`](../ModalDistribution/LowerBound/ExposureWitness.lean)
gives exact depth `B + 3` for every value and nonsingleton quorum, with exactly
that quorum live. The environment continues to require coherence and budget
`B` in both prefixes and completions.

## Globally causal correlation

[`EncodedCausalWitness.lean`](../ModalDistribution/LowerBound/EncodedCausalWitness.lean)
exports `EncodedCausal.Witness.exists_protocol`, the full result over any
fixed abstract signature and globally causal correlation. It packages a
correct concrete protocol, coverage of every standard model, `env → EnvOK`,
and exact `B + 3` fair witnesses for every value and nonsingleton quorum.
Neither environment coverage nor the existence premise requires well-formed
histories. `EncodedCausal.completion` checks every permitted prefix extension.

[`CausalProtocol.lean`](../ModalDistribution/LowerBound/CausalProtocol.lean)
contains a concrete compiler on the fixed canonical signature, preserving its
abstract `deliverSlow` symbol. `Causal.protocol_correct`, `completion`, and
`protocol_covers` prove correctness, finite completion, and coverage of every
standard model without requiring that model to be an execution.
`Causal.Witness.fair_exact` in
[`CausalWitness.lean`](../ModalDistribution/LowerBound/CausalWitness.lean)
provides the fair exact `B + 3` witness for every value and nonsingleton quorum.

The environment admits all standard models and closes standard or
single-proposal histories under full-history appends and null layers.
`EnvOK` is always required. Fairness includes full observation and the
model-local termination implications; finite saturation proves those
implications for every completion. Measured executions may have correlation
depth above `B` or fail coherence, as allowed by the literal interface.

[`FixedSignatureEncoding.lean`](../ModalDistribution/LowerBound/FixedSignatureEncoding.lean)
and [`HistoryRelabel.lean`](../ModalDistribution/LowerBound/HistoryRelabel.lean)
check the arity encoding and its preservation of histories, signer identity,
accessibility, sequentiality, possible times, and causal depth.

## Hiding clock and original HBB4

[`ClockProtocol.lean`](../ModalDistribution/LowerBound/ClockProtocol.lean)
exports `PaddedEcho.Clock.correct`, `hiding_completion`, `fair_exact`, and
`attainable`. For every positive budget and `N ≥ 3`, the padded protocol
attains exact depth `N` on the four-participant, two-learner clock topology.
The universal lower bound is `HidingClockExclusion.Finite.delivery_depth`.

[`ClockHBB4Protocol.lean`](../ModalDistribution/LowerBound/ClockHBB4Protocol.lean)
exports `HBB4.Clock.completion`, `correct`, `hiding_completion`, and
`fair_exact`. These instantiate the original historical HBB4 forward rules at
`N = B + 4`; no completion assumption is left as a theorem parameter.
The completion construction is in
[`ClockHBB4Completion.lean`](../ModalDistribution/LowerBound/ClockHBB4Completion.lean).

## Noncausal environment filter

[`FilterProtocol.lean`](../ModalDistribution/LowerBound/FilterProtocol.lean)
exports `PaddedEcho.Filter.correct`, `hiding_completion`, and `fair_exact`.
The three-participant protocol attains any `N ≥ 3`, with a fair good-case
witness for either value. `EnvironmentFilter.protocol_delivery_depth` supplies
the universal exclusion, and `not_globally_causal` checks the relevant limit.

## Zero budget

[`ZeroBudgetCompletion.lean`](../ModalDistribution/LowerBound/ZeroBudgetCompletion.lean)
proves original HBB4 ordinary and hiding completion on any finite topology
with constant total correlation. The concrete `Tri` instance is
`HBB4.ZeroBudget.CompletionConstruction.triProtocol`, with checked
`triProtocol_correct` and `triProtocol_hiding`.

[`AsymmetricProtocol.lean`](../ModalDistribution/LowerBound/AsymmetricProtocol.lean)
contains `Asymmetric.protocol`, `protocol_correct`, `protocol_hiding`,
`env_of_standard`, and `fair_depth_three`. Unbounded-ballot safety,
proposal provenance, and finite recovery from every permitted visible prefix
are proved within the module. The distinguished-value witness has exact depth
three, an honest quorum-only cone, `AfterProposal`, and the Happy Termination
antecedent.

## Driver candidate and vote values

[`DriverCompletion.lean`](../ModalDistribution/LowerBound/DriverCompletion.lean)
proves `HBB4.DriverCandidate.no_protocol`. A permitted two-fuse prefix obliges
a sequential live fuse to cast a value-one rank-zero vote after it has already
cast a value-zero vote. `VoteNE` then requires a higher vote, which the rank
cap forbids. The theorem uses the abstract fair-completion field, not bounded
model checking.

[`FuseVoteValues.lean`](../ModalDistribution/LowerBound/FuseVoteValues.lean)
proves `HBB4.three_vote_values`: among any three voted values on the fuse
topology, two are equal. Its echo-certificate provenance lemma uses only the
backward rules. No fairness premise is needed.
[`CappedVoteSafety.lean`](../ModalDistribution/LowerBound/CappedVoteSafety.lean)
restates the driver conflict lemma using only backward rules, the rank cap,
`EnvOK`, and coherence. Its fuse specialization is `conflict_exposes_fuses`.

[`FuseScheduleLimit.lean`](../ModalDistribution/LowerBound/FuseScheduleLimit.lean)
checks the actual recursive schedule `Y`: `early_delivery_stops_schedule`
combines its noncoverage with the honest exact `B + 3` delivery.

## Build and trust boundary

Run the complete development with the pinned toolchain:

```sh
lake build
```

The root module imports the protocol constructions and
[`AxiomAudit.lean`](../ModalDistribution/AxiomAudit.lean). Executable
`#guard_msgs` blocks check the dependency axioms of the headline results;
they permit only `propext`, `Classical.choice`, and `Quot.sound`.

Validation on 2026-12-02: `lake build` exited successfully (164 jobs).
The source scan found no proof placeholders or custom axiom declarations in
any new module; every new module is reachable from the root import.
Documentation file links and `git diff --check` also passed.

The mathematical validation is the kernel-checked theorem statements and
proofs. Finite Python certificates and SAT searches are separate evidence;
neither supplies an assumption to these protocol constructions.
