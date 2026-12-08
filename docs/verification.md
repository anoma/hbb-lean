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

## Voting obligations judged at the last tuple

[`LocalFairness.lean`](../ModalDistribution/LowerBound/LocalFairness.lean)
defines `HBB4.Local.ForwardRules`: the forward rules of `ThyHBB4C` with the
voting obligations asked only at a participant's last tuple (`Terminal`). It
exports `ForwardRules.of_original` (the original forward rules imply these),
`agreement`, `livenessOne`, and `livenessTwo`.

[`LocalCompletion.lean`](../ModalDistribution/LowerBound/LocalCompletion.lean)
exports `Construction.completion` and `finite_completion` (fair completion on
finite fuse topologies), `localProtocol_correct`, `finiteProtocol_correct`,
`finiteProtocol_depth_bound_proposal` (`B + 3` lower bound), and
`finite_live_exact_witness` (a fair execution with exactly `Q` live at depth
`B + 4`). The completion reuses the `HBB4.Stable` construction through
`seesAll_twice` and `ForwardRules.of_stable`.

[`LocalModal.lean`](../ModalDistribution/LowerBound/LocalModal.lean) states the
same obligations with `↕`, `⇕` and `♢↓` only (`UoOEver`, `ModalForwardRules`),
and `modal_iff` proves them equivalent to the last-tuple rules in models of
`ThyLive` and the environment rules.
[`LocalHiding.lean`](../ModalDistribution/LowerBound/LocalHiding.lean) proves
hiding completion for these rules, for finitely many participants and learners
and an arbitrary type of values: `Hiding.hiding_extension`, `completion`, and
`hidingCompletion` for every topology and correlation satisfying `EnvStable` and
`TickInvariant`; `fuse_completion`, `fuse_hidingCompletion`, `fuse_protocol` and
`finiteProtocol_hidingCompletion` for fuse topologies; `top_completion`,
`top_hidingCompletion` and `top_protocol` for constant total correlation. The
learners are the set `Λ` taken by `Local.ForwardRules`; `CorrectOn` and
`localProtocol_correctOn` state correctness for them.
[`LocalHidingLimit.lean`](../ModalDistribution/LowerBound/LocalHidingLimit.lean)
proves `Hiding.Clock.not_hidingCompletion`: on the threshold clock with threshold
above `B + 4` the same rules have no hiding completion.

[`LocalThreeAcceptors.lean`](../ModalDistribution/LowerBound/LocalThreeAcceptors.lean)
proves that depth `4` is optimal for these rules when no correlation row
changes: `ThreeAcceptors.maxDepth_zero`, `protocol`, `protocol_correctOn`,
`protocol_hiding`, `protocol_covers`, `exact` (fair single-proposal executions
delivering at depth exactly `4`), `lower_bound` (every protocol, two values) and
`tight`. The bound is `one_round_depth_of` in
[`OneRound.lean`](../ModalDistribution/LowerBound/OneRound.lean), which now
assumes only Agreement and `Protocol.SelfCascade`.
[`LocalFuseGap.lean`](../ModalDistribution/LowerBound/LocalFuseGap.lean) proves
`Local.fuse_gap`: on the finite fuse topology with budget `B ≥ 1` the rules need
`B + 4` and the own-vote recovery protocol delivers at `B + 3`.

[`hbb4-local.tex`](hbb4-local.tex) presents this theory in the paper's style,
next to [`hbb4c.tex`](hbb4c.tex) and [`hbb4-stable.tex`](hbb4-stable.tex).

## Ballot recovery with budget one

[`BallotRecovery.lean`](../ModalDistribution/LowerBound/BallotRecovery.lean)
states the backward rules of the BR protocol (`docs/depth-gap.md`, Sections 11.9,
11.12 and 11.13) on a history: `BR.Rules`, with the assumptions on the
environment `BR.Env` (at most one exposure, a never-exposed participant common
to the quorums of learners correlated at the end, a common row that only
shrinks). It exports `no_moverD`, `no_moverT`, `agreement` and
`agreement_events`.
[`BallotRecoveryModel.lean`](../ModalDistribution/LowerBound/BallotRecoveryModel.lean)
exports `ModelEnv`, `ModelEnv.toEnv` and `agreement_model`, the statement in the
shape of `Protocol.Agreement`.

[`BallotRecoveryLiveness.lean`](../ModalDistribution/LowerBound/BallotRecoveryLiveness.lean)
exports the fairness notion `Fair` (the last tuple of a live participant sees
every event-carrying tuple of a live participant), the obligations `Forward`
(asked at the last tuple, for a set of learners), the further assumptions
`EnvL`, and `sup_unique`, `sup_of_delivered`, `livenessTwo` and `livenessOne`.

[`BallotRecoveryCompletion.lean`](../ModalDistribution/LowerBound/BallotRecoveryCompletion.lean)
exports `EnvC` (assumptions that depend on the history only through the exposed
participants; `EnvC.toEnv`, `EnvC.toEnvL`, `EnvC.transfer`), `Distinct`,
`sup_step`, `Good.step`, `rank_lt`, and `completion`: every history satisfying
`Rules` and `EnvC` extends to a fair one meeting the obligations, for given live
participants, learners and visible part. `completion_delivers` and
`completion_delivers_proposal` combine it with the two liveness theorems.

[`BallotRecoveryWitness.lean`](../ModalDistribution/LowerBound/BallotRecoveryWitness.lean)
exports `Witness.rules`, `Witness.env`, `Witness.envL`, `Witness.envC`,
`Witness.fair`, `Witness.forward`, `Witness.fast`, `Witness.slow`,
`Witness.nonvacuous` and `Witness.delivers_from_echoes`: a seven-layer history
satisfying the rules, all assumptions, fairness and the obligations, with both
kinds of delivery certificate; and the completion applied to its first two
layers.

[`BallotRecoveryProtocol.lean`](../ModalDistribution/LowerBound/BallotRecoveryProtocol.lean)
exports `Symbols.toBase`, `rowCorr`, `mkModel`, `EchoRule`, `FairModel`,
`fair_extension`, and the protocol `brProtocol` with `brProtocol_hidingCompletion`,
`brProtocol_correctOn` and `brProtocol_correct`: the rules as a `Protocol` of
`Statement.lean`, for any quorums, common row and topology, with Agreement and
both liveness properties whenever every quorum of a learner in the topology
contains the quorum the rules use.

[`BallotRecoveryFuse.lean`](../ModalDistribution/LowerBound/BallotRecoveryFuse.lean)
instantiates it on the fuse topology with two fuses. It exports
`Fuse.envC_of_envOK`, `Fuse.envOK_of_envC`, `Fuse.protocol`,
`Fuse.protocol_correct`, `Fuse.protocol_hidingCompletion`,
`Fuse.protocol_covers`, `Fuse.depth_bound` (the lower bound applies: depth at
least `4`), `Fuse.exact_witness` (depth exactly `4` in a fair execution), and
over three participants and four values `Fuse.finiteProtocol` and
`Fuse.finite_optimal`, which states the three facts together with the lower
bound for every correct protocol on that topology.

## Ballot recovery with exposures that change no row

The namespace `BRF` (`docs/depth-gap.md`, Section 11.15) repeats the development
for modified rules, two recovery rounds and a direct vote that dies on a
certificate, under assumptions `EnvF` that bound the number of row changes (at
most one) and not the number of exposed participants.

[`BallotRecoveryFree.lean`](../ModalDistribution/LowerBound/BallotRecoveryFree.lean)
exports `prelim`, `DeadD`, `AliveD`, `Sup`, `Fresh`, `Rules`, `EnvF`,
`full_unique`, `stepD`, `stepS`, `no_moverD`, `no_moverT`, `agreement`,
`agreement_events` and `sup_unique`.
[`BallotRecoveryFreeLiveness.lean`](../ModalDistribution/LowerBound/BallotRecoveryFreeLiveness.lean)
exports `Forward`, `sup_of_delivered`, `livenessTwo` and `livenessOne`; fairness
is `BR.Fair`.
[`BallotRecoveryFreeCompletion.lean`](../ModalDistribution/LowerBound/BallotRecoveryFreeCompletion.lean)
exports `EnvF.transfer`, `EnvF.of_envC` (the earlier assumptions are a special
case), `Distinct`, `sup_step`, `Good.step`, `rank_lt`, `completion`,
`completion_delivers` and `completion_delivers_proposal`.
[`BallotRecoveryFreeWitness.lean`](../ModalDistribution/LowerBound/BallotRecoveryFreeWitness.lean)
exports `Witness.nonvacuous`, an eight-layer history with both recovery votes
that satisfies the rules, the assumptions, fairness and the obligations, and
`Witness.delivers_from_echoes`.
[`BallotRecoveryFreeProtocol.lean`](../ModalDistribution/LowerBound/BallotRecoveryFreeProtocol.lean)
exports `brfProtocol`, `brfProtocol_hidingCompletion`, `brfProtocol_correctOn`
and `brfProtocol_correct`.
[`BallotRecoveryFreeFuse.lean`](../ModalDistribution/LowerBound/BallotRecoveryFreeFuse.lean)
exports `Fuse.envF_of`, `Fuse.protocol`, `Fuse.protocol_covers` (over any
participants), `Fuse.depth_bound`, `Fuse.exact_witness`, `Fuse.finite_optimal`
(four participants, one outside every quorum), and for a free member inside the
quorum of `L`: `Fuse.baseX`, `Fuse.TX`, `Fuse.envF_X`, `Fuse.protocolX_correct`,
`Fuse.protocolX_hidingCompletion` and `Fuse.two_exposed`.

## Ballot recovery for `B` row changes

The namespace `BRK` (`docs/depth-gap.md`, Sections 11.16 and 11.17) repeats the
development with `b + 1` direct rounds and `b + 2` recovery rounds, under
assumptions `EnvK` in which a rank of views bounds the number of row changes by
`b + 1`.

[`BallotRecoveryRounds.lean`](../ModalDistribution/LowerBound/BallotRecoveryRounds.lean)
exports `Syms`, `DeadD`, `AliveD`, `Sup`, `Fresh`, `Pin`, `PinS`, `Rules`, `EnvK`,
`echo_clash`, `full_unique`, `dir_before_promise`, `stepD`, `descS`, `stepS`,
`no_moverD`, `no_moverT`, `agreement`, `agreement_events` and `sup_unique`.
[`BallotRecoveryRoundsLiveness.lean`](../ModalDistribution/LowerBound/BallotRecoveryRoundsLiveness.lean)
exports `Forward`, `sup_of_delivered`, `livenessTwo` and `livenessOne`.
[`BallotRecoveryRoundsCompletion.lean`](../ModalDistribution/LowerBound/BallotRecoveryRoundsCompletion.lean)
exports `EnvK.transfer`, `EnvK.of_envF` (one row change is the case `b = 0`),
`Distinct`, `sup_step`, `Good.step`, `rank_lt`, `completion`,
`completion_delivers` and `completion_delivers_proposal`.
[`BallotRecoveryRoundsProtocol.lean`](../ModalDistribution/LowerBound/BallotRecoveryRoundsProtocol.lean)
exports `brkProtocol`, `brkProtocol_hidingCompletion`, `brkProtocol_correctOn`
and `brkProtocol_correct`.
[`BallotRecoveryRoundsFuse.lean`](../ModalDistribution/LowerBound/BallotRecoveryRoundsFuse.lean)
exports, for the fuse topology with `b + 2` fuses, `Fuse.envK_of` (the rank is
`Params.exposed`), `Fuse.protocol`, `Fuse.protocol_correct`,
`Fuse.protocol_hidingCompletion`, `Fuse.protocol_covers`, `Fuse.depth_bound`
(depth at least `b + 4`), `Fuse.exact_witness` (depth exactly `b + 4`), and
`Fuse.finite_optimal b` over `b + 4` participants and values.

## Ballot recovery for learners with several quorums

The namespace `BRM` (`docs/depth-gap.md`, Section 11.18) has a family of quorums
`Qs l` for each learner, one row change, and any number of exposures. A learner
outside the common row at the end must have a least quorum (`EnvM.least`).

[`BallotRecoveryQuorums.lean`](../ModalDistribution/LowerBound/BallotRecoveryQuorums.lean)
exports `EchoQ`, `Fresh`, `RecOK`, `DecOK`, `DeadT`, `AliveD`, `AliveT`, `Sup`,
`DQuorum`, `TData`, `Delivered`, `Rules`, `EnvM`, `EnvM.meet`, `alive_quorum`,
`direct_of_sup`, `full_unique`, `stepD`, `no_moverD`, `stepS`, `stepT`,
`no_moverT`, `agreement`, `agreement_events` and `sup_unique`.
[`BallotRecoveryQuorumsLiveness.lean`](../ModalDistribution/LowerBound/BallotRecoveryQuorumsLiveness.lean)
exports `Forward`, `DecOK.restrict`, `sup_of_delivered`, `livenessTwo` and
`livenessOne`; liveness is for a learner with some live quorum.
[`BallotRecoveryQuorumsCompletion.lean`](../ModalDistribution/LowerBound/BallotRecoveryQuorumsCompletion.lean)
exports `EnvM.transfer`, `EnvM.of_envF` (the assumptions for one quorum per
learner give those for the families of supersets), `Enabled`, `sup_step`,
`Good.step`, `decOK_of_sat`, `rank_lt`, `completion`, `completion_delivers` and
`completion_delivers_proposal`.
[`BallotRecoveryQuorumsProtocol.lean`](../ModalDistribution/LowerBound/BallotRecoveryQuorumsProtocol.lean)
exports `quo`, `brmProtocol`, `brmProtocol_hidingCompletion`,
`brmProtocol_correctOn`, `brmProtocol_correct` and `envOK_of_envM`.
[`BallotRecoveryQuorumsThreshold.lean`](../ModalDistribution/LowerBound/BallotRecoveryQuorumsThreshold.lean)
is the instance on the topology `TH1`: `T`, `row`, `Safe`, `envM_of_safe`,
`safe_of_envOK`, `protocol_correct`, `protocol_hidingCompletion`,
`protocol_covers`, `protocol_envOK`, `exact_witness` (depth exactly `4`),
`two_exposed` and `summary`.

## The rank and the depth of the framework

[`BallotRecoveryDepth.lean`](../ModalDistribution/LowerBound/BallotRecoveryDepth.lean)
(`docs/depth-gap.md`, Section 11.19) exports `BRK.Fewer`, `BRK.Steps`, `BRK.rkC`,
`BRK.EnvK.steps_bound` and `BRK.EnvK.of_steps` (the rank conditions of `EnvK`
hold for some rank exactly when the history is reached by at most `b + 1`
steps), `BRK.steps_of_depthChain`, `BRK.depthLE_of_envK`,
`BRK.brkProtocol_depthLE`, `BRM.depthLE_of_envM`, `BRM.brmProtocol_depthLE`,
`BRM.Threshold.depthLE_one` and `BRM.Threshold.not_depthLE_zero`.

Not proved: anything for a learner with several quorums that leaves the common
row (the bounded checker finds a violation of Cascade Termination there, see
Section 11.18), several quorums with more than one row change, more than one
common row, and the converse of `depthLE_of_envK` for classes of executions.

## Build and trust boundary

Run the complete development with the pinned toolchain:

```sh
lake build
```

The root module imports the protocol constructions and
[`AxiomAudit.lean`](../ModalDistribution/AxiomAudit.lean). Executable
`#guard_msgs` blocks check the dependency axioms of the headline results;
they permit only `propext`, `Classical.choice`, and `Quot.sound`.

Validation on 2026-12-04: `lake build` exited successfully (195 jobs).
The source scan found no proof placeholders or custom axiom declarations in
any new module; every new module is reachable from the root import.
(Documentation file links and `git diff --check` were last checked on
2026-12-02, before the ballot-recovery modules were added.)

The mathematical validation is the kernel-checked theorem statements and
proofs. Finite Python certificates and SAT searches are separate evidence;
neither supplies an assumption to these protocol constructions.
