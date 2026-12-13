# Verification and proof map

Every result in these notes is a kernel-checked Lean theorem, except the
finite certificates under `audits/` and `tools/`, which are executable
checks. This page maps each claim to its Lean declaration. To verify
everything, run from the repository root:

```sh
lake build
lake exe axiom-audit
```

`lake build` checks every proof. `lake exe axiom-audit` then checks that every
declaration in the library depends only on `propext`, `Classical.choice` and
`Quot.sound`, so it fails on any `sorry` or custom axiom. The finite
certificates and examples are run separately:

```sh
python3 scripts/check-hub-follows.py --fixture audits/hub_follows/counterexample.json
python3 scripts/check-preferred-fast0.py --fixture audits/preferred_fast0/counterexample.json
python3 scripts/check-preferred-fast0.py --fixture audits/preferred_fast0/quorum-counterexample.json
python3 scripts/check-own-compatible.py --fixture audits/own_compatible/recovery.json
python3 audits/crossed_fuses/check.py
python3 audits/crossed_fuses/expand.py
python3 tools/fuse_check/test_gen.py     # needs python-sat
python3 tools/quorum_depth.py            # constant-total quorum formula self-test
lake env lean --run scripts/constant-total-compiler-demo.lean
lake env lean --run scripts/rich-seed-nat-demo.lean
```

The Python commands check fixed, complete certificates and regression cases;
they are evidence about those finite executions, not Lean theorems, and no
Lean proof depends on them. Unless stated otherwise, declaration names below
are relative to `ModalDistribution.LowerBound`; paths starting `LowerBound/`
are relative to `ModalDistribution/`. [depth-gap.md](depth-gap.md) states the
results these declarations prove.

## The fuse topology and the original HBB4 rules


| Issue | Result | Evidence |
|---|---|---|
| Correctness of models of the original HBB4 rules | Agreement and both termination theorems remain valid | `ThyHBB4C.VM` |
| Budgeted slow-delivery depth | At least `B(l) + 4`, assuming only the backward rules | `BudgetDepth.slow_delivery_depth` |
| Exact budgeted witness on the fuse topology | Exact depth `B + 4` for every `B ≥ 1`, with an honest `Q`-only cone and `AfterProposal` | `BudgetDepth.Rounds.finite_exact_witness` |
| Original HBB4 fair completion | **False** already at three participants, four values, two fuses, and budget one; also false for all larger budgets on that same topology | `CompletionCounterexample.not_completion`, `not_completion_of_budget` |
| Finite nonvacuity of the general lower bound | Established by a different, explicitly repaired fairness theory | `HBB4.Stable.finiteProtocol_correct` |
| Fair witness with a live quorum for the repaired theory | Exact depth `B + 4`, with exactly `Q` live, for `B ≥ 1` | `HBB4.Stable.finite_live_exact_witness` |
| Original voting obligations asked only at each participant's own last tuple | Implied by the original forward rules; Agreement and both termination theorems hold; fair completion holds on every finite fuse topology; a fair execution with exactly `Q` live attains `B + 4` | `HBB4.Local.ForwardRules.of_original`, `Local.livenessOne`, `Local.livenessTwo`, `Local.Construction.completion`, `Local.finiteProtocol_correct`, `Local.finite_live_exact_witness` |
| Is the depth of the last-tuple rules optimal? | **Yes when no row changes** (`MaxDepth(L) = 0`), on the three-acceptor class and for two values: no protocol with Agreement, self-cascade for `L` and hiding completion delivers two different values through the two side quorums both below depth 4, and the rules deliver at exactly 4. **No on the finite stable exposure-based class** with budget `B ≥ 1`: the rules need `B + 4`, while frozen-row recovery is correct with hiding completion and attains `B + 3` on every nonsingleton quorum. The label-sensitive matching clock separately forces `B + 4` | `Local.ThreeAcceptors.lower_bound`, `exact`, `tight`, `maxDepth_zero`; `Local.fuse_gap`; `FrozenRecovery.Concrete.protocol_correct`, `goodCase`; `Local.MatchingClock.lower_bound` |
| Hiding completion for those last-tuple obligations | **Yes**, for finitely many participants and learners and any number of proposable values, on every topology whose environment rules survive rule-respecting extensions that expose nobody new and whose correlation ignores null observations: all fuse topologies, and all topologies with constant total correlation. **No** on the threshold clock with threshold above `B + 4` | `Local.Hiding.hidingCompletion`, `fuse_hidingCompletion`, `finiteProtocol_hidingCompletion`, `top_hidingCompletion`, `Local.Hiding.Clock.not_hidingCompletion` |
| General fuse lower bound | `B + 3` after a proposal, for `B ≥ 1` | `fuse_depth_lower_bound_proposal` |
| Question A under the literal abstract `Protocol` definition | **Yes:** `B + 3` is attained by a correct protocol with unconditional finite completion and exactly `Q` live | `HBB4.Early.finite_depth_tight` |
| Question A with the original `ThyLive` communication schemes and `HidingCompletion` | **Yes:** a separate protocol with exact own-vote permission and one recovery rank attains `B + 3` | `HBB4.OwnVoteRecovery.finite_depth_tight`, `finiteProtocol_hidingCompletion` |
| Question B with globally causal correlation, finite sorts, and the original abstract interface | **No:** every such admissible topology has a correct protocol with a fair exact `B + 3` witness for every nonsingleton quorum and value | `EncodedCausal.Witness.exists_protocol`; see [`global-causal-early-delivery.md`](global-causal-early-delivery.md) |
| Question B with globally causal correlation and the additional `HidingCompletion` property | **Yes, for any prescribed depth `N ≥ 3` when `B ≥ 1`:** four participants and two learners suffice, with correlation depth at most one | `HidingClockExclusion.Finite.delivery_depth`, `PaddedEcho.Clock.attainable` |
| Original HBB4 on the clock topology at `N = B + 4` | Original historical forward rules have hiding completion and attain the bound | `HBB4.Clock.correct`, `hiding_completion`, `fair_exact` |
| Question B if global causal monotonicity is omitted and only admissible models must be coherent | **Yes, for any prescribed depth:** correlation can exclude shallow deliveries through `EnvOK` | `EnvironmentFilter.protocol_delivery_depth`, `PaddedEcho.Filter.correct`, `fair_exact` |
| Certificate safety at one rank below the vote threshold | Conflicting rank-`r` certificates force `r + 2` row changes | `CertificateSafety.conflict_certificates_strict_depth` |
| The proposed reduced-rank “hub follows” protocol | Cascade Termination fails with three fuses | Fixed 38-world certificate in `audits/hub_follows/` |
| Original HBB4 hiding completion on the zero-budget three-acceptor topology | Holds for finite sorts and the faithful vocabulary specified in the proof | `HBB4.ZeroBudget.CompletionConstruction.triProtocol_correct`, `triProtocol_hiding` |
| A single depth-three delivery on that zero-budget topology | Possible even with `HidingCompletion`; the protocol treats one value specially | `Asymmetric.protocol_correct`, `protocol_hiding`, `fair_depth_three` |
| The requested one-fuse `B = 0` witness with `AfterProposal` | Impossible at **every** depth, because `Q` is a singleton | `BudgetDepth.no_afterProposal_one_fuse` |


### Voting obligations judged at the last tuple

[`LocalFairness.lean`](../ModalDistribution/LowerBound/HBB4Analysis/LocalFairness.lean)
defines `HBB4.Local.ForwardRules`: the forward rules of `ThyHBB4C` with the
voting obligations asked only at a participant's last tuple (`Terminal`). It
exports `ForwardRules.of_original` (the original forward rules imply these),
`agreement`, `livenessOne`, and `livenessTwo`.

[`LocalCompletion.lean`](../ModalDistribution/LowerBound/HBB4Analysis/LocalCompletion.lean)
exports `Construction.completion` and `finite_completion` (fair completion on
finite fuse topologies), `localProtocol_correct`, `finiteProtocol_correct`,
`finiteProtocol_depth_bound_proposal` (`B + 3` lower bound), and
`finite_live_exact_witness` (a fair execution with exactly `Q` live at depth
`B + 4`). The completion reuses the `HBB4.Stable` construction through
`seesAll_twice` and `ForwardRules.of_stable`.

[`LocalModal.lean`](../ModalDistribution/LowerBound/HBB4Analysis/LocalModal.lean) states the
same obligations with `↕`, `⇕` and `♢↓` only (`UoOEver`, `ModalForwardRules`),
and `modal_iff` proves them equivalent to the last-tuple rules in models of
`ThyLive` and the environment rules.
[`LocalHiding.lean`](../ModalDistribution/LowerBound/HBB4Analysis/LocalHiding.lean) proves
hiding completion for these rules, for finitely many participants and learners
and an arbitrary type of values: `Hiding.hiding_extension`, `completion`, and
`hidingCompletion` for every topology and correlation satisfying `EnvStable` and
`TickInvariant`; `fuse_completion`, `fuse_hidingCompletion`, `fuse_protocol` and
`finiteProtocol_hidingCompletion` for fuse topologies; `top_completion`,
`top_hidingCompletion` and `top_protocol` for constant total correlation. The
learners are the set `Λ` taken by `Local.ForwardRules`; `CorrectOn` and
`localProtocol_correctOn` state correctness for them.
[`LocalHidingLimit.lean`](../ModalDistribution/LowerBound/Clocks/LocalHidingLimit.lean)
proves `Hiding.Clock.not_hidingCompletion`: on the threshold clock with threshold
above `B + 4` the same rules have no hiding completion.

[`LocalThreeAcceptors.lean`](../ModalDistribution/LowerBound/HBB4Analysis/LocalThreeAcceptors.lean)
proves that depth `4` is optimal for these rules when no correlation row
changes: `ThreeAcceptors.maxDepth_zero`, `protocol`, `protocol_correctOn`,
`protocol_hiding`, `protocol_covers`, `exact` (fair single-proposal executions
delivering at depth exactly `4`), `lower_bound` (every protocol, two values) and
`tight`. The bound is `one_round_depth_of` in
[`OneRound.lean`](../ModalDistribution/LowerBound/FuseLowerBound/OneRound.lean), which
assumes only Agreement and `Protocol.SelfCascade`.
[`LocalFuseGap.lean`](../ModalDistribution/LowerBound/HBB4Analysis/LocalFuseGap.lean) proves
`Local.fuse_gap`: on the finite fuse topology with budget `B ≥ 1` the rules need
`B + 4` and the own-vote recovery protocol delivers at `B + 3`.

[`hbb4-local.tex`](hbb4-local.tex) presents this theory in the paper's style,
next to [`hbb4c.tex`](hbb4c.tex) and [`hbb4-stable.tex`](hbb4-stable.tex).


### Original communication on the fuse topology

[`OwnVoteWitness.lean`](../ModalDistribution/LowerBound/Recovery/OwnVoteWitness.lean)
exports `HBB4.OwnVoteRecovery.finiteProtocol_correct`,
`finiteProtocol_hidingCompletion`, and `finite_depth_tight`. For every `B ≥ 1`,
the protocol uses the original restricted `ThyLive` communication schemes and
attains exact depth `B + 3`. Its witness has a live quorum, a unique proposal,
and an actual live observer of that proposal.

The local permissions, ordinary and hiding completion, Agreement, Happy
Termination, and Cascade Termination are checked in
[`OwnVoteRecovery.lean`](../ModalDistribution/LowerBound/Recovery/OwnVoteRecovery.lean).
The shared retained-hidden-history construction is in
[`HiddenObservation.lean`](../ModalDistribution/LowerBound/FiniteHistories/HiddenObservation.lean).


### Exposure-based topologies

[`ExposureProtocol.lean`](../ModalDistribution/LowerBound/EarlyDelivery/ExposureProtocol.lean)
contains `Exposure.protocol`, `protocol_correct`, `protocol_covers`, and
`Construction.completion` for arbitrary finite topologies with correlation
`F(Seq(h),a,b)`. `Exposure.exact_witness` in
[`ExposureWitness.lean`](../ModalDistribution/LowerBound/EarlyDelivery/ExposureWitness.lean)
gives exact depth `B + 3` for every value and nonsingleton quorum, with exactly
that quorum live. The environment continues to require coherence and budget
`B` in both prefixes and completions.


### Globally causal correlation

[`EncodedCausalWitness.lean`](../ModalDistribution/LowerBound/EarlyDelivery/EncodedCausalWitness.lean)
exports `EncodedCausal.Witness.exists_protocol`, the full result over any
fixed abstract signature and globally causal correlation. It packages a
correct concrete protocol, coverage of every standard model, `env → EnvOK`,
and exact `B + 3` fair witnesses for every value and nonsingleton quorum.
Neither environment coverage nor the existence premise requires well-formed
histories. `EncodedCausal.completion` checks every permitted prefix extension.

[`CausalProtocol.lean`](../ModalDistribution/LowerBound/EarlyDelivery/CausalProtocol.lean)
contains a concrete compiler on the fixed canonical signature, preserving its
abstract `deliverSlow` symbol. `Causal.protocol_correct`, `completion`, and
`protocol_covers` prove correctness, finite completion, and coverage of every
standard model without requiring that model to be an execution.
`Causal.Witness.fair_exact` in
[`CausalWitness.lean`](../ModalDistribution/LowerBound/EarlyDelivery/CausalWitness.lean)
provides the fair exact `B + 3` witness for every value and nonsingleton quorum.

The environment admits all standard models and closes standard or
single-proposal histories under full-history appends and null layers.
`EnvOK` is always required. Fairness includes full observation and the
model-local termination implications; finite saturation proves those
implications for every completion. Measured executions may have correlation
depth above `B` or fail coherence, as allowed by the literal interface.

[`FixedSignatureEncoding.lean`](../ModalDistribution/LowerBound/EarlyDelivery/FixedSignatureEncoding.lean)
and [`HistoryRelabel.lean`](../ModalDistribution/LowerBound/SyntaxTransport/HistoryRelabel.lean)
check the arity encoding and its preservation of histories, signer identity,
accessibility, sequentiality, possible times, and causal depth.


### Hiding clock and original HBB4

[`ClockProtocol.lean`](../ModalDistribution/LowerBound/Clocks/ClockProtocol.lean)
exports `PaddedEcho.Clock.correct`, `hiding_completion`, `fair_exact`, and
`attainable`. For every positive budget and `N ≥ 3`, the padded protocol
attains exact depth `N` on the four-participant, two-learner clock topology.
The universal lower bound is `HidingClockExclusion.Finite.delivery_depth`.

[`ClockHBB4Protocol.lean`](../ModalDistribution/LowerBound/Clocks/ClockHBB4Protocol.lean)
exports `HBB4.Clock.completion`, `correct`, `hiding_completion`, and
`fair_exact`. These instantiate the original historical HBB4 forward rules at
`N = B + 4`; no completion assumption is left as a theorem parameter.
The completion construction is in
[`ClockHBB4Completion.lean`](../ModalDistribution/LowerBound/Clocks/ClockHBB4Completion.lean).


### Noncausal environment filter

[`FilterProtocol.lean`](../ModalDistribution/LowerBound/Clocks/FilterProtocol.lean)
exports `PaddedEcho.Filter.correct`, `hiding_completion`, and `fair_exact`.
The three-participant protocol attains any `N ≥ 3`, with a fair good-case
witness for either value. `EnvironmentFilter.protocol_delivery_depth` supplies
the universal exclusion, and `not_globally_causal` checks the relevant limit.


### Zero budget

[`ZeroBudgetCompletion.lean`](../ModalDistribution/LowerBound/HBB4Analysis/ZeroBudgetCompletion.lean)
proves original HBB4 ordinary and hiding completion on any finite topology
with constant total correlation. The concrete `Tri` instance is
`HBB4.ZeroBudget.CompletionConstruction.triProtocol`, with checked
`triProtocol_correct` and `triProtocol_hiding`.

[`AsymmetricProtocol.lean`](../ModalDistribution/LowerBound/HBB4Analysis/AsymmetricProtocol.lean)
contains `Asymmetric.protocol`, `protocol_correct`, `protocol_hiding`,
`env_of_standard`, and `fair_depth_three`. Unbounded-ballot safety,
proposal provenance, and finite recovery from every permitted visible prefix
are proved within the module. The distinguished-value witness has exact depth
three, an honest quorum-only cone, `AfterProposal`, and the Happy Termination
antecedent.


### Driver candidate and vote values

[`DriverCompletion.lean`](../ModalDistribution/LowerBound/HBB4Analysis/DriverCompletion.lean)
proves `HBB4.DriverCandidate.no_protocol`. A permitted two-fuse prefix obliges
a sequential live fuse to cast a value-one rank-zero vote after it has already
cast a value-zero vote. `VoteNE` then requires a higher vote, which the rank
cap forbids. The theorem uses the abstract fair-completion field, not bounded
model checking.

[`FuseVoteValues.lean`](../ModalDistribution/LowerBound/HBB4Analysis/FuseVoteValues.lean)
proves `HBB4.three_vote_values`: among any three voted values on the fuse
topology, two are equal. Its echo-certificate provenance lemma uses only the
backward rules. No fairness premise is needed.
[`CappedVoteSafety.lean`](../ModalDistribution/LowerBound/HBB4Analysis/CappedVoteSafety.lean)
restates the driver conflict lemma using only backward rules, the rank cap,
`EnvOK`, and coherence. Its fuse specialization is `conflict_exposes_fuses`.

[`FuseScheduleLimit.lean`](../ModalDistribution/LowerBound/EarlyDelivery/FuseScheduleLimit.lean)
checks the actual recursive schedule `Y`: `early_delivery_stops_schedule`
combines its noncoverage with the honest exact `B + 3` delivery.


### Crossed fuses and static voting orders

| Model or protocol family | Checked result | Source |
|---|---|---|
| Original five learners, unrestricted proposal authors, standard budget one | `CrossedFuseHiding.simultaneous_exposure` gives a standard prefix with both fuses exposed at final time. `not_hiding` excludes every protocol enforcing both standard coverage and the budget on all admitted models, with full `ThyLive`. It uses no delivery rule. | [CrossedFuseHiding.lean](../ModalDistribution/LowerBound/HBB4Analysis/CrossedFuseHiding.lean) |
| Seven learners, with two new self-correlated learners requiring a sequential signer from `{f1,f2}` and from `{s}` | `CrossedFuseStable.environment_iff` characterizes the exposure restriction. The last-tuple protocol has hiding completion and fair depth-five central deliveries with one realized central row change. Frozen-row recovery on the same topology has fair depth-four central deliveries for every value, also with exactly one realized central row change. The all-participant fast-path echo prerequisite fails at every possible time. | [CrossedFuseStable.lean](../ModalDistribution/LowerBound/HBB4Analysis/CrossedFuseStable.lean) · [Concrete.Crossed.exact_one_change](../ModalDistribution/LowerBound/Recovery/FrozenRecoveryCrossed.lean) |
| Rank-based rules with compulsory same-rank voting precedence in every quorum that can support the delivery certificate | `OrderedCertificateDepth.early_certificate_depth` gives depth at least `B + 4` for an observer of the rank-`B − 1` certificate. This theorem assumes the HBB4 echo/vote prerequisites. | [OrderedCertificateDepth.lean](../ModalDistribution/LowerBound/HBB4Analysis/OrderedCertificateDepth.lean) |

For the five-learner voting-order candidate, 498 stored two-value traces cover all `3 × 19⁴ = 390,963` strict partial orders. Each violates Cascade Termination. The traces have at most 17 recorded events; expansion onto six participants gives actual deliveries and terminal observations with at most 27 worlds. The expanded verifier checks all three restricted Knowledge bodies for each live signer, all-time quorum intersections, and every learner's realized depth. Pointwise same-signer inclusion implies both outer Knowledge schemes for arbitrary learner lists. The coverage calculation needs only Python's standard library. A separate pinned ten-event regression refutes the proposed direct-echo rank-zero delivery when the existing voting obligations still require rank one for transfer. These executable checks concern the specified rules. [Audit, trace format, and SAT replay](../audits/crossed_fuses/README.md) · [Pinned regression tests](../tools/fuse_check/test_gen.py)


## Ballot recovery (the BR rules)

These are the Lean developments of [depth-gap.md](depth-gap.md), Section 15,
from the `impossibility` branch. The files are in
`ModalDistribution/LowerBound/BallotRecovery/`.

### Ballot recovery with budget one

[`BallotRecovery.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecovery.lean)
states the backward rules of the BR protocol (`docs/depth-gap.md`, Sections 15.4,
15.7 and 15.8) on a history: `BR.Rules`, with the assumptions on the
environment `BR.Env` (at most one exposure, a never-exposed participant common
to the quorums of learners correlated at the end, a common row that only
shrinks). It exports `no_moverD`, `no_moverT`, `agreement` and
`agreement_events`.
[`BallotRecoveryModel.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryModel.lean)
exports `ModelEnv`, `ModelEnv.toEnv` and `agreement_model`, the statement in the
shape of `Protocol.Agreement`.

[`BallotRecoveryLiveness.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryLiveness.lean)
exports the fairness notion `Fair` (the last tuple of a live participant sees
every event-carrying tuple of a live participant), the obligations `Forward`
(asked at the last tuple, for a set of learners), the further assumptions
`EnvL`, and `sup_unique`, `sup_of_delivered`, `livenessTwo` and `livenessOne`.

[`BallotRecoveryCompletion.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryCompletion.lean)
exports `EnvC` (assumptions that depend on the history only through the exposed
participants; `EnvC.toEnv`, `EnvC.toEnvL`, `EnvC.transfer`), `Distinct`,
`sup_step`, `Good.step`, `rank_lt`, and `completion`: every history satisfying
`Rules` and `EnvC` extends to a fair one meeting the obligations, for given live
participants, learners and visible part. `completion_delivers` and
`completion_delivers_proposal` combine it with the two liveness theorems.

[`BallotRecoveryWitness.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryWitness.lean)
exports `Witness.rules`, `Witness.env`, `Witness.envL`, `Witness.envC`,
`Witness.fair`, `Witness.forward`, `Witness.fast`, `Witness.slow`,
`Witness.nonvacuous` and `Witness.delivers_from_echoes`: a seven-layer history
satisfying the rules, all assumptions, fairness and the obligations, with both
kinds of delivery certificate; and the completion applied to its first two
layers.

[`BallotRecoveryProtocol.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryProtocol.lean)
exports `Symbols.toBase`, `rowCorr`, `mkModel`, `EchoRule`, `FairModel`,
`fair_extension`, and the protocol `brProtocol` with `brProtocol_hidingCompletion`,
`brProtocol_correctOn` and `brProtocol_correct`: the rules as a `Protocol` of
`Statement.lean`, for any quorums, common row and topology, with Agreement and
both liveness properties whenever every quorum of a learner in the topology
contains the quorum the rules use.

[`BallotRecoveryFuse.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryFuse.lean)
instantiates it on the fuse topology with two fuses. It exports
`Fuse.envC_of_envOK`, `Fuse.envOK_of_envC`, `Fuse.protocol`,
`Fuse.protocol_correct`, `Fuse.protocol_hidingCompletion`,
`Fuse.protocol_covers`, `Fuse.depth_bound` (the lower bound applies: depth at
least `4`), `Fuse.exact_witness` (depth exactly `4` in a fair execution), and
over three participants and four values `Fuse.finiteProtocol` and
`Fuse.finite_optimal`, which states the three facts together with the lower
bound for every correct protocol on that topology.

### Ballot recovery with exposures that change no row

The namespace `BRF` (`docs/depth-gap.md`, Section 15.10) repeats the development
for modified rules, two recovery rounds and a direct vote that dies on a
certificate, under assumptions `EnvF` that bound the number of row changes (at
most one) and not the number of exposed participants.

[`BallotRecoveryFree.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryFree.lean)
exports `prelim`, `DeadD`, `AliveD`, `Sup`, `Fresh`, `Rules`, `EnvF`,
`full_unique`, `stepD`, `stepS`, `no_moverD`, `no_moverT`, `agreement`,
`agreement_events` and `sup_unique`.
[`BallotRecoveryFreeLiveness.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryFreeLiveness.lean)
exports `Forward`, `sup_of_delivered`, `livenessTwo` and `livenessOne`; fairness
is `BR.Fair`.
[`BallotRecoveryFreeCompletion.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryFreeCompletion.lean)
exports `EnvF.transfer`, `EnvF.of_envC` (the earlier assumptions are a special
case), `Distinct`, `sup_step`, `Good.step`, `rank_lt`, `completion`,
`completion_delivers` and `completion_delivers_proposal`.
[`BallotRecoveryFreeWitness.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryFreeWitness.lean)
exports `Witness.nonvacuous`, an eight-layer history with both recovery votes
that satisfies the rules, the assumptions, fairness and the obligations, and
`Witness.delivers_from_echoes`.
[`BallotRecoveryFreeProtocol.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryFreeProtocol.lean)
exports `brfProtocol`, `brfProtocol_hidingCompletion`, `brfProtocol_correctOn`
and `brfProtocol_correct`.
[`BallotRecoveryFreeFuse.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryFreeFuse.lean)
exports `Fuse.envF_of`, `Fuse.protocol`, `Fuse.protocol_covers` (over any
participants), `Fuse.depth_bound`, `Fuse.exact_witness`, `Fuse.finite_optimal`
(four participants, one outside every quorum), and for a free member inside the
quorum of `L`: `Fuse.baseX`, `Fuse.TX`, `Fuse.envF_X`, `Fuse.protocolX_correct`,
`Fuse.protocolX_hidingCompletion` and `Fuse.two_exposed`.

### Ballot recovery for `B` row changes

The namespace `BRK` (`docs/depth-gap.md`, Sections 15.11 and 15.12) repeats the
development with `b + 1` direct rounds and `b + 2` recovery rounds, under
assumptions `EnvK` in which a rank of views bounds the number of row changes by
`b + 1`.

[`BallotRecoveryRounds.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryRounds.lean)
exports `Syms`, `DeadD`, `AliveD`, `Sup`, `Fresh`, `Pin`, `PinS`, `Rules`, `EnvK`,
`echo_clash`, `full_unique`, `dir_before_promise`, `stepD`, `descS`, `stepS`,
`no_moverD`, `no_moverT`, `agreement`, `agreement_events` and `sup_unique`.
[`BallotRecoveryRoundsLiveness.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryRoundsLiveness.lean)
exports `Forward`, `sup_of_delivered`, `livenessTwo` and `livenessOne`.
[`BallotRecoveryRoundsCompletion.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryRoundsCompletion.lean)
exports `EnvK.transfer`, `EnvK.of_envF` (one row change is the case `b = 0`),
`Distinct`, `sup_step`, `Good.step`, `rank_lt`, `completion`,
`completion_delivers` and `completion_delivers_proposal`.
[`BallotRecoveryRoundsProtocol.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryRoundsProtocol.lean)
exports `brkProtocol`, `brkProtocol_hidingCompletion`, `brkProtocol_correctOn`
and `brkProtocol_correct`.
[`BallotRecoveryRoundsFuse.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryRoundsFuse.lean)
exports, for the fuse topology with `b + 2` fuses, `Fuse.envK_of` (the rank is
`Params.exposed`), `Fuse.protocol`, `Fuse.protocol_correct`,
`Fuse.protocol_hidingCompletion`, `Fuse.protocol_covers`, `Fuse.depth_bound`
(depth at least `b + 4`), `Fuse.exact_witness` (depth exactly `b + 4`), and
`Fuse.finite_optimal b` over `b + 4` participants and values.

### Ballot recovery for learners with several quorums

The namespace `BRM` (`docs/depth-gap.md`, Section 15.13) has a family of quorums
`Qs l` for each learner, one row change, and any number of exposures. A learner
outside the common row at the end must have a least quorum (`EnvM.least`).

[`BallotRecoveryQuorums.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryQuorums.lean)
exports `EchoQ`, `Fresh`, `RecOK`, `DecOK`, `DeadT`, `AliveD`, `AliveT`, `Sup`,
`DQuorum`, `TData`, `Delivered`, `Rules`, `EnvM`, `EnvM.meet`, `alive_quorum`,
`direct_of_sup`, `full_unique`, `stepD`, `no_moverD`, `stepS`, `stepT`,
`no_moverT`, `agreement`, `agreement_events` and `sup_unique`.
[`BallotRecoveryQuorumsLiveness.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryQuorumsLiveness.lean)
exports `Forward`, `DecOK.restrict`, `sup_of_delivered`, `livenessTwo` and
`livenessOne`; liveness is for a learner with some live quorum.
[`BallotRecoveryQuorumsCompletion.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryQuorumsCompletion.lean)
exports `EnvM.transfer`, `EnvM.of_envF` (the assumptions for one quorum per
learner give those for the families of supersets), `Enabled`, `sup_step`,
`Good.step`, `decOK_of_sat`, `rank_lt`, `completion`, `completion_delivers` and
`completion_delivers_proposal`.
[`BallotRecoveryQuorumsProtocol.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryQuorumsProtocol.lean)
exports `quo`, `brmProtocol`, `brmProtocol_hidingCompletion`,
`brmProtocol_correctOn`, `brmProtocol_correct` and `envOK_of_envM`.
[`BallotRecoveryQuorumsThreshold.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryQuorumsThreshold.lean)
is the instance on the topology `TH1`: `T`, `row`, `Safe`, `envM_of_safe`,
`safe_of_envOK`, `protocol_correct`, `protocol_hidingCompletion`,
`protocol_covers`, `protocol_envOK`, `exact_witness` (depth exactly `4`),
`two_exposed` and `summary`.

### The rank and the depth of the framework

[`BallotRecoveryDepth.lean`](../ModalDistribution/LowerBound/BallotRecovery/BallotRecoveryDepth.lean)
(`docs/depth-gap.md`, Section 15.14) exports `BRK.Fewer`, `BRK.Steps`, `BRK.rkC`,
`BRK.EnvK.steps_bound` and `BRK.EnvK.of_steps` (the rank conditions of `EnvK`
hold for some rank exactly when the history is reached by at most `b + 1`
steps), `BRK.steps_of_depthChain`, `BRK.depthLE_of_envK`,
`BRK.brkProtocol_depthLE`, `BRM.depthLE_of_envM`, `BRM.brmProtocol_depthLE`,
`BRM.Threshold.depthLE_one` and `BRM.Threshold.not_depthLE_zero`.

Not proved: anything for a learner with several quorums that leaves the common
row (the bounded checker finds a violation of Cascade Termination there, see
Section 15.13), several quorums with more than one row change, more than one
common row, and the converse of `depthLE_of_envK` for classes of executions.

## Frozen-row recovery and the combined protocol

Fix `B = r + 1`. Frozen-row recovery supplies one rule set for finite participant and learner/value types. For a fixed topology and correlation, the protocol has the standard environment at budget `B`, the original restricted `ThyLive`, and hiding completion under two environmental hypotheses. `Concrete.EnvStable` requires preservation of the standard environment by any history that keeps previously sequential participants sequential. `Local.Hiding.TickInvariant` requires that a parallel layer of null observations preserve correlation. In a nonempty such environment, each value and each quorum with distinct proposer and deliverer admits a fair execution with exactly that quorum live, one actual proposal world, and a slow delivery at depth `B + 3`. The delivery cone is honest and quorum-only, and satisfies `AfterProposal`. This is an existential schedule for each fixed value and quorum. [Protocol](../ModalDistribution/LowerBound/Recovery/FrozenRecovery.lean) · [Exact witness and scope](../ModalDistribution/LowerBound/Recovery/FrozenRecoveryEnvironment.lean)

The names below are relative to `ModalDistribution.LowerBound.HBB4.FrozenRecovery` except where indicated.

| Claim | Lean declaration | Source |
|---|---|---|
| Two observed conflicting decision-rank votes fix the correlated class at all later observers. A quorum of seals nominates the value of any normal decision in that class. | `frozen_class`, `handoff_iff_decided` | [FrozenRecoverySafety.lean](../ModalDistribution/LowerBound/Recovery/FrozenRecoverySafety.lean) |
| Concrete local permissions, certificate interpretation and Agreement for the external delivery atom | `Concrete.Permitted`, `safetyVM`, `agreement` in `Concrete` | [FrozenRecoveryProtocol.lean](../ModalDistribution/LowerBound/Recovery/FrozenRecoveryProtocol.lean) |
| Recoverable tags and the complete finite list of auxiliary actions | `Concrete.finiteCode`, `Concrete.mem_actions` | [FrozenRecoveryActions.lean](../ModalDistribution/LowerBound/Recovery/FrozenRecoveryActions.lean) |
| Dissemination of event labels and actual quorums, Happy Termination and Cascade Termination | `Concrete.Progress.disseminate`, `live_quorum_cert`, `livenessOne`, `livenessTwo` | [FrozenRecoveryLiveness.lean](../ModalDistribution/LowerBound/Recovery/FrozenRecoveryLiveness.lean) |
| Every admissible finite prefix extends under an arbitrary legal choice of live participants and visible old worlds. New worlds are live-authored, add no proposal and see only permitted old worlds. | `Concrete.completion`, `Concrete.protocol`, `Concrete.hidingCompletion` | [FrozenRecoveryCompletion.lean](../ModalDistribution/LowerBound/Recovery/FrozenRecoveryCompletion.lean) |
| One fixed protocol before all learner/value/quorum choices, exact environment equality, full `ThyLive`, hiding completion and every good-case witness | `Concrete.exists_protocol`, `exists_protocol_of_exposure` | [FrozenRecoveryOptimality.lean](../ModalDistribution/LowerBound/Recovery/FrozenRecoveryOptimality.lean) |
| A concrete `Protocol.Correct` with an explicit slow-delivery atom | `Concrete.protocol_correct`, `Concrete.no_fast` | [FrozenRecovery.lean](../ModalDistribution/LowerBound/Recovery/FrozenRecovery.lean) |
| Exact good-case depth on the constructed protocol itself, with one admitted seed model | `Concrete.goodCase`, using `Concrete.Witness.fair_exact` | [FrozenRecoveryEnvironment.lean](../ModalDistribution/LowerBound/Recovery/FrozenRecoveryEnvironment.lean) · [FrozenRecoveryWitness.lean](../ModalDistribution/LowerBound/Recovery/FrozenRecoveryWitness.lean) |
| Original last-tuple stability implies the new stability hypothesis when correlation depends on observer identity and the set of sequential participants | `Concrete.EnvironmentTransfer.of_exposure`, `tick_of_exposure` | [FrozenRecoveryEnvironment.lean](../ModalDistribution/LowerBound/Recovery/FrozenRecoveryEnvironment.lean) |

The finite fuse lower bound gives a matching worst-topology lower bound of `B + 3` in the exposure-based stable class. For the broader class of history-sensitive correlations there is a different answer. At the matching threshold `N = B + 4`, the last-tuple HBB4 protocol itself has full correctness, hiding completion and a fair exact witness for each of two values. Its correlation inspects the external delivery atom and its depth. Every hiding-completable competitor covering the standard environments and implying `EnvOK` needs at least `B + 4` for the specified quorum-only honest delivery after a proposal. `Local.MatchingClock.correct`, `hiding_completion`, `fair_exact`, `lower_bound`. [LocalMatchingClock.lean](../ModalDistribution/LowerBound/Clocks/LocalMatchingClock.lean)


The combined headline theorem is
`HBB4.HeterogeneousRecovery.Pooled.Run.exists_protocol_of_deliveryInvariant`.
One protocol supports arbitrary proposed values, a finite protected learner
pool, separate budgets and the original fast path. It preserves the original
raw environment, has ordinary and hiding completion, and implies the original
restricted `ThyLive`. Its good slow witness for `a` has depth
`max(1,B(a))+3`, for every value and every nonsingleton quorum/designated deliverer.
Fast agreement and cascade keep the original source `seqQuorum` premise.
The theorem assumes original scheduling stability, null invariance, nonempty
standard environment, and invariance under the specified slow-label recoding.
[Full quantifiers and proof](combined-recovery.md)

All names in this table start with `ModalDistribution.LowerBound.`.


| Requirement | Checked declaration | Source |
|---|---|---|
| Non-exposure, delivery-independent correlations | `HBB4.FrozenRecovery.Concrete.DeliveryInvariant.invariant_of_mask`, `goodCaseProtocol` | [FrozenRecoveryDeliveryInvariant.lean](../ModalDistribution/LowerBound/Recovery/FrozenRecoveryDeliveryInvariant.lean) |
| Individual budgets, finite protected learners and arbitrary input values in one fixed protocol; original environment, hiding and fast contracts | `HBB4.HeterogeneousRecovery.Pooled.Run.exists_protocol_of_deliveryInvariant`, `exists_protocol_of_exposure` | [HeterogeneousPooledRecovery.lean](../ModalDistribution/LowerBound/Recovery/HeterogeneousPooledRecovery.lean) |
| Actual finite value support for every enabled action, including recovery and fast actions | `HBB4.HeterogeneousRecovery.Pooled.permitted_value` | [HeterogeneousPooledProvenance.lean](../ModalDistribution/LowerBound/Recovery/HeterogeneousPooledProvenance.lean) |
| Hiding extension with no new proposals; finite enumeration only over protected learners and actual old proposal values | `HBB4.HeterogeneousRecovery.Pooled.Run.completionOfExecutionStable`, `hidingOfExecutionStable` | [HeterogeneousPooledCompletion.lean](../ModalDistribution/LowerBound/Recovery/HeterogeneousPooledCompletion.lean) |
| Exact single-proposal witness in the original environment | `HBB4.HeterogeneousRecovery.Pooled.Witness.goodCase_of_executionStable` | [HeterogeneousPooledWitness.lean](../ModalDistribution/LowerBound/Recovery/HeterogeneousPooledWitness.lean) |
| Unchanged fast backward condition, historical fast forwarding, fast/slow and fast/fast Agreement, cascade and all-live fast termination | `HBB4.HeterogeneousRecovery.Pooled.FastGuarantees`, `Run.protocol_fastGuarantees` | [HeterogeneousPooledFastContracts.lean](../ModalDistribution/LowerBound/Recovery/HeterogeneousPooledFastContracts.lean) |
| Genuine fast deliveries alongside the measured slow event in the same fair execution | `HBB4.HeterogeneousRecovery.Pooled.Run.allLive_both` | [HeterogeneousPooledAllLive.lean](../ModalDistribution/LowerBound/Recovery/HeterogeneousPooledAllLive.lean) |
| A budget-1 learner correlated with arbitrarily larger advertised budgets | `HBB4.HeterogeneousRecovery.Concrete.Crossed.paired_witnesses` | [HeterogeneousRecoveryCrossed.lean](../ModalDistribution/LowerBound/Recovery/HeterogeneousRecoveryCrossed.lean) |
| Matching clock lies in the original generic stability-and-tick class, excludes B+3 and attains B+4 with the same GoodCase predicate | `HBB4.Local.MatchingClock.genericEnvStable`, `tickInvariant`, `no_goodCase`, `not_deliveryInvariant`, `protocol_goodCase` | [MatchingClockStability.lean](../ModalDistribution/LowerBound/Clocks/MatchingClockStability.lean) |
| Protocol family retains the entire domain of HBB4CLocal, improving only under the explicit sufficient conditions | `HBB4.UniversalRecovery.exists_protocol_everywhere`, `exists_protocol_constant` | [UniversalRecovery.lean](../ModalDistribution/LowerBound/Recovery/UniversalRecovery.lean) |
| Concrete non-exposure instance with arbitrary natural values, two learners and different budgets | `HBB4.HeterogeneousRecovery.Pooled.NaturalExample.all_inputs`, `not_exposure` | [HeterogeneousPooledExample.lean](../ModalDistribution/LowerBound/Recovery/HeterogeneousPooledExample.lean) |


## The optimum of one topology and its uncomputability

The exact objective and the finite-history criterion are explained in
[topology-depth.md](topology-depth.md); the halting reductions in
[effective-topology-depth.md](effective-topology-depth.md) and
[delivery-invariant-depth.md](delivery-invariant-depth.md). Undecidability
follows from these reductions together with the classical halting theorem,
which is an external premise.

| Claim | Checked declaration | Source |
|---|---|---|

| Exact per-instance minimax characterization, no protocol variable in the finite-history reply test | `TopologyDepth.Synthesis.iff_protocol`, `optimum_of_exposure` | [TopologyDepthSynthesis.lean](../ModalDistribution/LowerBound/TopologyOptimum/TopologyDepthSynthesis.lean) |
| Exposure-based stable budget-one topology with instance optimum two and one actual row change | `TopologyDepth.Star.Exposure.optimum_two`, `exact_change`, `environment_eq` | [TopologyDepthExposure.lean](../ModalDistribution/LowerBound/TopologyOptimum/TopologyDepthExposure.lean) |
| Zero-budget star: exact two, every exact depth at least two, full correctness and hiding | `TopologyDepth.Star.exact`, `at_depth`, `correct`, `hidingCompletion`, `zero` | [ZeroBudgetStar.lean](../ModalDistribution/LowerBound/TopologyOptimum/ZeroBudgetStar.lean) |
| Zero-budget instance minimum is 2, 3 or 4; full two-out-of-three minimax is exactly 4 | `TopologyDepth.Synthesis.Zero.optimum`, `tri_optimum_four` | [TopologyDepthZero.lean](../ModalDistribution/LowerBound/TopologyOptimum/TopologyDepthZero.lean) |
| Value symmetry of executions, environment and fairness | `TopologyDepth.Permutation.star` | [TopologyDepthSymmetry.lean](../ModalDistribution/LowerBound/TopologyOptimum/TopologyDepthSymmetry.lean) |
| Original all-target `B+4` upper bound at every constant budget | `TopologyDepth.Synthesis.HBB4CLocal.upper` | [TopologyDepthLocalUpper.lean](../ModalDistribution/LowerBound/TopologyOptimum/TopologyDepthLocalUpper.lean) |
| Fixed finite family, uniform original premises, arbitrary-protocol depth-five exclusion | `HistoryOptimalityObstruction.Finite.stable`, `tickInvariant`, `seed`, `lower_bound` | [HistoryOptimalityObstruction.lean](../ModalDistribution/LowerBound/Uncomputability/HistoryOptimalityObstruction.lean) |
| Total correlation evaluator; no finite history-height cutoff | `HistoryOptimalityObstruction.Computable.correlationb_eq_true`, `finite_cutoff` | [HistoryOptimalityComputable.lean](../ModalDistribution/LowerBound/Uncomputability/HistoryOptimalityComputable.lean) |
| Exact success/optimum equivalence; effective compiler's finite-prefix equivalence | `HistoryOptimalityObstruction.Finite.optimum_five_iff`, `earlyPrefix_iff_none` | [HistoryOptimalityReduction.lean](../ModalDistribution/LowerBound/Uncomputability/HistoryOptimalityReduction.lean) |
| Exact three/five classification, with an explicit echo protocol in the non-success case | `HistoryOptimalityObstruction.Finite.Three.realizable_iff`, `optimum_three_iff` | [HistoryOptimalityThree.lean](../ModalDistribution/LowerBound/Uncomputability/HistoryOptimalityThree.lean) |
| Finite binary machine interpreter, exact halting reduction and executable certified bounds | `HistoryOptimalityObstruction.Machines.optimum_five_iff_halts`, `optimum_three_iff_not_halts`, `bounds_correct`, `loop_not_halts` | [HistoryOptimalityMachines.lean](../ModalDistribution/LowerBound/Uncomputability/HistoryOptimalityMachines.lean) |
| Non-success upper bound also retains original fast contracts | `HistoryOptimalityObstruction.Finite.fast_upper_of_none` | [HistoryOptimalityFast.lean](../ModalDistribution/LowerBound/Uncomputability/HistoryOptimalityFast.lean) |
| No pointwise best effective bounds for a noneffective target function | `DepthBoundSelection.no_least_upper`, `no_greatest_lower` | [DepthBoundSelection.lean](../ModalDistribution/LowerBound/Uncomputability/DepthBoundSelection.lean) |
| Exact crossed-topology and principal-topology minima | `TopologyDepth.Crossed.optimum_four`, `TopologyDepth.Principal.optimum_three` | [CrossedTopologyOptimum.lean](../ModalDistribution/LowerBound/TopologyOptimum/CrossedTopologyOptimum.lean), [PrincipalTopologyOptimum.lean](../ModalDistribution/LowerBound/TopologyOptimum/PrincipalTopologyOptimum.lean) |
| Fast-enabled star with arbitrary values and individual budgets, exact original environment, all targets at two | `HubFast.Star.combined_budget`, `actual_fast` | [HubFastStar.lean](../ModalDistribution/LowerBound/TopologyOptimum/HubFastStar.lean) |
| Same protocol on exposure star, with one actual row change and depth two | `HubFast.Exposure.combined`, `exact_change` | [HubFastExposure.lean](../ModalDistribution/LowerBound/TopologyOptimum/HubFastExposure.lean) |
| Executable permission tests, action execution and replay with preservation proofs | `HubFast.Executable.permittedCheck_spec`, `perform_spec`, `replay_preserves` | [HubFastExecutable.lean](../ModalDistribution/LowerBound/TopologyOptimum/HubFastExecutable.lean) |
| Original budgeted exposure environment depends only on sequentiality | `ExposureProfileEnvironment.environment_iff_same_sequential` | [ExposureProfileEnvironment.lean](../ModalDistribution/LowerBound/ExposureCorrelation/ExposureProfileEnvironment.lean) |
| Literal finite table input and exact executable environment check | `ExposureProfileEnvironment.fromRows_spec`, `finite_environment_spec` | [ExposureProfileEnvironment.lean](../ModalDistribution/LowerBound/ExposureCorrelation/ExposureProfileEnvironment.lean) |
| Exact all-target fuse optimum at every positive budget | `TopologyDepth.Fuse.finite_optimum` | [FuseTopologyOptimum.lean](../ModalDistribution/LowerBound/TopologyOptimum/FuseTopologyOptimum.lean) |
| At most participants × depth distinct worlds in an honest cone | `HonestConeFinite.distinct_worlds_bound_of_cap` | [HonestConeFinite.lean](../ModalDistribution/LowerBound/SyntaxTransport/HonestConeFinite.lean) |
| Every bounded test satisfies invariance, stability and null invariance | `InvariantHistoryOptimality.invariant`, `stable`, `tickInvariant` | [InvariantHistoryOptimality.lean](../ModalDistribution/LowerBound/Uncomputability/InvariantHistoryOptimality.lean) |
| Total executable invariant correlation on raw prehistories | `InvariantHistoryOptimality.Computable.correlationb_eq_true` | [InvariantHistoryComputable.lean](../ModalDistribution/LowerBound/Uncomputability/InvariantHistoryComputable.lean) |
| Matching arbitrary-protocol lower bounds three and four | `InvariantHistoryOptimality.Lower.lower_three`, `lower_four` | [InvariantHistoryLower.lean](../ModalDistribution/LowerBound/Uncomputability/InvariantHistoryLower.lean) |
| One explicit repeated-echo protocol attaining every target within three in the no-hit case | `InvariantHistoryOptimality.upper_three` | [InvariantHistoryUpper.lean](../ModalDistribution/LowerBound/Uncomputability/InvariantHistoryUpper.lean) |
| Exact three/four reduction and c.e. compiler search equivalence | `InvariantHistoryOptimality.Computable.Machines.optimum_three_iff_not_halts`, `optimum_four_iff_halts`, `earlyPair_iff_not_halts` | [InvariantHistoryMachines.lean](../ModalDistribution/LowerBound/Uncomputability/InvariantHistoryMachines.lean) |
| Certified bounded-simulation intervals and bounded-query obstruction | `InvariantHistoryOptimality.Computable.Machines.bounds_correct`, `InvariantHistoryOptimality.Computable.finite_cutoff_optimum_gap` | [InvariantHistoryMachines.lean](../ModalDistribution/LowerBound/Uncomputability/InvariantHistoryMachines.lean) |
| Every binary input restriction admits three, but full optimum is four | `PayloadHistoryClock.Values.binary_restrictions_do_not_determine_optimum` | [PayloadPairUpper.lean](../ModalDistribution/LowerBound/Uncomputability/PayloadPairUpper.lean) |
| Payload counterexample is not exposure-only | `PayloadHistoryClock.Values.Scope.not_exposure` | [PayloadValueScope.lean](../ModalDistribution/LowerBound/Uncomputability/PayloadValueScope.lean) |
| Total executable three-payload correlation | `PayloadHistoryClock.Values.Computable.correlationb_eq_true` | [PayloadValueComputable.lean](../ModalDistribution/LowerBound/Uncomputability/PayloadValueComputable.lean) |
| Noninjective compression can change exposure; not a separation of exposure optima | `ValueRelabelObstruction.Compression.correlation_changes` | [ValueRelabelObstruction.lean](../ModalDistribution/LowerBound/ExposureCorrelation/ValueRelabelObstruction.lean) |


## Finite exposure tables

[changing-exposure-depth.md](changing-exposure-depth.md) gives the exact
search, [optimal-fast-witness.md](optimal-fast-witness.md) the depth-three fast
witness, and [payload-target-cutoff.md](payload-target-cutoff.md) the payload
cutoff.

| Claim | Checked declaration | Source |
|---|---|---|

| Original cap feasibility equals finite acceptance | `ChangingExposureOptimum.select_iff_realizableOn` | [ChangingExposureOptimum.lean](../ModalDistribution/LowerBound/ExposureOptimum/ChangingExposureOptimum.lean) |
| Successful exact search with original universal lower bound | `ChangingExposureOptimum.synthesize_optimum` | [ChangingExposureOptimum.lean](../ModalDistribution/LowerBound/ExposureOptimum/ChangingExposureOptimum.lean) |
| One optimal protocol with all original fast contracts | `ChangingExposureOptimum.Fast.synthesize_optimal_protocol` | [ChangingExposureOptimumFast.lean](../ModalDistribution/LowerBound/ExposureOptimum/ChangingExposureOptimumFast.lean) |
| Actual returned protocol's execution and action checkers | `ChangingExposureOptimum.Fast.rulesCheck_spec`; `perform_spec` | [ChangingExposureOptimumExecutable.lean](../ModalDistribution/LowerBound/ExposureOptimum/ChangingExposureOptimumExecutable.lean) |
| Equality with the finite-history criterion of topology-depth.md | `ChangingExposureOptimum.synthesized_depth_eq_original`; `known_depth` | [ChangingExposureOriginalScore.lean](../ModalDistribution/LowerBound/ExposureOptimum/ChangingExposureOriginalScore.lean) |
| Completeness from every original correct hiding protocol | `ChangingExposureOptimumComplete.complete` | [ChangingExposureOptimumComplete.lean](../ModalDistribution/LowerBound/ExposureOptimum/ChangingExposureOptimumComplete.lean) |
| Original hiding completion of generated fast rules | `GuardedLearnerFast.protocol_hiding` | [GuardedLearnerFastProtocol.lean](../ModalDistribution/LowerBound/GuardedRecovery/GuardedLearnerFastProtocol.lean) |
| Original five fast contracts | `GuardedLearnerFast.protocol_fastGuarantees` | [GuardedLearnerFastProtocol.lean](../ModalDistribution/LowerBound/GuardedRecovery/GuardedLearnerFastProtocol.lean) |
| Finite graph and search size bounds | Checked enumeration lemmas | [ChangingExposureSearchSize.lean](../ModalDistribution/LowerBound/ExposureOptimum/ChangingExposureSearchSize.lean) |
| Exact original optimum, original contracts, executable rules and depth-three fast run in one protocol | `ChangingExposureStartupOptimum.synthesize_optimal_protocol` | [ChangingExposureStartupOptimum.lean](../ModalDistribution/LowerBound/ExposureOptimum/ChangingExposureStartupOptimum.lean) |
| Exact unique-proposal, specified-author honest fast cone | `ChangingExposureStartupOptimum.fast_three`; `FastWithin` | [ChangingExposureStartupOptimum.lean](../ModalDistribution/LowerBound/ExposureOptimum/ChangingExposureStartupOptimum.lean) |
| Actual returned protocol execution/action evaluator | `ChangingExposureStartupOptimum.rulesCheck_spec`; `perform_spec` | [ChangingExposureStartupOptimum.lean](../ModalDistribution/LowerBound/ExposureOptimum/ChangingExposureStartupOptimum.lean) |
| Enrichment preserves all continuation checks | `FiniteContinuationEnrichment.enrich` | [FiniteContinuationEnrichment.lean](../ModalDistribution/LowerBound/ContinuationKernel/FiniteContinuationEnrichment.lean) |
| Path projection between different anchor graphs | `FiniteContinuationProjection.Tracking.path`; `guard_of_projection` | [FiniteContinuationProjection.lean](../ModalDistribution/LowerBound/ContinuationKernel/FiniteContinuationProjection.lean) |
| Initial announcements satisfy the full continuation guard | `FiniteContinuationStartup.guard_of_initial_avoiders` | [FiniteContinuationStartup.lean](../ModalDistribution/LowerBound/ContinuationKernel/FiniteContinuationStartup.lean) |
| Every rejected guard has a bounded opposing-seed witness | `FiniteContinuationKernel.rejected_seed` | [FiniteContinuationCounterexample.lean](../ModalDistribution/LowerBound/ContinuationKernel/FiniteContinuationCounterexample.lean) |
| Pair checks suffice for one fixed family under changing rows | `FiniteContinuationPairChecks.checks_of_pairs` | [FiniteContinuationPairChecks.lean](../ModalDistribution/LowerBound/ContinuationKernel/FiniteContinuationPairChecks.lean) |
| Proposal knowledge meets every correlated protected quorum at an admitted profile | `ProposalKnowledgeFootprint.exposure_quorum_hits` | [ProposalKnowledgeFootprint.lean](../ModalDistribution/LowerBound/ConstantTotal/ProposalKnowledgeFootprint.lean) |
| No oracle in the exact finite feasibility test | `ConstantTotalOptimum.select_iff_realizable`; `SeedProtectedOptimum.select_iff_realizableOn` | [ConstantTotalOptimum.lean](../ModalDistribution/LowerBound/ConstantTotal/ConstantTotalOptimum.lean), [SeedProtectedOptimum.lean](../ModalDistribution/LowerBound/SeedSearch/SeedProtectedOptimum.lean) |
| Successful output by four and minimality against all protocols and all caps | `SeedProtectedOptimum.synthesize_optimum` | [SeedProtectedOptimumBounds.lean](../ModalDistribution/LowerBound/SeedSearch/SeedProtectedOptimumBounds.lean) |
| Exact original environment at arbitrary individual budgets equals the zero-budget environment on total correlation | `ConstantTotalOptimum.environment_eq_zero` | [ConstantTotalOptimumBounds.lean](../ModalDistribution/LowerBound/ConstantTotal/ConstantTotalOptimumBounds.lean) |
| Finite candidate syntax covers every bounded honest witness family | `FiniteSeedSyntax.finite_candidates` | [FiniteSeedSyntax.lean](../ModalDistribution/LowerBound/SyntaxTransport/FiniteSeedSyntax.lean) |
| Full protocol transport through both normalization bijections | `HistoryAutomorphismTransport.realizable_transport`; `EventLabelProtocolTransport.realizable_transport` | [HistoryAutomorphismTransport.lean](../ModalDistribution/LowerBound/SyntaxTransport/HistoryAutomorphismTransport.lean), [EventLabelProtocolTransport.lean](../ModalDistribution/LowerBound/SyntaxTransport/EventLabelProtocolTransport.lean) |
| Exact finite compiler tests and their necessity for arbitrary extensions | `ExposureSeedFiniteTest.checks_of_extension`; `SeedReady.Executable.parametersCheck_spec` | [ExposureSeedFiniteTest.lean](../ModalDistribution/LowerBound/ContinuationKernel/ExposureSeedFiniteTest.lean), [SeedReadyExecutable.lean](../ModalDistribution/LowerBound/SeedCompiler/SeedReadyExecutable.lean) |
| Executable pruning retains every target and all compiler conditions | `SeedWitnessPruning.conditions` | [SeedWitnessPruning.lean](../ModalDistribution/LowerBound/SeedSearch/SeedWitnessPruning.lean) |
| Exact recursive counts of candidate tuples, assignments and full search ledger | `SeedSearchSize.assignments_length`; `searchLedger_length` | [SeedSearchSize.lean](../ModalDistribution/LowerBound/SeedSearch/SeedSearchSize.lean) |
| A budget-zero learner has the same exposure row at every admitted history | `ZeroBudgetExposureRows.row_eq_empty` | [ZeroBudgetExposureRows.lean](../ModalDistribution/LowerBound/ExposureCorrelation/ZeroBudgetExposureRows.lean) |
| A computable number of distinct payloads decides feasibility at each depth | `SelectedPayloadCutoff.iff_full`; `testPayloads_iff_full` | [SelectedPayloadCutoff.lean](../ModalDistribution/LowerBound/PayloadCutoff/SelectedPayloadCutoff.lean) |
| Explicit size of the payload cutoff | `FiniteUnaryExtractionSize.cutoff_eq_exactBound`; `cutoff_le_powerBound` | [FiniteUnaryExtractionSize.lean](../ModalDistribution/LowerBound/PayloadCutoff/FiniteUnaryExtractionSize.lean) |
| The reduced search computes the same optimum and returns the same protocol | `PayloadCutoffSearch.check_spec`; `firstCap_optimum`; `rawSynthesize_eq`; `synthesize_eq` | [PayloadCutoffSearch.lean](../ModalDistribution/LowerBound/PayloadCutoff/PayloadCutoffSearch.lean) |


## Constant total correlation with one quorum system

[constant-total-classification.md](constant-total-classification.md) gives the
quorum formula, [triple-quorum-lower.md](triple-quorum-lower.md) its depth-four
lower bound, [countable-constant-total-compiler.md](countable-constant-total-compiler.md)
the executable compiler, and [infinite-payload-results.md](infinite-payload-results.md)
the infinite-payload results. [remaining-questions-results.md](remaining-questions-results.md)
answers the questions in [final-optimality-questions.md](final-optimality-questions.md).

| Claim | Checked declaration | Source |
|---|---|---|
| The quorum formula equals the original optimum for finite payloads and any individual budgets | `DepthThreeClassification.depthCheck_optimum`; `depthCheck_optimum_budget`; `depthCheck_eq_firstOn` | [DepthThreeClassification.lean](../ModalDistribution/LowerBound/ConstantTotal/DepthThreeClassification.lean) |
| The same formula for `Nat` and other payload types with a fresh-value operation; equality with every finite payload type of at least two values | `InfinitePayloadDepthClassification.depthCheck_optimum_budget`; `nat_optimum`; `finite_payload_equality` | [InfinitePayloadDepthClassification.lean](../ModalDistribution/LowerBound/ConstantTotal/InfinitePayloadDepthClassification.lean) |
| Depth three forces a compulsory hub or two common participants in every three quorums | `TripleQuorumLower.cap_three_boundary` | [TripleQuorumLower.lean](../ModalDistribution/LowerBound/ConstantTotal/TripleQuorumLower.lean) |
| Individual budgets do not change the environment under constant total correlation | `ConstantTotalOptimum.environment_eq_zero` | [ConstantTotalOptimumBounds.lean](../ModalDistribution/LowerBound/ConstantTotal/ConstantTotalOptimumBounds.lean) |
| One optimal protocol in every branch, with all original contracts and a depth-three fast run | `ConstantTotalOptimalProtocol.synthesize_optimal_protocol` | [ConstantTotalOptimalProtocol.lean](../ModalDistribution/LowerBound/ConstantTotal/ConstantTotalOptimalProtocol.lean) |
| Executable selector with an exact permission checker | `ConstantTotalRuleCompiler.compile`; `compile_spec` | [ConstantTotalSelectedProtocol.lean](../ModalDistribution/LowerBound/ConstantTotal/ConstantTotalSelectedProtocol.lean) |
| The infinite safety guard reduces to finitely many payloads plus one fresh value | `RichSeedFamilySafety.safeCheck_spec` | [RichSeedFamilySafety.lean](../ModalDistribution/LowerBound/ConstantTotal/RichSeedFamilySafety.lean) |
| Restricting the joint learner/payload type can raise the optimum from 2 to 3 | `PayloadDomainRestriction.restriction_exact` | [PayloadDomainRestrictionExact.lean](../ModalDistribution/LowerBound/ConstantTotal/PayloadDomainRestrictionExact.lean) |
| No protocol for an arbitrary infinite payload type has computably enumerable permitted histories | `PayloadEnumerationObstruction.no_enumerable_protocol`; `bool_functions_not_listable` | [PayloadEnumerationObstruction.lean](../ModalDistribution/LowerBound/ConstantTotal/PayloadEnumerationObstruction.lean) |
