# Verification and proof map

## Update 09: finite payload-target cutoff

For each candidate depth, a computable number of distinct scored payloads
suffices for full-target feasibility in the same finite exposure instance.
The reduced depth search computes the original optimum and returns exactly
the preceding optimal fast protocol. Correctness, allowed proposals,
learner identifiers and the original environment still range over the full
ambient value type. Two-payload sufficiency and the exact infinite-payload
compiler remain open.
[Formula, runnable search, checked proofs and remaining questions](payload-target-cutoff.md)

The following update sections retain their historical scopes.

## Update 08: exact finite optimum with a one-proposal fast witness

The actual returned protocol now has an honest all-live fast delivery at
depth three, for every specified proposer, receiver, protected learner and
payload. The slow optimum, original environment and budget function are
unchanged. Only exposure-only binary/infinite-value sufficiency remains open.
[Construction and remaining issue](optimal-fast-witness.md)

All declaration names below start with `ModalDistribution.LowerBound.`.

| Requirement | Checked declaration | Source |
|---|---|---|
| Exact original optimum, original contracts, executable rules and depth-three fast run in one protocol | `ChangingExposureStartupOptimum.synthesize_optimal_protocol` | [ChangingExposureStartupOptimum.lean](../ModalDistribution/LowerBound/ChangingExposureStartupOptimum.lean) |
| Exact unique-proposal, specified-author honest fast cone | `ChangingExposureStartupOptimum.fast_three`; `FastWithin` | [ChangingExposureStartupOptimum.lean](../ModalDistribution/LowerBound/ChangingExposureStartupOptimum.lean) |
| Actual returned protocol execution/action evaluator | `ChangingExposureStartupOptimum.rulesCheck_spec`; `perform_spec` | [ChangingExposureStartupOptimum.lean](../ModalDistribution/LowerBound/ChangingExposureStartupOptimum.lean) |
| Enrichment preserves all continuation checks | `FiniteContinuationEnrichment.enrich` | [FiniteContinuationEnrichment.lean](../ModalDistribution/LowerBound/FiniteContinuationEnrichment.lean) |
| Path projection between different anchor graphs | `FiniteContinuationProjection.Tracking.path`; `guard_of_projection` | [FiniteContinuationProjection.lean](../ModalDistribution/LowerBound/FiniteContinuationProjection.lean) |
| Initial announcements satisfy the full continuation guard | `FiniteContinuationStartup.guard_of_initial_avoiders` | [FiniteContinuationStartup.lean](../ModalDistribution/LowerBound/FiniteContinuationStartup.lean) |
| Every rejected guard has a bounded opposing-seed witness | `FiniteContinuationKernel.rejected_seed` | [FiniteContinuationCounterexample.lean](../ModalDistribution/LowerBound/FiniteContinuationCounterexample.lean) |
| Pair checks suffice for one fixed family under changing rows | `FiniteContinuationPairChecks.checks_of_pairs` | [FiniteContinuationPairChecks.lean](../ModalDistribution/LowerBound/FiniteContinuationPairChecks.lean) |
| Proposal knowledge meets every correlated protected quorum at an admitted profile | `ProposalKnowledgeFootprint.exposure_quorum_hits` | [ProposalKnowledgeFootprint.lean](../ModalDistribution/LowerBound/ProposalKnowledgeFootprint.lean) |

```sh
lake build
python3 scripts/check-update-08.py
```

[Update-08 build record](verification-run-update-08.txt) ·
[Update-08 source and documentation audit](verification-source-update-08.json)

The earlier update sections below record their historical scopes.


## Update 07: exact synthesis for changing exposure rows

All finite exposure tables are covered under original stability and a
nonempty original environment. Values and participants are finite; learner
budgets and the protected list remain individual and unchanged. The exact
search, universal lower bound, concrete fast protocol and actual executable
permission checker are checked. Binary/infinite-value sufficiency and a
general one-proposal fast depth-three witness remain open.
[Formula and scope](changing-exposure-depth.md)

All declaration names below start with `ModalDistribution.LowerBound.`.

| Requirement | Checked declaration | Source |
|---|---|---|
| Original cap feasibility equals finite acceptance | `ChangingExposureOptimum.select_iff_realizableOn` | [ChangingExposureOptimum.lean](../ModalDistribution/LowerBound/ChangingExposureOptimum.lean) |
| Successful exact search with original universal lower bound | `ChangingExposureOptimum.synthesize_optimum` | [ChangingExposureOptimum.lean](../ModalDistribution/LowerBound/ChangingExposureOptimum.lean) |
| One optimal protocol with all original fast contracts | `ChangingExposureOptimum.Fast.synthesize_optimal_protocol` | [ChangingExposureOptimumFast.lean](../ModalDistribution/LowerBound/ChangingExposureOptimumFast.lean) |
| Actual returned protocol's execution and action checkers | `ChangingExposureOptimum.Fast.rulesCheck_spec`; `perform_spec` | [ChangingExposureOptimumExecutable.lean](../ModalDistribution/LowerBound/ChangingExposureOptimumExecutable.lean) |
| Equality with the earlier topology score | `ChangingExposureOptimum.synthesized_depth_eq_original`; `known_depth` | [ChangingExposureOriginalScore.lean](../ModalDistribution/LowerBound/ChangingExposureOriginalScore.lean) |
| Completeness from every original correct hiding protocol | `ChangingExposureOptimumComplete.complete` | [ChangingExposureOptimumComplete.lean](../ModalDistribution/LowerBound/ChangingExposureOptimumComplete.lean) |
| Original hiding completion of generated fast rules | `GuardedLearnerFast.protocol_hiding` | [GuardedLearnerFastProtocol.lean](../ModalDistribution/LowerBound/GuardedLearnerFastProtocol.lean) |
| Original five fast contracts | `GuardedLearnerFast.protocol_fastGuarantees` | [GuardedLearnerFastContracts.lean](../ModalDistribution/LowerBound/GuardedLearnerFastContracts.lean) |
| Finite graph and search size bounds | Checked enumeration lemmas | [ChangingExposureSearchSize.lean](../ModalDistribution/LowerBound/ChangingExposureSearchSize.lean) |

```sh
lake build
lake build ModalDistribution.LowerBound.ChangingExposureOptimumExecutable
python3 scripts/check-update-07.py
```

[Update-07 build record](verification-run-update-07.txt) ·
[Update-07 source and documentation audit](verification-source-update-07.json)

The earlier update sections below record their historical scopes.

## Update 06: exact synthesis with fixed protected exposure rows

The exact finite optimizer now permits changing unprotected rows. Zero
budgets on protected learners suffice even when other budgets are positive.
A finite scope check recognizes the more general case of fixed protected
rows and fixed rows related to them. The actual returned protocol attains
the original protected optimum with the original environment, hiding,
`ThyLive`, `FastGuarantees` and depth-three fast witnesses. General changing
protected rows and exposure-only binary sufficiency remain open.
[Algorithm, strict extension example and proofs](protected-exposure-depth.md)

The protocol constructions listed here are kernel-checked Lean developments.
They include concrete `Protocol` records, their completion proofs, and their
correctness theorems. The driver candidate has a checked obstruction to fair
completion.

All names below start with `ModalDistribution.LowerBound.`.

| Requirement | Checked declaration | Source |
|---|---|---|
| Exact optimizer and fast compiler under the scoped check | `ProtectedExposureSynthesis.checked_rows` | [ProtectedExposureSynthesis.lean](../ModalDistribution/LowerBound/ProtectedExposureSynthesis.lean) |
| Automatic case with zero protected budgets | `ProtectedExposureSynthesis.protected_zero` | [ProtectedExposureSynthesis.lean](../ModalDistribution/LowerBound/ProtectedExposureSynthesis.lean) |
| Finite scope test equivalent to the row condition | `SeedClassScopedRowsCheck.check_spec` | [SeedClassScopedRowsCheck.lean](../ModalDistribution/LowerBound/SeedClassScopedRowsCheck.lean) |
| Unchanged original environment after reducing only protected budgets | `SeedClass.Scoped.environment_eq_reduced` | [SeedClassScopedBounds.lean](../ModalDistribution/LowerBound/SeedClassScopedBounds.lean) |
| Original arbitrary-protocol feasibility equals finite acceptance | `SeedClassScopedOptimum.select_iff_realizableOn` | [SeedClassScopedOptimum.lean](../ModalDistribution/LowerBound/SeedClassScopedOptimum.lean) |
| Actual returned fast protocol, witnesses and local evaluator | `SeedClassScopedOptimumSearch.Fast.compiled`; `compiled_fast_three`; `perform_spec` | [SeedClassScopedOptimumFast.lean](../ModalDistribution/LowerBound/SeedClassScopedOptimumFast.lean) |
| Checked instance outside the all-rows-fixed class | `ProtectedExposureExecution.scoped_passes`; `not_fixed_rows` | [ProtectedExposureExecution.lean](../ModalDistribution/LowerBound/ProtectedExposureExecution.lean) |
| Seed completion tests reduce to exact cone pairs | `SeedPairLocality.checks_of_pairs`; `pairs_of_extension` | [SeedPairLocality.lean](../ModalDistribution/LowerBound/SeedPairLocality.lean) |

```sh
lake build
lake build ModalDistribution.LowerBound.ProtectedExposureExecution
python3 scripts/check-update-06.py
```

[Update-06 build record](verification-run-update-06.txt) ·
[Update-06 source and documentation audit](verification-source-update-06.json)

## Update 05: exact synthesis for fixed admitted exposure rows

The finite admitted-profile check selects the new exact synthesis class.
Every zero-budget exposure instance passes; non-total relations and empty
rows are supported. Positive advertised budgets and the original correlation
program remain unchanged. The actual search output parameterizes one protocol
with optimal original slow targets, `Local.CorrectOn`, hiding completion,
original `ThyLive`, `FastGuarantees`, and specified-author honest depth-three
fast witnesses. General changing admitted rows and exposure-only binary
sufficiency remain unresolved.
[Statement, algorithm and proof](static-exposure-depth.md)

All names in this table start with `ModalDistribution.LowerBound.`.

| Requirement | Checked declaration | Source |
|---|---|---|
| Automatic finite-code optimizer with original and fast guarantees | `StaticExposureSynthesis.checked_rows`; `zero_budget` | [StaticExposureSynthesis.lean](../ModalDistribution/LowerBound/StaticExposureSynthesis.lean) |
| Exact executable scope test | `SeedClassFixedRowsCheck.check_iff_fixedRows`; `check_of_zero` | [SeedClassFixedRowsCheck.lean](../ModalDistribution/LowerBound/SeedClassFixedRowsCheck.lean) |
| Same original environment with realized row depth zero | `SeedClass.environment_eq_zero`; `upper_four` | [SeedClassBounds.lean](../ModalDistribution/LowerBound/SeedClassBounds.lean) |
| Original arbitrary-protocol cap feasibility equals finite acceptance | `SeedClassOptimum.complete`; `select_iff_realizableOn` | [SeedClassOptimum.lean](../ModalDistribution/LowerBound/SeedClassOptimum.lean) |
| Search succeeds by four and returns a globally minimal cap | `SeedClassOptimum.synthesize_optimum` | [SeedClassOptimumBounds.lean](../ModalDistribution/LowerBound/SeedClassOptimumBounds.lean) |
| Actual returned protocol and executable local rules | `SeedClassOptimumSearch.Fast.compiled`; `perform_spec` | [SeedClassOptimumFast.lean](../ModalDistribution/LowerBound/SeedClassOptimumFast.lean) |
| Specified-author all-live fast depth-three witness | `SeedClassOptimumSearch.Fast.compiled_fast_three` | [SeedClassOptimumFast.lean](../ModalDistribution/LowerBound/SeedClassOptimumFast.lean) |
| Native empty-row synthesis, direct slow branch and fast execution | Guarded evaluations | [StaticExposureExecution.lean](../ModalDistribution/LowerBound/StaticExposureExecution.lean) |

```sh
lake build
lake build ModalDistribution.LowerBound.StaticExposureSynthesis
lake build ModalDistribution.LowerBound.StaticExposureExecution
python3 scripts/check-update-05.py
```

The integrated root build passes all 353 jobs without warnings. The update-05
source checkpoint has 354 Lean files. Its source, link, archive-content and
checksum records are separate from the immutable update-04 records.
[Build record](verification-run-update-05.txt) ·
[Source and documentation audit](verification-source-update-05.json)

## Update 04: exact finite synthesis for constant total correlation

The finite optimizer computes the original protected minimax, with arbitrary
quorum systems and the original individual budgets. It returns explicit
parameters for executable rules, preserving correctness, hiding completion,
the exact environment and `ThyLive`. Its fast extension has the original
`FastGuarantees` and all-live, one-proposal honest fast executions at depth
three. These fast witnesses use initial startup announcements and do not
impose the separate slow-target `AfterProposal` condition. Changing exposure
rows and exposure-only binary sufficiency are still unresolved.
[Complete statement and proof](finite-exposure-depth.md)

All names below start with `ModalDistribution.LowerBound.`.

| Requirement | Checked declaration | Source |
|---|---|---|
| One executable optimal compiler, original protected objective, fast contracts and depth-three fast witness | `FiniteExposureSynthesis.constant_total` | [FiniteExposureSynthesis.lean](../ModalDistribution/LowerBound/FiniteExposureSynthesis.lean) |
| No oracle in the exact finite feasibility test | `ConstantTotalOptimum.select_iff_realizable`; `SeedProtectedOptimum.select_iff_realizableOn` | [ConstantTotalOptimum.lean](../ModalDistribution/LowerBound/ConstantTotalOptimum.lean), [SeedProtectedOptimum.lean](../ModalDistribution/LowerBound/SeedProtectedOptimum.lean) |
| Successful output by four and minimality against all protocols and all caps | `SeedProtectedOptimum.synthesize_optimum` | [SeedProtectedOptimumBounds.lean](../ModalDistribution/LowerBound/SeedProtectedOptimumBounds.lean) |
| Exact original environment at arbitrary individual budgets equals the zero-budget environment on total correlation | `ConstantTotalOptimum.environment_eq_zero` | [ConstantTotalOptimumBounds.lean](../ModalDistribution/LowerBound/ConstantTotalOptimumBounds.lean) |
| Finite candidate syntax covers every bounded honest witness family | `FiniteSeedSyntax.finite_candidates` | [FiniteSeedSyntax.lean](../ModalDistribution/LowerBound/FiniteSeedSyntax.lean) |
| Full protocol transport through both normalization bijections | `HistoryAutomorphismTransport.realizable_transport`; `EventLabelProtocolTransport.realizable_transport` | [HistoryAutomorphismTransport.lean](../ModalDistribution/LowerBound/HistoryAutomorphismTransport.lean), [EventLabelProtocolTransport.lean](../ModalDistribution/LowerBound/EventLabelProtocolTransport.lean) |
| Exact finite compiler tests and their necessity for arbitrary extensions | `ExposureSeedFiniteTest.checks_of_extension`; `SeedReady.Executable.parametersCheck_spec` | [ExposureSeedFiniteTest.lean](../ModalDistribution/LowerBound/ExposureSeedFiniteTest.lean), [SeedReadyExecutable.lean](../ModalDistribution/LowerBound/SeedReadyExecutable.lean) |
| Executable pruning retains every target and all compiler conditions | `SeedWitnessPruning.conditions` | [SeedWitnessPruning.lean](../ModalDistribution/LowerBound/SeedWitnessPruning.lean) |
| Exact fast rule execution and depth-three witness for actual output | `SeedOptimumSearch.Fast.perform_spec`; `compiled_fast_three` | [SeedOptimumFast.lean](../ModalDistribution/LowerBound/SeedOptimumFast.lean) |
| Closed depth-two criterion for uniform quorum systems and at least two values | `DepthTwoClassification.cap_two_iff`; `Executable.boundaryCheck_iff_optimum_two` | [DepthTwoClassification.lean](../ModalDistribution/LowerBound/DepthTwoClassification.lean) |
| Exact recursive counts of candidate tuples, assignments and full search ledger | `SeedSearchSize.assignments_length`; `searchLedger_length` | [SeedSearchSize.lean](../ModalDistribution/LowerBound/SeedSearchSize.lean) |
| A budget-zero learner has the same exposure row at every admitted history | `ZeroBudgetExposureRows.row_eq_empty` | [ZeroBudgetExposureRows.lean](../ModalDistribution/LowerBound/ZeroBudgetExposureRows.lean) |

```sh
lake build
lake build ModalDistribution.LowerBound.FiniteExposureSynthesis
python3 scripts/check-update-04.py
```

The integrated update-04 build passes all 322 jobs without warnings. The
release audit checks 323 Lean files with no proof holes or declared axioms,
and 455 relative documentation links with no missing targets. The root
imports these endpoints and checks their axiom dependencies. The update-04
records are separate from the immutable update-03 records.
[Build record](verification-run-update-04.txt) ·
[Source and documentation audit](verification-source-update-04.json)

## Update 03: delivery-invariant computation and finite exposure environment

The exact invariant-family slow optimum is three for nonhalting and four for
halting, with invariance, original stability and null invariance on every input.
The compiler obstruction concerns attainment of the original slow optimum;
adding fast requirements strengthens that excluded contract. The payload
counterexample compares the original unrestricted problem with explicit binary
input-domain restrictions that retain all six learners. Finite exposure
optimum computation, optimal compilation and binary sufficiency are not claimed.
[Full statement](delivery-invariant-depth.md)

All names below start with `ModalDistribution.LowerBound.`.

| Requirement | Checked declaration | Source |
|---|---|---|
| Original budgeted exposure environment depends only on sequentiality | `ExposureProfileEnvironment.environment_iff_same_sequential` | [ExposureProfileEnvironment.lean](../ModalDistribution/LowerBound/ExposureProfileEnvironment.lean) |
| Literal finite table input and exact executable environment check | `ExposureProfileEnvironment.fromRows_spec`, `finite_environment_spec` | [ExposureProfileEnvironment.lean](../ModalDistribution/LowerBound/ExposureProfileEnvironment.lean) |
| Exact all-target fuse optimum at every positive budget | `TopologyDepth.Fuse.finite_optimum` | [FuseTopologyOptimum.lean](../ModalDistribution/LowerBound/FuseTopologyOptimum.lean) |
| At most participants × depth distinct worlds in an honest cone | `HonestConeFinite.distinct_worlds_bound_of_cap` | [HonestConeFinite.lean](../ModalDistribution/LowerBound/HonestConeFinite.lean) |
| Every bounded test satisfies invariance, stability and null invariance | `InvariantHistoryOptimality.invariant`, `stable`, `tickInvariant` | [InvariantHistoryOptimality.lean](../ModalDistribution/LowerBound/InvariantHistoryOptimality.lean) |
| Total executable invariant correlation on raw prehistories | `InvariantHistoryOptimality.Computable.correlationb_eq_true` | [InvariantHistoryComputable.lean](../ModalDistribution/LowerBound/InvariantHistoryComputable.lean) |
| Matching arbitrary-protocol lower bounds three and four | `InvariantHistoryOptimality.Lower.lower_three`, `lower_four` | [InvariantHistoryLower.lean](../ModalDistribution/LowerBound/InvariantHistoryLower.lean) |
| One explicit repeated-echo protocol attaining every target within three in the no-hit case | `InvariantHistoryOptimality.upper_three` | [InvariantHistoryUpper.lean](../ModalDistribution/LowerBound/InvariantHistoryUpper.lean) |
| Exact three/four reduction and c.e. compiler search equivalence | `InvariantHistoryOptimality.Computable.Machines.optimum_three_iff_not_halts`, `optimum_four_iff_halts`, `earlyPair_iff_not_halts` | [InvariantHistoryMachines.lean](../ModalDistribution/LowerBound/InvariantHistoryMachines.lean) |
| Certified bounded-simulation intervals and bounded-query obstruction | `InvariantHistoryOptimality.Computable.Machines.bounds_correct`, `InvariantHistoryOptimality.Computable.finite_cutoff_optimum_gap` | [InvariantHistoryMachines.lean](../ModalDistribution/LowerBound/InvariantHistoryMachines.lean) |
| Every binary input restriction admits three, but full optimum is four | `PayloadHistoryClock.Values.binary_restrictions_do_not_determine_optimum` | [PayloadPairUpper.lean](../ModalDistribution/LowerBound/PayloadPairUpper.lean) |
| Payload counterexample is not exposure-only | `PayloadHistoryClock.Values.Scope.not_exposure` | [PayloadValueScope.lean](../ModalDistribution/LowerBound/PayloadValueScope.lean) |
| Total executable three-payload correlation | `PayloadHistoryClock.Values.Computable.correlationb_eq_true` | [PayloadValueComputable.lean](../ModalDistribution/LowerBound/PayloadValueComputable.lean) |
| Noninjective compression can change exposure; not a separation of exposure optima | `ValueRelabelObstruction.Compression.correlation_changes` | [ValueRelabelObstruction.lean](../ModalDistribution/LowerBound/ValueRelabelObstruction.lean) |

```sh
lake build
lake build ModalDistribution.LowerBound.InvariantHistoryMachines
lake build ModalDistribution.LowerBound.PayloadPairUpper
lake build ModalDistribution.LowerBound.PayloadValueComputable
lake build ModalDistribution.LowerBound.ExposureProfileEnvironment
lake build ModalDistribution.LowerBound.HonestConeFinite
```

The final integrated build completes with 267 jobs. The nineteen added root
axiom guards and guarded executable examples are included. The final
undecidability consequence still uses the external classical halting theorem;
the checked endpoint is the reduction to that theorem.
[Recorded output](verification-run.txt)

## Effective per-instance optimality

The new reduction fixes five participants, two values/protected learners,
quorums and budget one. Each input is a finite program computing a total
history-dependent correlation. All inputs have the original generic stability,
null invariance, coherence and a nonempty exact standard environment. Their
original slow minimax optimum is three for nonhalting inputs and five for
halting inputs. The external halting theorem gives noncomputability; an
additional checked finite-prefix equivalence gives the effective-compiler
obstruction without requiring a fairness decider. This is not an undecidability
claim about finite exposure truth tables. [Full statement and metatheory boundary](effective-topology-depth.md)

All names below start with `ModalDistribution.LowerBound.`.

| Requirement | Checked declaration | Source |
|---|---|---|
| Original all-target `B+4` upper bound at every constant budget | `TopologyDepth.Synthesis.Legacy.upper` | [TopologyDepthLegacyUpper.lean](../ModalDistribution/LowerBound/TopologyDepthLegacyUpper.lean) |
| Fixed finite family, uniform original premises, arbitrary-protocol depth-five exclusion | `HistoryOptimalityObstruction.Finite.stable`, `tickInvariant`, `seed`, `lower_bound` | [HistoryOptimalityObstruction.lean](../ModalDistribution/LowerBound/HistoryOptimalityObstruction.lean) |
| Total correlation evaluator; no finite history-height cutoff | `HistoryOptimalityObstruction.Computable.correlationb_eq_true`, `finite_cutoff` | [HistoryOptimalityComputable.lean](../ModalDistribution/LowerBound/HistoryOptimalityComputable.lean) |
| Exact success/optimum equivalence; effective compiler's finite-prefix equivalence | `HistoryOptimalityObstruction.Finite.optimum_five_iff`, `earlyPrefix_iff_none` | [HistoryOptimalityReduction.lean](../ModalDistribution/LowerBound/HistoryOptimalityReduction.lean) |
| Exact three/five classification, with an explicit echo protocol in the non-success case | `HistoryOptimalityObstruction.Finite.Three.realizable_iff`, `optimum_three_iff` | [HistoryOptimalityThree.lean](../ModalDistribution/LowerBound/HistoryOptimalityThree.lean) |
| Finite binary machine interpreter, exact halting reduction and executable certified bounds | `HistoryOptimalityObstruction.Machines.optimum_five_iff_halts`, `optimum_three_iff_not_halts`, `bounds_correct`, `loop_not_halts` | [HistoryOptimalityMachines.lean](../ModalDistribution/LowerBound/HistoryOptimalityMachines.lean) |
| Non-success upper bound also retains original fast contracts | `HistoryOptimalityObstruction.Finite.fast_upper_of_none` | [HistoryOptimalityFast.lean](../ModalDistribution/LowerBound/HistoryOptimalityFast.lean) |
| No pointwise best effective bounds for a noneffective target function | `DepthBoundSelection.no_least_upper`, `no_greatest_lower` | [DepthBoundSelection.lean](../ModalDistribution/LowerBound/DepthBoundSelection.lean) |
| Exact crossed-topology and principal-topology minima | `TopologyDepth.Crossed.optimum_four`, `TopologyDepth.Principal.optimum_three` | [CrossedTopologyOptimum.lean](../ModalDistribution/LowerBound/CrossedTopologyOptimum.lean), [PrincipalTopologyOptimum.lean](../ModalDistribution/LowerBound/PrincipalTopologyOptimum.lean) |
| Fast-enabled star with arbitrary values and individual budgets, exact original environment, all targets at two | `HubFast.Star.combined_budget`, `actual_fast` | [HubFastStar.lean](../ModalDistribution/LowerBound/HubFastStar.lean) |
| Same protocol on exposure star, with one actual row change and depth two | `HubFast.Exposure.combined`, `exact_change` | [HubFastExposure.lean](../ModalDistribution/LowerBound/HubFastExposure.lean) |
| Executable permission tests, action execution and replay with preservation proofs | `HubFast.Executable.permittedCheck_spec`, `perform_spec`, `replay_preserves` | [HubFastExecutable.lean](../ModalDistribution/LowerBound/HubFastExecutable.lean) |

```sh
lake build
lake build ModalDistribution.LowerBound.HistoryOptimalityMachines
lake build ModalDistribution.LowerBound.HistoryOptimalityFast
lake build ModalDistribution.LowerBound.HubFastExecutable ModalDistribution.LowerBound.HubFastExposure
```

The runtime examples include a halting and a nonhalting machine, bounded clock
evidence, and a star execution proposing value `1000000` for protected learners
`[7,9]`. The latter produces eleven worlds, including six actual fast-delivery
worlds, after a depth-two slow delivery. Their `#eval` outputs are guarded by
the build. The protocol semantics and completion proofs are separate from the
finite replay engine.

## The six follow-up questions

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
| Non-exposure, delivery-independent correlations | `HBB4.FrozenRecovery.Concrete.DeliveryInvariant.invariant_of_mask`, `goodCaseProtocol` | [FrozenRecoveryDeliveryInvariant.lean](../ModalDistribution/LowerBound/FrozenRecoveryDeliveryInvariant.lean) |
| Individual budgets, finite protected learners and arbitrary input values in one fixed protocol; original environment, hiding and fast contracts | `HBB4.HeterogeneousRecovery.Pooled.Run.exists_protocol_of_deliveryInvariant`, `exists_protocol_of_exposure` | [HeterogeneousPooledRecovery.lean](../ModalDistribution/LowerBound/HeterogeneousPooledRecovery.lean) |
| Actual finite value support for every enabled action, including recovery and fast actions | `HBB4.HeterogeneousRecovery.Pooled.permitted_value` | [HeterogeneousPooledProvenance.lean](../ModalDistribution/LowerBound/HeterogeneousPooledProvenance.lean) |
| Hiding extension with no new proposals; finite enumeration only over protected learners and actual old proposal values | `HBB4.HeterogeneousRecovery.Pooled.Run.completionOfExecutionStable`, `hidingOfExecutionStable` | [HeterogeneousPooledCompletion.lean](../ModalDistribution/LowerBound/HeterogeneousPooledCompletion.lean) |
| Exact single-proposal witness in the original environment | `HBB4.HeterogeneousRecovery.Pooled.Witness.goodCase_of_executionStable` | [HeterogeneousPooledWitness.lean](../ModalDistribution/LowerBound/HeterogeneousPooledWitness.lean) |
| Unchanged fast backward condition, historical fast forwarding, fast/slow and fast/fast Agreement, cascade and all-live fast termination | `HBB4.HeterogeneousRecovery.Pooled.FastGuarantees`, `Run.protocol_fastGuarantees` | [HeterogeneousPooledFastContracts.lean](../ModalDistribution/LowerBound/HeterogeneousPooledFastContracts.lean) |
| Genuine fast deliveries alongside the measured slow event in the same fair execution | `HBB4.HeterogeneousRecovery.Pooled.Run.allLive_both` | [HeterogeneousPooledAllLive.lean](../ModalDistribution/LowerBound/HeterogeneousPooledAllLive.lean) |
| A budget-1 learner correlated with arbitrarily larger advertised budgets | `HBB4.HeterogeneousRecovery.Concrete.Crossed.paired_witnesses` | [HeterogeneousRecoveryCrossed.lean](../ModalDistribution/LowerBound/HeterogeneousRecoveryCrossed.lean) |
| Matching clock lies in the original generic stability-and-tick class, excludes B+3 and attains B+4 with the same GoodCase predicate | `HBB4.Local.MatchingClock.genericEnvStable`, `tickInvariant`, `no_goodCase`, `not_deliveryInvariant`, `legacy_goodCase` | [MatchingClockStability.lean](../ModalDistribution/LowerBound/MatchingClockStability.lean) |
| Protocol family retains the entire domain of the old protocol, improving only under the explicit sufficient conditions | `HBB4.UniversalRecovery.exists_protocol_everywhere`, `exists_protocol_constant` | [UniversalRecovery.lean](../ModalDistribution/LowerBound/UniversalRecovery.lean) |
| Exact per-instance minimax characterization, no protocol variable in the finite-history reply test | `TopologyDepth.Synthesis.iff_protocol`, `optimum_of_exposure` | [TopologyDepthSynthesis.lean](../ModalDistribution/LowerBound/TopologyDepthSynthesis.lean) |
| Exposure-based stable budget-one topology with instance optimum two and one actual row change | `TopologyDepth.Star.Exposure.optimum_two`, `exact_change`, `environment_eq` | [TopologyDepthExposure.lean](../ModalDistribution/LowerBound/TopologyDepthExposure.lean) |
| Zero-budget star: exact two, every exact depth at least two, full correctness and hiding | `TopologyDepth.Star.exact`, `at_depth`, `correct`, `hidingCompletion`, `zero` | [ZeroBudgetStar.lean](../ModalDistribution/LowerBound/ZeroBudgetStar.lean) |
| Concrete non-exposure instance with arbitrary natural values, two learners and different budgets | `HBB4.HeterogeneousRecovery.Pooled.NaturalExample.all_inputs`, `not_exposure` | [HeterogeneousPooledExample.lean](../ModalDistribution/LowerBound/HeterogeneousPooledExample.lean) |
| Zero-budget instance minimum is 2, 3 or 4; full two-out-of-three minimax is exactly 4 | `TopologyDepth.Synthesis.Zero.optimum`, `tri_optimum_four` | [TopologyDepthZero.lean](../ModalDistribution/LowerBound/TopologyDepthZero.lean) |
| Value symmetry of executions, environment and fairness | `TopologyDepth.Permutation.star` | [TopologyDepthSymmetry.lean](../ModalDistribution/LowerBound/TopologyDepthSymmetry.lean) |

The instance criterion has a finite range of candidate depth numbers, but each
candidate asks an unbounded finite-history synthesis question. The construction
uses classical choice. No decidability claim or terminating optimal-protocol
algorithm follows. [Exact objective and examples](topology-depth.md)

```sh
lake build
lake build ModalDistribution.LowerBound.HeterogeneousPooledAllLive
lake build ModalDistribution.LowerBound.MatchingClockStability ModalDistribution.LowerBound.UniversalRecovery
lake build ModalDistribution.LowerBound.TopologyDepthZero
lake build ModalDistribution.LowerBound.HeterogeneousPooledExample
```

## Base uniform-budget construction

Fix `B = r + 1`. Frozen-row recovery supplies one rule set for finite participant and learner/value types. For a fixed topology and correlation, the protocol has the standard environment at budget `B`, the original restricted `ThyLive`, and hiding completion under two environmental hypotheses. `Concrete.EnvStable` requires preservation of the standard environment by any history that keeps previously sequential participants sequential. `Local.Hiding.TickInvariant` requires that a parallel layer of null observations preserve correlation. In a nonempty such environment, each value and each quorum with distinct proposer and deliverer admits a fair execution with exactly that quorum live, one actual proposal world, and a slow delivery at depth `B + 3`. The delivery cone is honest and quorum-only, and satisfies `AfterProposal`. This is an existential schedule for each fixed value and quorum. [Protocol](../ModalDistribution/LowerBound/FrozenRecovery.lean) · [Exact witness and scope](../ModalDistribution/LowerBound/FrozenRecoveryEnvironment.lean)

The names below are relative to `ModalDistribution.LowerBound.HBB4.FrozenRecovery` except where indicated.

| Claim | Lean declaration | Source |
|---|---|---|
| Two observed conflicting decision-rank votes fix the correlated class at all later observers. A quorum of seals nominates the value of any normal decision in that class. | `frozen_class`, `handoff_iff_decided` | [FrozenRecoverySafety.lean](../ModalDistribution/LowerBound/FrozenRecoverySafety.lean) |
| Concrete local permissions, certificate interpretation and Agreement for the external delivery atom | `Concrete.Permitted`, `safetyVM`, `agreement` in `Concrete` | [FrozenRecoveryProtocol.lean](../ModalDistribution/LowerBound/FrozenRecoveryProtocol.lean) |
| Recoverable tags and the complete finite list of auxiliary actions | `Concrete.finiteCode`, `Concrete.mem_actions` | [FrozenRecoveryActions.lean](../ModalDistribution/LowerBound/FrozenRecoveryActions.lean) |
| Dissemination of event labels and actual quorums, Happy Termination and Cascade Termination | `Concrete.Progress.disseminate`, `live_quorum_cert`, `livenessOne`, `livenessTwo` | [FrozenRecoveryLiveness.lean](../ModalDistribution/LowerBound/FrozenRecoveryLiveness.lean) |
| Every admissible finite prefix extends under an arbitrary legal choice of live participants and visible old worlds. New worlds are live-authored, add no proposal and see only permitted old worlds. | `Concrete.completion`, `Concrete.protocol`, `Concrete.hidingCompletion` | [FrozenRecoveryCompletion.lean](../ModalDistribution/LowerBound/FrozenRecoveryCompletion.lean) |
| One fixed protocol before all learner/value/quorum choices, exact environment equality, full `ThyLive`, hiding completion and every good-case witness | `Concrete.exists_protocol`, `exists_protocol_of_exposure` | [FrozenRecoveryOptimality.lean](../ModalDistribution/LowerBound/FrozenRecoveryOptimality.lean) |
| A concrete `Protocol.Correct` with an explicit slow-delivery atom | `Concrete.protocol_correct`, `Concrete.no_fast` | [FrozenRecovery.lean](../ModalDistribution/LowerBound/FrozenRecovery.lean) |
| Exact good-case depth on the constructed protocol itself, with one admitted seed model | `Concrete.goodCase`, using `Concrete.Witness.fair_exact` | [FrozenRecoveryEnvironment.lean](../ModalDistribution/LowerBound/FrozenRecoveryEnvironment.lean) · [FrozenRecoveryWitness.lean](../ModalDistribution/LowerBound/FrozenRecoveryWitness.lean) |
| Original last-tuple stability implies the new stability hypothesis when correlation depends on observer identity and the set of sequential participants | `Concrete.EnvironmentTransfer.of_exposure`, `tick_of_exposure` | [FrozenRecoveryEnvironment.lean](../ModalDistribution/LowerBound/FrozenRecoveryEnvironment.lean) |

The finite fuse lower bound gives a matching worst-topology lower bound of `B + 3` in the exposure-based stable class. For the broader class of history-sensitive correlations there is a different answer. At the matching threshold `N = B + 4`, the last-tuple HBB4 protocol itself has full correctness, hiding completion and a fair exact witness for each of two values. Its correlation inspects the external delivery atom and its depth. Every hiding-completable competitor covering the standard environments and implying `EnvOK` needs at least `B + 4` for the specified quorum-only honest delivery after a proposal. `Local.MatchingClock.correct`, `hiding_completion`, `fair_exact`, `lower_bound`. [LocalMatchingClock.lean](../ModalDistribution/LowerBound/LocalMatchingClock.lean)

## Crossed fuses and static voting orders

| Model or protocol family | Checked result | Source |
|---|---|---|
| Original five learners, unrestricted proposal authors, standard budget one | `CrossedFuseHiding.simultaneous_exposure` gives a standard prefix with both fuses exposed at final time. `not_hiding` excludes every protocol enforcing both standard coverage and the budget on all admitted models, with full `ThyLive`. It uses no delivery rule. | [CrossedFuseHiding.lean](../ModalDistribution/LowerBound/CrossedFuseHiding.lean) |
| Seven learners, with two new self-correlated learners requiring a sequential signer from `{f1,f2}` and from `{s}` | `CrossedFuseStable.environment_iff` characterizes the exposure restriction. The last-tuple protocol has hiding completion and fair depth-five central deliveries with one realized central row change. Frozen-row recovery on the same topology has fair depth-four central deliveries for every value, also with exactly one realized central row change. The all-participant fast-path echo prerequisite fails at every possible time. | [CrossedFuseStable.lean](../ModalDistribution/LowerBound/CrossedFuseStable.lean) · [Concrete.Crossed.exact_one_change](../ModalDistribution/LowerBound/FrozenRecoveryCrossed.lean) |
| Rank-based rules with compulsory same-rank voting precedence in every quorum that can support the delivery certificate | `OrderedCertificateDepth.early_certificate_depth` gives depth at least `B + 4` for an observer of the rank-`B − 1` certificate. This theorem assumes the HBB4 echo/vote prerequisites. | [OrderedCertificateDepth.lean](../ModalDistribution/LowerBound/OrderedCertificateDepth.lean) |

For the five-learner voting-order candidate, 498 stored two-value traces cover all `3 × 19⁴ = 390,963` strict partial orders. Each violates Cascade Termination. The traces have at most 17 recorded events; expansion onto six participants gives actual deliveries and terminal observations with at most 27 worlds. The expanded verifier checks all three restricted Knowledge bodies for each live signer, all-time quorum intersections, and every learner's realized depth. Pointwise same-signer inclusion implies both outer Knowledge schemes for arbitrary learner lists. The coverage calculation needs only Python's standard library. A separate pinned ten-event regression refutes the proposed direct-echo rank-zero delivery when the existing voting obligations still require rank one for transfer. These executable checks concern the specified rules. [Audit, trace format, and SAT replay](../audits/crossed_fuses/README.md) · [Pinned regression tests](../tools/fuse_check/test_gen.py)

From the repository root:

```sh
lake build ModalDistribution.LowerBound.FrozenRecoveryOptimality
lake build ModalDistribution.LowerBound.CrossedFuseHiding ModalDistribution.LowerBound.CrossedFuseStable ModalDistribution.LowerBound.FrozenRecoveryCrossed
lake build ModalDistribution.LowerBound.LocalMatchingClock ModalDistribution.LowerBound.OrderedCertificateDepth
python audits/crossed_fuses/check.py
python audits/crossed_fuses/expand.py
# The SAT regression tests additionally require python-sat.
python tools/fuse_check/test_gen.py
```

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

## Build and trust boundary

Run the complete development with the pinned toolchain:

```sh
lake build
```

The root module imports the protocol constructions and
[`AxiomAudit.lean`](../ModalDistribution/AxiomAudit.lean). Executable
`#guard_msgs` blocks check the dependency axioms of the headline results;
they permit only `propext`, `Classical.choice`, and `Quot.sound`.

The mathematical validation is the kernel-checked theorem statements and
proofs. Finite Python certificates and SAT searches are separate evidence;
neither supplies an assumption to these protocol constructions.
