import ModalDistribution.Examples.ThyHBB1
import ModalDistribution.LowerBound.ChangingExposureStartupOptimum
import ModalDistribution.LowerBound.FiniteSafetyFactorization
import ModalDistribution.LowerBound.ProposalKnowledgeFootprint
import ModalDistribution.LowerBound.FiniteContinuationPairChecks
import ModalDistribution.LowerBound.PayloadCutoffSearch
import ModalDistribution.LowerBound.FiniteUnaryExtractionSize
import ModalDistribution.LowerBound.GuardedLearnerFastValueProtocol
import ModalDistribution.LowerBound.GuardedLearnerFamilyTransport
import ModalDistribution.LowerBound.GuardedLearnerFamilyPublicSafety
import ModalDistribution.LowerBound.GuardedLearnerFamilyProgress
import ModalDistribution.LowerBound.SeedFamilySeals
import ModalDistribution.Examples.ThyHBB2
import ModalDistribution.Examples.ThyHBB3
import ModalDistribution.Examples.ThyHBB4
import ModalDistribution.Examples.ThyHBB4B
import ModalDistribution.Examples.ThyHBB4C
import ModalDistribution.Examples.ThyLive.FiniteHistory
import ModalDistribution.Examples.ThyLive.FiniteModel
import ModalDistribution.LowerBound.HBB4
import ModalDistribution.LowerBound.Theorem
import ModalDistribution.LowerBound.OneRound
import ModalDistribution.LowerBound.HBB4Protocol
import ModalDistribution.LowerBound.Vacuity
import ModalDistribution.LowerBound.BudgetDepth
import ModalDistribution.LowerBound.CompletionAnalysis
import ModalDistribution.LowerBound.StableWitness
import ModalDistribution.LowerBound.LocalModal
import ModalDistribution.LowerBound.LocalHidingLimit
import ModalDistribution.LowerBound.LocalThreeAcceptors
import ModalDistribution.LowerBound.LocalFuseGap
import ModalDistribution.LowerBound.B0Analysis
import ModalDistribution.LowerBound.EarlyDeliveryProtocol
import ModalDistribution.LowerBound.OwnCompatibility
import ModalDistribution.LowerBound.EnvironmentFilter
import ModalDistribution.LowerBound.GlobalCausalEnvironment
import ModalDistribution.LowerBound.ZeroBudgetBatch
import ModalDistribution.LowerBound.HidingClock
import ModalDistribution.LowerBound.HidingClockExclusion
import ModalDistribution.Examples.ThyAgreement
import ModalDistribution.LowerBoundAgreement.Theorem
import ModalDistribution.LowerBound.ExposureWitness
import ModalDistribution.LowerBound.CausalProtocol
import ModalDistribution.LowerBound.OwnVoteWitness
import ModalDistribution.LowerBound.AsymmetricProtocol
import ModalDistribution.LowerBound.ZeroBudgetCompletion
import ModalDistribution.LowerBound.FuseVoteValues
import ModalDistribution.LowerBound.ClockProtocol
import ModalDistribution.LowerBound.FilterProtocol
import ModalDistribution.LowerBound.ClockHBB4Protocol
import ModalDistribution.LowerBound.EncodedCausalWitness
import ModalDistribution.LowerBound.EncodedCausalProtocol
import ModalDistribution.LowerBound.FixedSignatureEncoding
import ModalDistribution.LowerBound.CausalWitness
import ModalDistribution.LowerBound.FuseScheduleLimit
import ModalDistribution.LowerBound.CappedVoteSafety
import ModalDistribution.LowerBound.DriverCompletion
import ModalDistribution.LowerBound.OrderedCertificateDepth
import ModalDistribution.LowerBound.FrozenRecovery
import ModalDistribution.LowerBound.FrozenRecoveryCrossed
import ModalDistribution.LowerBound.FrozenRecoveryOptimality
import ModalDistribution.LowerBound.LocalMatchingClock
import ModalDistribution.LowerBound.FrozenRecoveryDeliveryInvariant
import ModalDistribution.LowerBound.HeterogeneousRecoveryCrossed
import ModalDistribution.LowerBound.PooledRecovery
import ModalDistribution.LowerBound.FastRecoveryEnvironment
import ModalDistribution.LowerBound.HeterogeneousPooledRecovery
import ModalDistribution.LowerBound.HeterogeneousPooledFastContracts
import ModalDistribution.LowerBound.HeterogeneousPooledAllLive
import ModalDistribution.LowerBound.HeterogeneousPooledExample
import ModalDistribution.LowerBound.MatchingClockStability
import ModalDistribution.LowerBound.UniversalRecovery
import ModalDistribution.LowerBound.TopologyDepthZero
import ModalDistribution.LowerBound.TopologyDepthLocalUpper
import ModalDistribution.LowerBound.CrossedTopologyOptimum
import ModalDistribution.LowerBound.PrincipalTopologyOptimum
import ModalDistribution.LowerBound.HistoryOptimalityMachines
import ModalDistribution.LowerBound.HistoryOptimalityFast
import ModalDistribution.LowerBound.DepthBoundSelection
import ModalDistribution.LowerBound.HubFastExecutable
import ModalDistribution.LowerBound.HubFastExposure
import ModalDistribution.LowerBound.FiniteExposureSynthesis
import ModalDistribution.LowerBound.HonestConeFinite
import ModalDistribution.LowerBound.ExposureProfileEnvironment
import ModalDistribution.LowerBound.FuseTopologyOptimum
import ModalDistribution.LowerBound.InvariantHistoryMachines
import ModalDistribution.LowerBound.PayloadPairUpper
import ModalDistribution.LowerBound.PayloadValueComputable
import ModalDistribution.LowerBound.ValueRelabelObstruction
import ModalDistribution.LowerBound.StaticExposureExecution
import ModalDistribution.LowerBound.ProtectedExposureExecution
import ModalDistribution.LowerBound.ProtectedZeroBudgetOptimum
import ModalDistribution.LowerBound.OrdinaryCompletionProfiles
import ModalDistribution.LowerBound.FiniteFrontierExecutable
import ModalDistribution.LowerBound.SeedPairLocality
import ModalDistribution.LowerBound.ChangingExposureOriginalScore
import ModalDistribution.LowerBound.ChangingExposureSearchSize
import ModalDistribution.LowerBound.ChangingExposureOptimumExecutable
import ModalDistribution.LowerBound.GuardedLearnerRecoveryExecutable
import ModalDistribution.LowerBound.FiniteContinuationRepresentativeSize

/-!
# Axiom audit

Build-enforced check that every headline correctness theorem depends only on
the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
If any custom axiom ever enters the proof of one of these theorems, the
`#guard_msgs` below fail and the build breaks.
-/

/-- info: 'ModalDistribution.Examples.ThyHBB1.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB1.agreement

/-- info: 'ModalDistribution.Examples.ThyHBB1.livenessOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB1.livenessOne

/-- info: 'ModalDistribution.Examples.ThyHBB1.livenessTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB1.livenessTwo

/-- info: 'ModalDistribution.Examples.ThyHBB2.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB2.agreement

/-- info: 'ModalDistribution.Examples.ThyHBB2.livenessOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB2.livenessOne

/-- info: 'ModalDistribution.Examples.ThyHBB2.livenessTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB2.livenessTwo

/-- info: 'ModalDistribution.Examples.ThyHBB3.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB3.agreement

/-- info: 'ModalDistribution.Examples.ThyHBB3.livenessOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB3.livenessOne

/-- info: 'ModalDistribution.Examples.ThyHBB3.livenessTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB3.livenessTwo

/-- info: 'ModalDistribution.Examples.ThyHBB1.correctness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB1.correctness

/-- info: 'ModalDistribution.Examples.ThyHBB2.correctness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB2.correctness

/-- info: 'ModalDistribution.Examples.ThyHBB3.correctness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB3.correctness

/-- info: 'ModalDistribution.Examples.FiniteHistory.no_live_event'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.FiniteHistory.no_live_event

/-- info: 'ModalDistribution.Examples.FiniteModel.exists_live_event_model' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.FiniteModel.exists_live_event_model

/-- info: 'ModalDistribution.Examples.ThyHBB4.maxDepth_attained'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4.maxDepth_attained

/-- info: 'ModalDistribution.Examples.ThyHBB4.vote_provenance'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4.vote_provenance

/-- info: 'ModalDistribution.Examples.ThyHBB4.deliver_provenance'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4.deliver_provenance

/-- info: 'ModalDistribution.Examples.ThyHBB4.CM.conflict_yields_depth_chain'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4.CM.conflict_yields_depth_chain

/-- info: 'ModalDistribution.Examples.ThyHBB4.CM.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4.CM.agreement

/-- info: 'ModalDistribution.Examples.ThyHBB4.livenessOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4.livenessOne

/-- info: 'ModalDistribution.Examples.ThyHBB4.CM.livenessOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4.CM.livenessOne

/-- info: 'ModalDistribution.Examples.ThyHBB4.CM.livenessTwo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4.CM.livenessTwo

/-- info: 'ModalDistribution.Examples.ThyHBB4.FiniteModel.finite_protocol_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4.FiniteModel.finite_protocol_nonvacuous

/-! Fast delivery path: safety rests on echoes from every not-yet-equivocating
participant, not on depth. -/

/-- info: 'ModalDistribution.Examples.ThyHBB4.zero_quorum_of_delivery'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4.zero_quorum_of_delivery

/-- info: 'ModalDistribution.Examples.ThyHBB4.value_of_echo_unanimity_at'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4.value_of_echo_unanimity_at

/-! VM: vote monotonicity, the instances of causal monotonicity that the CM
proofs use. -/

/-- info: 'ModalDistribution.Examples.ThyHBB4.ProtocolCM.toVM'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4.ProtocolCM.toVM

/-- info: 'ModalDistribution.Examples.ThyHBB4.VM.conflict_yields_strict_depth_chain'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4.VM.conflict_yields_strict_depth_chain

/-- info: 'ModalDistribution.Examples.ThyHBB4.VM.conflicting_rank_lt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4.VM.conflicting_rank_lt

/-- info: 'ModalDistribution.Examples.ThyHBB4.VM.agreement'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4.VM.agreement

/-- info: 'ModalDistribution.Examples.ThyHBB4.VM.livenessOne'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4.VM.livenessOne

/-- info: 'ModalDistribution.Examples.ThyHBB4.VM.livenessTwo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4.VM.livenessTwo

/-- info: 'ModalDistribution.Examples.ThyHBB4.VM.agreement_modal'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4.VM.agreement_modal

/-- info: 'ModalDistribution.Examples.ThyHBB4.VM.livenessOne_modal'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4.VM.livenessOne_modal

/-- info: 'ModalDistribution.Examples.ThyHBB4.VM.livenessTwo_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4.VM.livenessTwo_modal

/-! Semantic correspondences and paper-facing correctness corollaries. -/

/-- info: 'ModalDistribution.Logic.observedAt_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Logic.observedAt_iff

/-- info: 'ModalDistribution.Logic.occursAt_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Logic.occursAt_iff

/-- info: 'ModalDistribution.Logic.uniqueOccurrence_iff_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Logic.uniqueOccurrence_iff_end

/-- info: 'ModalDistribution.Logic.correlated_final_iff_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Logic.correlated_final_iff_end

/-- info: 'ModalDistribution.Logic.quorum_final_iff_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Logic.quorum_final_iff_end

/-- info: 'ModalDistribution.Logic.occurrence_agreement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Logic.occurrence_agreement_iff

/-- info: 'ModalDistribution.Logic.occurrence_liveness_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Logic.occurrence_liveness_iff

/-- info: 'ModalDistribution.Logic.correlated_at_event_of_final' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Logic.correlated_at_event_of_final

/-- info: 'ModalDistribution.Examples.HBB.echo_of_unique_proposal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.HBB.echo_of_unique_proposal

/-- info: 'ModalDistribution.Examples.ThyHBB1.agreement_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB1.agreement_modal

/-- info: 'ModalDistribution.Examples.ThyHBB1.livenessOne_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB1.livenessOne_modal

/-- info: 'ModalDistribution.Examples.ThyHBB1.livenessTwo_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB1.livenessTwo_modal

/-- info: 'ModalDistribution.Examples.ThyHBB2.agreement_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB2.agreement_modal

/-- info: 'ModalDistribution.Examples.ThyHBB2.livenessOne_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB2.livenessOne_modal

/-- info: 'ModalDistribution.Examples.ThyHBB2.livenessTwo_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB2.livenessTwo_modal

/-- info: 'ModalDistribution.Examples.ThyHBB3.agreement_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB3.agreement_modal

/-- info: 'ModalDistribution.Examples.ThyHBB3.livenessOne_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB3.livenessOne_modal

/-- info: 'ModalDistribution.Examples.ThyHBB3.livenessTwo_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB3.livenessTwo_modal

/-- info: 'ModalDistribution.Examples.ThyHBB4.CM.agreement_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4.CM.agreement_modal

/-- info: 'ModalDistribution.Examples.ThyHBB4.CM.livenessOne_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4.CM.livenessOne_modal

/-- info: 'ModalDistribution.Examples.ThyHBB4.CM.livenessTwo_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4.CM.livenessTwo_modal

/-! ## Depth lower bound for HBB4 -/
/-- info: 'ModalDistribution.LowerBound.delivery_depth_of_usesOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.delivery_depth_of_usesOnly
/-- info: 'ModalDistribution.LowerBound.HBB4.Witness.protocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Witness.protocol
/-- info: 'ModalDistribution.LowerBound.HBB4.hbb4_depth_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.hbb4_depth_lower_bound

/-! ## ThyAgreement (initially a verbatim copy of HBB4; every result re-established) -/
/-- info: 'ModalDistribution.Examples.ThyAgreement.CM.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyAgreement.CM.agreement
/-- info: 'ModalDistribution.Examples.ThyAgreement.CM.livenessOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyAgreement.CM.livenessOne
/-- info: 'ModalDistribution.Examples.ThyAgreement.CM.livenessTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyAgreement.CM.livenessTwo
/-- info: 'ModalDistribution.Examples.ThyAgreement.VM.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyAgreement.VM.agreement
/-- info: 'ModalDistribution.Examples.ThyAgreement.VM.livenessOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyAgreement.VM.livenessOne
/-- info: 'ModalDistribution.Examples.ThyAgreement.VM.livenessTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyAgreement.VM.livenessTwo
/-- info: 'ModalDistribution.Examples.ThyAgreement.VM.agreement_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyAgreement.VM.agreement_modal
/-- info: 'ModalDistribution.Examples.ThyAgreement.VM.livenessOne_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyAgreement.VM.livenessOne_modal
/-- info: 'ModalDistribution.Examples.ThyAgreement.VM.livenessTwo_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyAgreement.VM.livenessTwo_modal
/-- info: 'ModalDistribution.Examples.ThyAgreement.CM.agreement_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyAgreement.CM.agreement_modal
/-- info: 'ModalDistribution.Examples.ThyAgreement.CM.livenessOne_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyAgreement.CM.livenessOne_modal
/-- info: 'ModalDistribution.Examples.ThyAgreement.CM.livenessTwo_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyAgreement.CM.livenessTwo_modal
/-- info: 'ModalDistribution.Examples.ThyAgreement.ProtocolCM.toVM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyAgreement.ProtocolCM.toVM
/-- info: 'ModalDistribution.Examples.ThyAgreement.FiniteModel.finite_protocol_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyAgreement.FiniteModel.finite_protocol_nonvacuous
/-- info: 'ModalDistribution.LowerBoundAgreement.Witness.protocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBoundAgreement.Witness.protocol
/-- info: 'ModalDistribution.LowerBoundAgreement.Counterexample.protocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBoundAgreement.Counterexample.protocol
/-- info: 'ModalDistribution.LowerBoundAgreement.agreement_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBoundAgreement.agreement_witness
/-- info: 'ModalDistribution.LowerBoundAgreement.agreement_depth_lower_bound_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBoundAgreement.agreement_depth_lower_bound_fails
/-- info: 'ModalDistribution.Examples.ThyHBB4.ProtocolCM.toAgreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4.ProtocolCM.toAgreement
/-- info: 'ModalDistribution.Examples.ThyHBB4.ProtocolVM.toAgreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4.ProtocolVM.toAgreement

/-! ## The general depth lower bound (any correct, local, fairly completable protocol) -/
/-- info: 'ModalDistribution.LowerBound.fuse_depth_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.fuse_depth_lower_bound
/-- info: 'ModalDistribution.LowerBound.fuse_depth_lower_bound_proposal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.fuse_depth_lower_bound_proposal
/-- info: 'ModalDistribution.LowerBound.depth_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.depth_lower_bound

/-! ## Budgeted HBB4 (`ThyHBB4B`) -/
/-- info: 'ModalDistribution.Examples.ThyHBB4B.CM.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4B.CM.agreement
/-- info: 'ModalDistribution.Examples.ThyHBB4B.CM.livenessOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4B.CM.livenessOne
/-- info: 'ModalDistribution.Examples.ThyHBB4B.CM.livenessTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4B.CM.livenessTwo
/-- info: 'ModalDistribution.Examples.ThyHBB4B.VM.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4B.VM.agreement
/-- info: 'ModalDistribution.Examples.ThyHBB4B.VM.livenessOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4B.VM.livenessOne
/-- info: 'ModalDistribution.Examples.ThyHBB4B.VM.livenessTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4B.VM.livenessTwo
/-- info: 'ModalDistribution.Examples.ThyHBB4B.FiniteModel.finite_protocol_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4B.FiniteModel.finite_protocol_nonvacuous

/-! ## HBB4 as a protocol (fair completion assumed as a hypothesis) -/
/-- info: 'ModalDistribution.LowerBound.HBB4.hbb4Protocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.hbb4Protocol_correct
/-- info: 'ModalDistribution.LowerBound.HBB4.hbb4_protocol_depth_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.hbb4_protocol_depth_bound
/-- info: 'ModalDistribution.LowerBound.HBB4.hbb4_protocol_depth_bound_proposal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.hbb4_protocol_depth_bound_proposal

/-! ## `ThyHBB4C`: grouped rules, slow and fast delivery -/
/-- info: 'ModalDistribution.Examples.ThyHBB4C.VM.agreementSlow_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4C.VM.agreementSlow_modal
/-- info: 'ModalDistribution.Examples.ThyHBB4C.VM.agreementFast_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4C.VM.agreementFast_modal
/-- info: 'ModalDistribution.Examples.ThyHBB4C.VM.agreement_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4C.VM.agreement_modal
/-- info: 'ModalDistribution.Examples.ThyHBB4C.VM.livenessOne_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4C.VM.livenessOne_modal
/-- info: 'ModalDistribution.Examples.ThyHBB4C.VM.livenessTwoSlow_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4C.VM.livenessTwoSlow_modal
/-- info: 'ModalDistribution.Examples.ThyHBB4C.VM.livenessTwoFast_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4C.VM.livenessTwoFast_modal
/-- info: 'ModalDistribution.Examples.ThyHBB4C.livenessFast_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4C.livenessFast_modal
/-- info: 'ModalDistribution.Examples.ThyHBB4C.FiniteModel.finite_protocol_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.Examples.ThyHBB4C.FiniteModel.finite_protocol_nonvacuous
/-- info: 'ModalDistribution.LowerBound.HBB4.backwardRules_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.backwardRules_of_cover
/-- info: 'ModalDistribution.LowerBound.depth_lower_bound_proposal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.depth_lower_bound_proposal
/-- info: 'ModalDistribution.LowerBound.one_round_impossible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.one_round_impossible
/-- info: 'ModalDistribution.LowerBound.one_round_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.one_round_depth

/-! ## Completion obstruction, budgeted depth, and repaired finite protocols -/
/-- info: 'ModalDistribution.LowerBound.correct_impossible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.correct_impossible
/-- info: 'ModalDistribution.LowerBound.HBB4.completion_impossible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.completion_impossible
/-- info: 'ModalDistribution.LowerBound.CompletionCounterexample.not_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.CompletionCounterexample.not_completion
/-- info: 'ModalDistribution.LowerBound.CompletionCounterexample.not_completion_of_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.CompletionCounterexample.not_completion_of_budget
/-- info: 'ModalDistribution.LowerBound.BudgetDepth.vote_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BudgetDepth.vote_depth
/-- info: 'ModalDistribution.LowerBound.BudgetDepth.slow_delivery_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BudgetDepth.slow_delivery_depth
/-- info: 'ModalDistribution.LowerBound.BudgetDepth.delivery_depth_of_usesOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BudgetDepth.delivery_depth_of_usesOnly
/-- info: 'ModalDistribution.LowerBound.BudgetDepth.no_afterProposal_one_fuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BudgetDepth.no_afterProposal_one_fuse
/-- info: 'ModalDistribution.LowerBound.BudgetDepth.Rounds.finite_exact_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BudgetDepth.Rounds.finite_exact_witness
/-- info: 'ModalDistribution.LowerBound.ObservationClosure.thyLive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.ObservationClosure.thyLive
/-- info: 'ModalDistribution.LowerBound.FiniteSaturation.exists_saturated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.FiniteSaturation.exists_saturated
/-- info: 'ModalDistribution.LowerBound.HBB4.Stable.stableProtocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Stable.stableProtocol_correct
/-- info: 'ModalDistribution.LowerBound.HBB4.Stable.Construction.initial_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Stable.Construction.initial_good
/-- info: 'ModalDistribution.LowerBound.HBB4.Stable.Construction.grow_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Stable.Construction.grow_good
/-- info: 'ModalDistribution.LowerBound.HBB4.Stable.Construction.finite_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Stable.Construction.finite_completion
/-- info: 'ModalDistribution.LowerBound.HBB4.Stable.finiteProtocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Stable.finiteProtocol_correct
/-- info: 'ModalDistribution.LowerBound.HBB4.Stable.finiteProtocol_depth_bound_proposal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Stable.finiteProtocol_depth_bound_proposal
/-- info: 'ModalDistribution.LowerBound.HBB4.Stable.finite_live_exact_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Stable.finite_live_exact_witness
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.ForwardRules.of_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.ForwardRules.of_original
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.agreement
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.livenessOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.livenessOne
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.livenessTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.livenessTwo
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.ForwardRules.of_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.ForwardRules.of_stable
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.Construction.seesAll_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.Construction.seesAll_twice
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.Construction.completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.Construction.completion
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.Construction.finite_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.Construction.finite_completion
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.localProtocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.localProtocol_correct
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.finiteProtocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.finiteProtocol_correct
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.finiteProtocol_depth_bound_proposal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.finiteProtocol_depth_bound_proposal
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.finite_live_exact_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.finite_live_exact_witness
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.uooEver_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.uooEver_iff
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.modal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.modal_iff
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.modal_of_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.modal_of_fair
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.rules_of_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.rules_of_modal
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.Hiding.local_enabled' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.Hiding.local_enabled
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.Hiding.forward_of_saturated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.Hiding.forward_of_saturated
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.Hiding.hiding_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.Hiding.hiding_extension
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.Hiding.completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.Hiding.completion
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.Hiding.hidingCompletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.Hiding.hidingCompletion
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.Hiding.fuse_envStable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.Hiding.fuse_envStable
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.Hiding.fuse_tickInvariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.Hiding.fuse_tickInvariant
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.Hiding.fuse_hidingCompletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.Hiding.fuse_hidingCompletion
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.Hiding.finiteProtocol_hidingCompletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.Hiding.finiteProtocol_hidingCompletion
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.Hiding.top_envStable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.Hiding.top_envStable
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.Hiding.top_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.Hiding.top_completion
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.Hiding.top_hidingCompletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.Hiding.top_hidingCompletion
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.Hiding.Clock.not_hidingCompletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.Hiding.Clock.not_hidingCompletion
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.localProtocol_correctOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.localProtocol_correctOn
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.Hiding.enabled_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.Hiding.enabled_bounded
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.Hiding.fuse_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.Hiding.fuse_completion
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.Hiding.fuse_protocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.Hiding.fuse_protocol
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.Hiding.top_protocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.Hiding.top_protocol
/-- info: 'ModalDistribution.LowerBound.one_round_impossible_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.one_round_impossible_of
/-- info: 'ModalDistribution.LowerBound.one_round_depth_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.one_round_depth_of
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.ThreeAcceptors.maxDepth_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.ThreeAcceptors.maxDepth_zero
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.ThreeAcceptors.protocol_correctOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.ThreeAcceptors.protocol_correctOn
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.ThreeAcceptors.protocol_hiding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.ThreeAcceptors.protocol_hiding
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.ThreeAcceptors.protocol_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.ThreeAcceptors.protocol_covers
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.ThreeAcceptors.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.ThreeAcceptors.lower_bound
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.ThreeAcceptors.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.ThreeAcceptors.exact
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.ThreeAcceptors.tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.ThreeAcceptors.tight
/-- info: 'ModalDistribution.LowerBound.HBB4.Local.fuse_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.fuse_gap
/-- info: 'ModalDistribution.LowerBound.HBB4.ZeroBudget.votes_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.ZeroBudget.votes_agree
/-- info: 'ModalDistribution.LowerBound.HBB4.ZeroBudget.echo_certificate_agrees_vote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.ZeroBudget.echo_certificate_agrees_vote

/-! ## Exact abstract fuse depth and its dissemination boundary -/

/-- info: 'ModalDistribution.LowerBound.HBB4.Early.Construction.finite_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Early.Construction.finite_completion

/-- info: 'ModalDistribution.LowerBound.HBB4.Early.vote_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Early.vote_agreement

/-- info: 'ModalDistribution.LowerBound.HBB4.Early.livenessOne_vote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Early.livenessOne_vote

/-- info: 'ModalDistribution.LowerBound.HBB4.Early.livenessTwo_vote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Early.livenessTwo_vote

/-- info: 'ModalDistribution.LowerBound.HBB4.Early.finiteProtocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Early.finiteProtocol_correct

/-- info: 'ModalDistribution.LowerBound.HBB4.Early.finiteProtocol_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Early.finiteProtocol_covers

/-- info: 'ModalDistribution.LowerBound.HBB4.Early.finiteProtocol_depth_bound_proposal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Early.finiteProtocol_depth_bound_proposal

/-- info: 'ModalDistribution.LowerBound.HBB4.Early.finite_live_exact_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Early.finite_live_exact_witness

/-- info: 'ModalDistribution.LowerBound.HBB4.Early.finite_depth_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Early.finite_depth_tight

/-- info: 'ModalDistribution.LowerBound.HBB4.Early.finiteProtocol_not_hiding_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Early.finiteProtocol_not_hiding_completion

/-! ## Certificate safety and terminal local voting permission -/

/-- info: 'ModalDistribution.LowerBound.HBB4.CertificateSafety.conflict_certificates_strict_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.CertificateSafety.conflict_certificates_strict_depth

/-- info: 'ModalDistribution.LowerBound.HBB4.CertificateSafety.certificates_agree_in_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.CertificateSafety.certificates_agree_in_row

/-- info: 'ModalDistribution.LowerBound.HBB4.CertificateSafety.certificates_agree_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.CertificateSafety.certificates_agree_at

/-- info: 'ModalDistribution.LowerBound.HBB4.CertificateSafety.auxiliaryVM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.CertificateSafety.auxiliaryVM

/-- info: 'ModalDistribution.LowerBound.HBB4.CertificateSafety.auxiliary_causalMonotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.CertificateSafety.auxiliary_causalMonotone

/-- info: 'ModalDistribution.LowerBound.HBB4.CertificateSafety.certificates_agree_of_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.CertificateSafety.certificates_agree_of_backward

/-- info: 'ModalDistribution.LowerBound.HBB4.OwnCompatibility.row_eq_after_conflict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.OwnCompatibility.row_eq_after_conflict

/-- info: 'ModalDistribution.LowerBound.HBB4.OwnCompatibility.own_conflict_has_prior_higher_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.OwnCompatibility.own_conflict_has_prior_higher_support

/-- info: 'ModalDistribution.LowerBound.HBB4.OwnCompatibility.admissible_local_of_own_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.OwnCompatibility.admissible_local_of_own_support

/-- info: 'ModalDistribution.LowerBound.HBB4.OwnCompatibility.admissible_above_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.OwnCompatibility.admissible_above_certificate

/-- info: 'ModalDistribution.LowerBound.HBB4.OwnCompatibility.admissible_local_of_certifying_own_votes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.OwnCompatibility.admissible_local_of_certifying_own_votes

/-! ## Arbitrary correlation and environment admissibility -/

/-- info: 'ModalDistribution.LowerBound.EnvironmentFilter.envOK_delivery_depth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.EnvironmentFilter.envOK_delivery_depth

/-- info: 'ModalDistribution.LowerBound.EnvironmentFilter.protocol_delivery_depth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.EnvironmentFilter.protocol_delivery_depth

/-- info: 'ModalDistribution.LowerBound.EnvironmentFilter.not_causallyMonotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.EnvironmentFilter.not_causallyMonotone

/-- info: 'ModalDistribution.LowerBound.GlobalCausalEnvironment.envOK_of_globally_causal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.GlobalCausalEnvironment.envOK_of_globally_causal

/-- info: 'ModalDistribution.LowerBound.HBB4.ZeroBudgetBatch.final_zero_supports_agree_of_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.ZeroBudgetBatch.final_zero_supports_agree_of_backward

/-- info: 'ModalDistribution.LowerBound.HidingClock.K_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HidingClock.K_iff

/-- info: 'ModalDistribution.LowerBound.HidingClock.k_of_sequential' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HidingClock.k_of_sequential

/-- info: 'ModalDistribution.LowerBound.HidingClock.activation_of_x_free_pasts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HidingClock.activation_of_x_free_pasts

/-- info: 'ModalDistribution.LowerBound.HidingClock.causallyMonotone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HidingClock.causallyMonotone

/-- info: 'ModalDistribution.LowerBound.HidingClock.coherent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HidingClock.coherent

/-- info: 'ModalDistribution.LowerBound.HidingClock.depthLE_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HidingClock.depthLE_one

/-- info: 'ModalDistribution.LowerBound.HidingClock.depthLE_zero_of_sequential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HidingClock.depthLE_zero_of_sequential

/-- info: 'ModalDistribution.LowerBound.HidingClockExclusion.other_proposer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HidingClockExclusion.other_proposer

/-- info: 'ModalDistribution.LowerBound.HidingClockExclusion.hiding_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HidingClockExclusion.hiding_obstruction

/-- info: 'ModalDistribution.LowerBound.HidingClockExclusion.envOK_of_no_z' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HidingClockExclusion.envOK_of_no_z

/-- info: 'ModalDistribution.LowerBound.HidingClockExclusion.delivery_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HidingClockExclusion.delivery_depth

/-- info: 'ModalDistribution.LowerBound.HidingClockExclusion.Finite.globally_causal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HidingClockExclusion.Finite.globally_causal

/-- info: 'ModalDistribution.LowerBound.HidingClockExclusion.Finite.coherent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HidingClockExclusion.Finite.coherent

/-- info: 'ModalDistribution.LowerBound.HidingClockExclusion.Finite.depth_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HidingClockExclusion.Finite.depth_one

/-- info: 'ModalDistribution.LowerBound.HidingClockExclusion.Finite.delivery_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HidingClockExclusion.Finite.delivery_depth

/-! ## Full protocol constructions -/

/-- info: 'ModalDistribution.LowerBound.Exposure.protocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.Exposure.protocol_correct

/-- info: 'ModalDistribution.LowerBound.Exposure.Construction.completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.Exposure.Construction.completion

/-- info: 'ModalDistribution.LowerBound.Exposure.exact_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.Exposure.exact_witness

/-- info: 'ModalDistribution.LowerBound.Causal.protocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.Causal.protocol_correct

/-- info: 'ModalDistribution.LowerBound.Causal.completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.Causal.completion

/-- info: 'ModalDistribution.LowerBound.Causal.protocol_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.Causal.protocol_covers

/-- info: 'ModalDistribution.LowerBound.HBB4.OwnVoteRecovery.finiteProtocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.OwnVoteRecovery.finiteProtocol_correct

/-- info: 'ModalDistribution.LowerBound.HBB4.OwnVoteRecovery.finiteProtocol_hidingCompletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.OwnVoteRecovery.finiteProtocol_hidingCompletion

/-- info: 'ModalDistribution.LowerBound.HBB4.OwnVoteRecovery.finite_depth_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.OwnVoteRecovery.finite_depth_tight

/-- info: 'ModalDistribution.LowerBound.HBB4.OwnVoteRecovery.protocol_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.OwnVoteRecovery.protocol_covers

/-- info: 'ModalDistribution.LowerBound.HBB4.OwnVoteRecovery.delivery_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.OwnVoteRecovery.delivery_lower_bound

/-- info: 'ModalDistribution.LowerBound.HBB4.DriverCandidate.no_protocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.DriverCandidate.no_protocol

/-- info: 'ModalDistribution.LowerBound.HBB4.CappedVoteSafety.conflict_yields_strict_depth_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.CappedVoteSafety.conflict_yields_strict_depth_chain

/-- info: 'ModalDistribution.LowerBound.HBB4.CappedVoteSafety.conflict_exposes_fuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.CappedVoteSafety.conflict_exposes_fuses

/-- info: 'ModalDistribution.LowerBound.FuseScheduleLimit.early_delivery_stops_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.FuseScheduleLimit.early_delivery_stops_schedule

/-- info: 'ModalDistribution.LowerBound.EncodedCausal.protocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.EncodedCausal.protocol_correct

/-- info: 'ModalDistribution.LowerBound.EncodedCausal.completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.EncodedCausal.completion

/-- info: 'ModalDistribution.LowerBound.EncodedCausal.protocol_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.EncodedCausal.protocol_covers

/-- info: 'ModalDistribution.LowerBound.EncodedCausal.Witness.fair_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.EncodedCausal.Witness.fair_exact

/-- info: 'ModalDistribution.LowerBound.EncodedCausal.Witness.exists_protocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.EncodedCausal.Witness.exists_protocol

/-- info: 'ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete.protocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete.protocol_correct

/-- info: 'ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete.completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete.completion

/-- info: 'ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete.hidingCompletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete.hidingCompletion

/-- info: 'ModalDistribution.LowerBound.OrderedCertificateDepth.early_certificate_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.OrderedCertificateDepth.early_certificate_depth

/-- info: 'ModalDistribution.LowerBound.HBB4.Local.MatchingClock.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.MatchingClock.correct

/-- info: 'ModalDistribution.LowerBound.HBB4.Local.MatchingClock.hiding_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.MatchingClock.hiding_completion

/-- info: 'ModalDistribution.LowerBound.HBB4.Local.MatchingClock.fair_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.MatchingClock.fair_exact

/-- info: 'ModalDistribution.LowerBound.HBB4.Local.MatchingClock.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.MatchingClock.lower_bound

/-! ## Combined recovery and topology-specific counterexamples -/

/-- info: 'ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete.DeliveryInvariant.goodCaseProtocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete.DeliveryInvariant.goodCaseProtocol

/-- info: 'ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Concrete.exists_protocol_of_deliveryInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Concrete.exists_protocol_of_deliveryInvariant

/-- info: 'ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Concrete.Crossed.paired_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Concrete.Crossed.paired_witnesses

/-- info: 'ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled.Run.goodCaseProtocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled.Run.goodCaseProtocol

/-- info: 'ModalDistribution.LowerBound.HBB4.FastRecovery.Concrete.DeliveryInvariant.goodCaseProtocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.FastRecovery.Concrete.DeliveryInvariant.goodCaseProtocol

/-- info: 'ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled.Run.exists_protocol_of_deliveryInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled.Run.exists_protocol_of_deliveryInvariant

/-- info: 'ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled.Run.protocol_fastGuarantees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled.Run.protocol_fastGuarantees

/-- info: 'ModalDistribution.LowerBound.TopologyDepth.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.TopologyDepth.correct

/-- info: 'ModalDistribution.LowerBound.TopologyDepth.hidingCompletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.TopologyDepth.hidingCompletion

/-- info: 'ModalDistribution.LowerBound.TopologyDepth.Star.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.TopologyDepth.Star.exact

/-- info: 'ModalDistribution.LowerBound.TopologyDepth.Star.at_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.TopologyDepth.Star.at_depth

/-- info: 'ModalDistribution.LowerBound.TopologyDepth.Star.changing_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.TopologyDepth.Star.changing_exact

/-- info: 'ModalDistribution.LowerBound.TopologyDepth.Permutation.star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.TopologyDepth.Permutation.star

/-- info: 'ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled.Run.allLive_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled.Run.allLive_both

/-- info: 'ModalDistribution.LowerBound.HBB4.UniversalRecovery.exists_protocol_everywhere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.UniversalRecovery.exists_protocol_everywhere

/-- info: 'ModalDistribution.LowerBound.HBB4.Local.MatchingClock.genericEnvStable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.MatchingClock.genericEnvStable

/-- info: 'ModalDistribution.LowerBound.HBB4.Local.MatchingClock.no_goodCase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.MatchingClock.no_goodCase

/-- info: 'ModalDistribution.LowerBound.HBB4.Local.MatchingClock.protocol_goodCase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.Local.MatchingClock.protocol_goodCase

/-- info: 'ModalDistribution.LowerBound.TopologyDepth.Synthesis.optimum_of_exposure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.TopologyDepth.Synthesis.optimum_of_exposure

/-- info: 'ModalDistribution.LowerBound.TopologyDepth.Star.Exposure.optimum_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.TopologyDepth.Star.Exposure.optimum_two

/-- info: 'ModalDistribution.LowerBound.TopologyDepth.Star.Exposure.exact_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.TopologyDepth.Star.Exposure.exact_change

/-- info: 'ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled.NaturalExample.all_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled.NaturalExample.all_inputs

/-- info: 'ModalDistribution.LowerBound.TopologyDepth.Synthesis.Zero.optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.TopologyDepth.Synthesis.Zero.optimum

/-- info: 'ModalDistribution.LowerBound.TopologyDepth.Synthesis.Zero.tri_optimum_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.TopologyDepth.Synthesis.Zero.tri_optimum_four

/-! ## Effective instance optimality and exact topology examples -/

/-- info: 'ModalDistribution.LowerBound.TopologyDepth.Synthesis.HBB4CLocal.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.TopologyDepth.Synthesis.HBB4CLocal.upper

/-- info: 'ModalDistribution.LowerBound.HistoryOptimalityObstruction.Finite.optimum_five_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HistoryOptimalityObstruction.Finite.optimum_five_iff

/-- info: 'ModalDistribution.LowerBound.HistoryOptimalityObstruction.Finite.Three.realizable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HistoryOptimalityObstruction.Finite.Three.realizable_iff

/-- info: 'ModalDistribution.LowerBound.HistoryOptimalityObstruction.Finite.earlyPrefix_iff_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HistoryOptimalityObstruction.Finite.earlyPrefix_iff_none

/-- info: 'ModalDistribution.LowerBound.HistoryOptimalityObstruction.Computable.correlationb_eq_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HistoryOptimalityObstruction.Computable.correlationb_eq_true

/-- info: 'ModalDistribution.LowerBound.HistoryOptimalityObstruction.Computable.finite_cutoff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HistoryOptimalityObstruction.Computable.finite_cutoff

/-- info: 'ModalDistribution.LowerBound.HistoryOptimalityObstruction.Machines.optimum_five_iff_halts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HistoryOptimalityObstruction.Machines.optimum_five_iff_halts

/-- info: 'ModalDistribution.LowerBound.HistoryOptimalityObstruction.Machines.optimum_three_iff_not_halts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HistoryOptimalityObstruction.Machines.optimum_three_iff_not_halts

/-- info: 'ModalDistribution.LowerBound.HistoryOptimalityObstruction.Machines.bounds_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HistoryOptimalityObstruction.Machines.bounds_correct

/-- info: 'ModalDistribution.LowerBound.HistoryOptimalityObstruction.Finite.fast_upper_of_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HistoryOptimalityObstruction.Finite.fast_upper_of_none

/-- info: 'ModalDistribution.LowerBound.DepthBoundSelection.no_least_upper' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.DepthBoundSelection.no_least_upper

/-- info: 'ModalDistribution.LowerBound.DepthBoundSelection.no_greatest_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.DepthBoundSelection.no_greatest_lower

/-- info: 'ModalDistribution.LowerBound.TopologyDepth.Crossed.optimum_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.TopologyDepth.Crossed.optimum_four

/-- info: 'ModalDistribution.LowerBound.TopologyDepth.Principal.optimum_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.TopologyDepth.Principal.optimum_three

/-- info: 'ModalDistribution.LowerBound.HubFast.Star.combined_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HubFast.Star.combined_budget

/-- info: 'ModalDistribution.LowerBound.HubFast.Star.actual_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HubFast.Star.actual_fast

/-- info: 'ModalDistribution.LowerBound.HubFast.Exposure.exact_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HubFast.Exposure.exact_change

/-- info: 'ModalDistribution.LowerBound.HubFast.Executable.permittedCheck_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HubFast.Executable.permittedCheck_spec



/-! Delivery-invariant computation and finite exposure environment checks. -/

/-- info: 'ModalDistribution.LowerBound.HonestConeFinite.distinct_worlds_bound_of_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HonestConeFinite.distinct_worlds_bound_of_cap

/-- info: 'ModalDistribution.LowerBound.ExposureProfileEnvironment.environment_iff_same_sequential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.ExposureProfileEnvironment.environment_iff_same_sequential

/-- info: 'ModalDistribution.LowerBound.ExposureProfileEnvironment.finite_environment_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.ExposureProfileEnvironment.finite_environment_spec

/-- info: 'ModalDistribution.LowerBound.ExposureProfileEnvironment.fromRows_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.ExposureProfileEnvironment.fromRows_spec

/-- info: 'ModalDistribution.LowerBound.InvariantHistoryOptimality.invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.InvariantHistoryOptimality.invariant

/-- info: 'ModalDistribution.LowerBound.InvariantHistoryOptimality.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.InvariantHistoryOptimality.stable

/-- info: 'ModalDistribution.LowerBound.InvariantHistoryOptimality.tickInvariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.InvariantHistoryOptimality.tickInvariant

/-- info: 'ModalDistribution.LowerBound.InvariantHistoryOptimality.realizable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.InvariantHistoryOptimality.realizable_iff

/-- info: 'ModalDistribution.LowerBound.InvariantHistoryOptimality.Computable.correlationb_eq_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.InvariantHistoryOptimality.Computable.correlationb_eq_true

/-- info: 'ModalDistribution.LowerBound.InvariantHistoryOptimality.Computable.Machines.optimum_three_iff_not_halts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.InvariantHistoryOptimality.Computable.Machines.optimum_three_iff_not_halts

/-- info: 'ModalDistribution.LowerBound.InvariantHistoryOptimality.Computable.Machines.optimum_four_iff_halts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.InvariantHistoryOptimality.Computable.Machines.optimum_four_iff_halts

/-- info: 'ModalDistribution.LowerBound.InvariantHistoryOptimality.Computable.Machines.earlyPair_iff_not_halts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.InvariantHistoryOptimality.Computable.Machines.earlyPair_iff_not_halts

/-- info: 'ModalDistribution.LowerBound.InvariantHistoryOptimality.Computable.Machines.bounds_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.InvariantHistoryOptimality.Computable.Machines.bounds_correct

/-- info: 'ModalDistribution.LowerBound.InvariantHistoryOptimality.Computable.finite_cutoff_optimum_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.InvariantHistoryOptimality.Computable.finite_cutoff_optimum_gap

/-- info: 'ModalDistribution.LowerBound.PayloadHistoryClock.Values.binary_restrictions_do_not_determine_optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.PayloadHistoryClock.Values.binary_restrictions_do_not_determine_optimum

/-- info: 'ModalDistribution.LowerBound.PayloadHistoryClock.Values.Scope.not_exposure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.PayloadHistoryClock.Values.Scope.not_exposure

/-- info: 'ModalDistribution.LowerBound.PayloadHistoryClock.Values.Computable.correlationb_eq_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.PayloadHistoryClock.Values.Computable.correlationb_eq_true

/-- info: 'ModalDistribution.LowerBound.ValueRelabelObstruction.Compression.correlation_changes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.ValueRelabelObstruction.Compression.correlation_changes


/-- info: 'ModalDistribution.LowerBound.TopologyDepth.Fuse.finite_optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.TopologyDepth.Fuse.finite_optimum

/-- info: 'ModalDistribution.LowerBound.FiniteExposureSynthesis.constant_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.FiniteExposureSynthesis.constant_total

/-- info: 'ModalDistribution.LowerBound.SeedProtectedOptimum.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SeedProtectedOptimum.complete

/-- info: 'ModalDistribution.LowerBound.SeedProtectedOptimum.synthesize_optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SeedProtectedOptimum.synthesize_optimum

/-- info: 'ModalDistribution.LowerBound.DepthTwoClassification.cap_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.DepthTwoClassification.cap_two_iff

/-- info: 'ModalDistribution.LowerBound.FiniteSeedSyntax.finite_candidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.FiniteSeedSyntax.finite_candidates

/-- info: 'ModalDistribution.LowerBound.HistoryAutomorphismTransport.realizable_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HistoryAutomorphismTransport.realizable_transport

/-- info: 'ModalDistribution.LowerBound.EventLabelProtocolTransport.realizable_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.EventLabelProtocolTransport.realizable_transport

/-- info: 'ModalDistribution.LowerBound.ExposureSeedFiniteTest.checks_of_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.ExposureSeedFiniteTest.checks_of_extension

/-- info: 'ModalDistribution.LowerBound.SeedWitnessPruning.conditions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SeedWitnessPruning.conditions

/-- info: 'ModalDistribution.LowerBound.SeedOptimumSearch.Fast.compiled_fast_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SeedOptimumSearch.Fast.compiled_fast_three

/-- info: 'ModalDistribution.LowerBound.StaticExposureSynthesis.checked_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.StaticExposureSynthesis.checked_rows

/-- info: 'ModalDistribution.LowerBound.StaticExposureSynthesis.zero_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.StaticExposureSynthesis.zero_budget

/-- info: 'ModalDistribution.LowerBound.SeedClassFixedRowsCheck.check_iff_fixedRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SeedClassFixedRowsCheck.check_iff_fixedRows

/-- info: 'ModalDistribution.LowerBound.SeedClass.environment_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SeedClass.environment_eq_zero

/-- info: 'ModalDistribution.LowerBound.SeedClassOptimum.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SeedClassOptimum.complete

/-- info: 'ModalDistribution.LowerBound.SeedClassOptimum.select_iff_realizableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SeedClassOptimum.select_iff_realizableOn

/-- info: 'ModalDistribution.LowerBound.SeedClassOptimum.synthesize_optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SeedClassOptimum.synthesize_optimum

/-- info: 'ModalDistribution.LowerBound.SeedClassOptimumSearch.Fast.compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SeedClassOptimumSearch.Fast.compiled

/-- info: 'ModalDistribution.LowerBound.SeedClassOptimumSearch.Fast.compiled_fast_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SeedClassOptimumSearch.Fast.compiled_fast_three

/-- info: 'ModalDistribution.LowerBound.SeedClass.Executable.parametersCheck_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SeedClass.Executable.parametersCheck_spec

/-- info: 'ModalDistribution.LowerBound.SeedClass.Fast.Executable.perform_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SeedClass.Fast.Executable.perform_spec

/-- info: 'ModalDistribution.LowerBound.ProtectedExposureSynthesis.checked_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.ProtectedExposureSynthesis.checked_rows

/-- info: 'ModalDistribution.LowerBound.ProtectedExposureSynthesis.protected_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.ProtectedExposureSynthesis.protected_zero

/-- info: 'ModalDistribution.LowerBound.SeedClassScopedRowsCheck.check_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SeedClassScopedRowsCheck.check_spec

/-- info: 'ModalDistribution.LowerBound.SeedClass.Scoped.environment_eq_reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SeedClass.Scoped.environment_eq_reduced

/-- info: 'ModalDistribution.LowerBound.SeedClassScopedOptimum.select_iff_realizableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SeedClassScopedOptimum.select_iff_realizableOn

/-- info: 'ModalDistribution.LowerBound.SeedClassScopedOptimum.synthesize_optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SeedClassScopedOptimum.synthesize_optimum

/-- info: 'ModalDistribution.LowerBound.SeedClassScopedOptimumSearch.Fast.compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SeedClassScopedOptimumSearch.Fast.compiled

/-- info: 'ModalDistribution.LowerBound.SeedClassScopedOptimumSearch.Fast.compiled_fast_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SeedClassScopedOptimumSearch.Fast.compiled_fast_three

/-- info: 'ModalDistribution.LowerBound.SeedClassScopedOptimumSearch.Fast.perform_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SeedClassScopedOptimumSearch.Fast.perform_spec

/-- info: 'ModalDistribution.LowerBound.ProtectedExposureExecution.not_fixed_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.ProtectedExposureExecution.not_fixed_rows

/-- info: 'ModalDistribution.LowerBound.OrdinaryCompletionProfiles.fair_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.OrdinaryCompletionProfiles.fair_completion

/-- info: 'ModalDistribution.LowerBound.FiniteFrontierTypes.Executable.transfer_nonempty_of_summary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.FiniteFrontierTypes.Executable.transfer_nonempty_of_summary

/-- info: 'ModalDistribution.LowerBound.SeedPairLocality.checks_of_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SeedPairLocality.checks_of_pairs

/-- info: 'ModalDistribution.LowerBound.SeedPairLocality.pairs_of_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SeedPairLocality.pairs_of_extension

/-- info: 'ModalDistribution.LowerBound.ChangingExposureOptimumComplete.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.ChangingExposureOptimumComplete.complete

/-- info: 'ModalDistribution.LowerBound.ChangingExposureOptimum.select_iff_realizableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.ChangingExposureOptimum.select_iff_realizableOn

/-- info: 'ModalDistribution.LowerBound.ChangingExposureOptimum.synthesize_optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.ChangingExposureOptimum.synthesize_optimum

/-- info: 'ModalDistribution.LowerBound.ChangingExposureOptimum.Fast.synthesize_optimal_protocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.ChangingExposureOptimum.Fast.synthesize_optimal_protocol

/-- info: 'ModalDistribution.LowerBound.ChangingExposureOptimum.known_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.ChangingExposureOptimum.known_depth

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerFast.protocol_hiding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.GuardedLearnerFast.protocol_hiding

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerFast.protocol_fastGuarantees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.GuardedLearnerFast.protocol_fastGuarantees

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerFast.Completion.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.GuardedLearnerFast.Completion.terminal

/-- info: 'ModalDistribution.LowerBound.ChangingExposureOptimum.Fast.rulesCheck_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.ChangingExposureOptimum.Fast.rulesCheck_spec

/-- info: 'ModalDistribution.LowerBound.ChangingExposureOptimum.Fast.perform_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.ChangingExposureOptimum.Fast.perform_spec

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationRepresentativeSize.reps_outer_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.FiniteContinuationRepresentativeSize.reps_outer_length

/-- info: 'ModalDistribution.LowerBound.ChangingExposureStartupOptimum.synthesize_optimal_protocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.ChangingExposureStartupOptimum.synthesize_optimal_protocol

/-- info: 'ModalDistribution.LowerBound.ChangingExposureStartupOptimum.rulesCheck_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.ChangingExposureStartupOptimum.rulesCheck_spec

/-- info: 'ModalDistribution.LowerBound.ChangingExposureStartupOptimum.perform_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.ChangingExposureStartupOptimum.perform_spec

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationEnrichment.enrich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.FiniteContinuationEnrichment.enrich

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationKernel.rejected_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.FiniteContinuationKernel.rejected_seed

/-- info: 'ModalDistribution.LowerBound.FiniteSafetyKernel.check_conjunction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.FiniteSafetyKernel.check_conjunction

/-- info: 'ModalDistribution.LowerBound.ProposalKnowledgeFootprint.exposure_quorum_hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.ProposalKnowledgeFootprint.exposure_quorum_hits

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationPairChecks.checks_of_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.FiniteContinuationPairChecks.checks_of_pairs

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationPairChecks.checks_iff_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.FiniteContinuationPairChecks.checks_iff_pairs

/-- info: 'ModalDistribution.LowerBound.UnarySeedSanitization.full_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.UnarySeedSanitization.full_seed

/-- info: 'ModalDistribution.LowerBound.SelectedUnaryProtocolExtraction.from_realizable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SelectedUnaryProtocolExtraction.from_realizable

/-- info: 'ModalDistribution.LowerBound.FiniteUnaryCopies.finite_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.FiniteUnaryCopies.finite_family

/-- info: 'ModalDistribution.LowerBound.FiniteUnaryCloneAcceptance.parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.FiniteUnaryCloneAcceptance.parameters

/-- info: 'ModalDistribution.LowerBound.FiniteSeedAcceptanceAssembly.parameters_iff_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.FiniteSeedAcceptanceAssembly.parameters_iff_pairs

/-- info: 'ModalDistribution.LowerBound.SelectedPayloadCutoff.iff_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SelectedPayloadCutoff.iff_full

/-- info: 'ModalDistribution.LowerBound.SelectedPayloadCutoff.testPayloads_iff_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SelectedPayloadCutoff.testPayloads_iff_full

/-- info: 'ModalDistribution.LowerBound.PayloadCutoffSearch.check_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.PayloadCutoffSearch.check_spec

/-- info: 'ModalDistribution.LowerBound.PayloadCutoffSearch.synthesize_optimal_protocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.PayloadCutoffSearch.synthesize_optimal_protocol

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerFast.ValuePool.protocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.GuardedLearnerFast.ValuePool.protocol_correct

/-- info: 'ModalDistribution.LowerBound.SeedFamilySafety.safe_agrees_with_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SeedFamilySafety.safe_agrees_with_seed

/-- info: 'ModalDistribution.LowerBound.SeedFamilySeals.graft_environment_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.SeedFamilySeals.graft_environment_iff
