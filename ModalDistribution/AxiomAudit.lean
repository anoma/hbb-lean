import ModalDistribution.Examples.ThyHBB1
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
import ModalDistribution.LowerBound.BallotRecoveryWitness
import ModalDistribution.LowerBound.BallotRecoveryModel
import ModalDistribution.LowerBound.BallotRecoveryFuse
import ModalDistribution.LowerBound.BallotRecoveryFreeWitness
import ModalDistribution.LowerBound.BallotRecoveryFreeFuse
import ModalDistribution.LowerBound.BallotRecoveryRoundsFuse
import ModalDistribution.LowerBound.BallotRecoveryQuorumsThreshold
import ModalDistribution.LowerBound.BallotRecoveryDepth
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

/-- info: 'ModalDistribution.LowerBound.BR.no_moverD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.no_moverD

/-- info: 'ModalDistribution.LowerBound.BR.no_moverT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.no_moverT

/-- info: 'ModalDistribution.LowerBound.BR.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.agreement

/-- info: 'ModalDistribution.LowerBound.BR.agreement_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.agreement_events

/-- info: 'ModalDistribution.LowerBound.BR.agreement_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.agreement_model

/-- info: 'ModalDistribution.LowerBound.BR.sup_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.sup_unique

/-- info: 'ModalDistribution.LowerBound.BR.sup_of_delivered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.sup_of_delivered

/-- info: 'ModalDistribution.LowerBound.BR.livenessTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.livenessTwo

/-- info: 'ModalDistribution.LowerBound.BR.livenessOne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.livenessOne

/-- info: 'ModalDistribution.LowerBound.BR.sup_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.sup_step

/-- info: 'ModalDistribution.LowerBound.BR.Good.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.Good.step

/-- info: 'ModalDistribution.LowerBound.BR.rank_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.rank_lt

/-- info: 'ModalDistribution.LowerBound.BR.completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.completion

/-- info: 'ModalDistribution.LowerBound.BR.completion_delivers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.completion_delivers

/-- info: 'ModalDistribution.LowerBound.BR.completion_delivers_proposal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.completion_delivers_proposal

/-- info: 'ModalDistribution.LowerBound.BR.Witness.rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.Witness.rules

/-- info: 'ModalDistribution.LowerBound.BR.Witness.env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.Witness.env

/-- info: 'ModalDistribution.LowerBound.BR.Witness.envL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.Witness.envL

/-- info: 'ModalDistribution.LowerBound.BR.Witness.fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.Witness.fair

/-- info: 'ModalDistribution.LowerBound.BR.Witness.forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.Witness.forward

/-- info: 'ModalDistribution.LowerBound.BR.Witness.envC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.Witness.envC

/-- info: 'ModalDistribution.LowerBound.BR.Witness.delivers_from_echoes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.Witness.delivers_from_echoes

/-- info: 'ModalDistribution.LowerBound.BR.Witness.nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.Witness.nonvacuous

/-- info: 'ModalDistribution.LowerBound.BR.brProtocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.brProtocol

/-- info: 'ModalDistribution.LowerBound.BR.brProtocol_hidingCompletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.brProtocol_hidingCompletion

/-- info: 'ModalDistribution.LowerBound.BR.brProtocol_correctOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.brProtocol_correctOn

/-- info: 'ModalDistribution.LowerBound.BR.brProtocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.brProtocol_correct

/-- info: 'ModalDistribution.LowerBound.BR.Fuse.protocol_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.Fuse.protocol_covers

/-- info: 'ModalDistribution.LowerBound.BR.Fuse.depth_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.Fuse.depth_bound

/-- info: 'ModalDistribution.LowerBound.BR.Fuse.exact_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.Fuse.exact_witness

/-- info: 'ModalDistribution.LowerBound.BR.Fuse.finiteProtocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.Fuse.finiteProtocol_correct

/-- info: 'ModalDistribution.LowerBound.BR.Fuse.finiteProtocol_depth_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.Fuse.finiteProtocol_depth_bound

/-- info: 'ModalDistribution.LowerBound.BR.Fuse.finite_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BR.Fuse.finite_optimal

/-- info: 'ModalDistribution.LowerBound.BRF.stepD' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.stepD

/-- info: 'ModalDistribution.LowerBound.BRF.stepS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.stepS

/-- info: 'ModalDistribution.LowerBound.BRF.no_moverD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.no_moverD

/-- info: 'ModalDistribution.LowerBound.BRF.no_moverT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.no_moverT

/-- info: 'ModalDistribution.LowerBound.BRF.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.agreement

/-- info: 'ModalDistribution.LowerBound.BRF.agreement_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.agreement_events

/-- info: 'ModalDistribution.LowerBound.BRF.sup_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.sup_unique

/-- info: 'ModalDistribution.LowerBound.BRF.sup_of_delivered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.sup_of_delivered

/-- info: 'ModalDistribution.LowerBound.BRF.livenessTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.livenessTwo

/-- info: 'ModalDistribution.LowerBound.BRF.livenessOne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.livenessOne

/-- info: 'ModalDistribution.LowerBound.BRF.EnvF.of_envC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.EnvF.of_envC

/-- info: 'ModalDistribution.LowerBound.BRF.sup_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.sup_step

/-- info: 'ModalDistribution.LowerBound.BRF.Good.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.Good.step

/-- info: 'ModalDistribution.LowerBound.BRF.rank_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.rank_lt

/-- info: 'ModalDistribution.LowerBound.BRF.completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.completion

/-- info: 'ModalDistribution.LowerBound.BRF.completion_delivers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.completion_delivers

/-- info: 'ModalDistribution.LowerBound.BRF.completion_delivers_proposal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.completion_delivers_proposal

/-- info: 'ModalDistribution.LowerBound.BRF.Witness.nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.Witness.nonvacuous

/-- info: 'ModalDistribution.LowerBound.BRF.Witness.delivers_from_echoes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.Witness.delivers_from_echoes

/-- info: 'ModalDistribution.LowerBound.BRF.brfProtocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.brfProtocol

/-- info: 'ModalDistribution.LowerBound.BRF.brfProtocol_hidingCompletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.brfProtocol_hidingCompletion

/-- info: 'ModalDistribution.LowerBound.BRF.brfProtocol_correctOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.brfProtocol_correctOn

/-- info: 'ModalDistribution.LowerBound.BRF.brfProtocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.brfProtocol_correct

/-- info: 'ModalDistribution.LowerBound.BRF.Fuse.envF_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.Fuse.envF_of

/-- info: 'ModalDistribution.LowerBound.BRF.Fuse.protocol_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.Fuse.protocol_covers

/-- info: 'ModalDistribution.LowerBound.BRF.Fuse.depth_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.Fuse.depth_bound

/-- info: 'ModalDistribution.LowerBound.BRF.Fuse.exact_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.Fuse.exact_witness

/-- info: 'ModalDistribution.LowerBound.BRF.Fuse.protocolX_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.Fuse.protocolX_correct

/-- info: 'ModalDistribution.LowerBound.BRF.Fuse.protocolX_hidingCompletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.Fuse.protocolX_hidingCompletion

/-- info: 'ModalDistribution.LowerBound.BRF.Fuse.two_exposed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.Fuse.two_exposed

/-- info: 'ModalDistribution.LowerBound.BRF.Fuse.finite_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRF.Fuse.finite_optimal

/-- info: 'ModalDistribution.LowerBound.BRK.stepD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.stepD

/-- info: 'ModalDistribution.LowerBound.BRK.descS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.descS

/-- info: 'ModalDistribution.LowerBound.BRK.stepS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.stepS

/-- info: 'ModalDistribution.LowerBound.BRK.no_moverD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.no_moverD

/-- info: 'ModalDistribution.LowerBound.BRK.no_moverT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.no_moverT

/-- info: 'ModalDistribution.LowerBound.BRK.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.agreement

/-- info: 'ModalDistribution.LowerBound.BRK.agreement_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.agreement_events

/-- info: 'ModalDistribution.LowerBound.BRK.sup_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.sup_unique

/-- info: 'ModalDistribution.LowerBound.BRK.sup_of_delivered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.sup_of_delivered

/-- info: 'ModalDistribution.LowerBound.BRK.livenessTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.livenessTwo

/-- info: 'ModalDistribution.LowerBound.BRK.livenessOne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.livenessOne

/-- info: 'ModalDistribution.LowerBound.BRK.EnvK.of_envF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.EnvK.of_envF

/-- info: 'ModalDistribution.LowerBound.BRK.sup_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.sup_step

/-- info: 'ModalDistribution.LowerBound.BRK.Good.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.Good.step

/-- info: 'ModalDistribution.LowerBound.BRK.rank_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.rank_lt

/-- info: 'ModalDistribution.LowerBound.BRK.completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.completion

/-- info: 'ModalDistribution.LowerBound.BRK.completion_delivers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.completion_delivers

/-- info: 'ModalDistribution.LowerBound.BRK.completion_delivers_proposal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.completion_delivers_proposal

/-- info: 'ModalDistribution.LowerBound.BRK.brkProtocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.brkProtocol

/-- info: 'ModalDistribution.LowerBound.BRK.brkProtocol_hidingCompletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.brkProtocol_hidingCompletion

/-- info: 'ModalDistribution.LowerBound.BRK.brkProtocol_correctOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.brkProtocol_correctOn

/-- info: 'ModalDistribution.LowerBound.BRK.brkProtocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.brkProtocol_correct

/-- info: 'ModalDistribution.LowerBound.BRK.Fuse.envK_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.Fuse.envK_of

/-- info: 'ModalDistribution.LowerBound.BRK.Fuse.protocol_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.Fuse.protocol_covers

/-- info: 'ModalDistribution.LowerBound.BRK.Fuse.depth_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.Fuse.depth_bound

/-- info: 'ModalDistribution.LowerBound.BRK.Fuse.exact_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.Fuse.exact_witness

/-- info: 'ModalDistribution.LowerBound.BRK.Fuse.finiteProtocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.Fuse.finiteProtocol_correct

/-- info: 'ModalDistribution.LowerBound.BRK.Fuse.finite_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.Fuse.finite_optimal

/-- info: 'ModalDistribution.LowerBound.BRM.EnvM.meet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.EnvM.meet

/-- info: 'ModalDistribution.LowerBound.BRM.direct_of_sup' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.direct_of_sup

/-- info: 'ModalDistribution.LowerBound.BRM.full_unique' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.full_unique

/-- info: 'ModalDistribution.LowerBound.BRM.stepD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.stepD

/-- info: 'ModalDistribution.LowerBound.BRM.no_moverD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.no_moverD

/-- info: 'ModalDistribution.LowerBound.BRM.stepS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.stepS

/-- info: 'ModalDistribution.LowerBound.BRM.stepT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.stepT

/-- info: 'ModalDistribution.LowerBound.BRM.no_moverT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.no_moverT

/-- info: 'ModalDistribution.LowerBound.BRM.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.agreement

/-- info: 'ModalDistribution.LowerBound.BRM.agreement_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.agreement_events

/-- info: 'ModalDistribution.LowerBound.BRM.sup_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.sup_unique

/-- info: 'ModalDistribution.LowerBound.BRM.DecOK.restrict' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.DecOK.restrict

/-- info: 'ModalDistribution.LowerBound.BRM.sup_of_delivered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.sup_of_delivered

/-- info: 'ModalDistribution.LowerBound.BRM.livenessTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.livenessTwo

/-- info: 'ModalDistribution.LowerBound.BRM.livenessOne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.livenessOne

/-- info: 'ModalDistribution.LowerBound.BRM.EnvM.transfer' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.EnvM.transfer

/-- info: 'ModalDistribution.LowerBound.BRM.EnvM.of_envF' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.EnvM.of_envF

/-- info: 'ModalDistribution.LowerBound.BRM.sup_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.sup_step

/-- info: 'ModalDistribution.LowerBound.BRM.Good.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.Good.step

/-- info: 'ModalDistribution.LowerBound.BRM.decOK_of_sat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.decOK_of_sat

/-- info: 'ModalDistribution.LowerBound.BRM.rank_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.rank_lt

/-- info: 'ModalDistribution.LowerBound.BRM.completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.completion

/-- info: 'ModalDistribution.LowerBound.BRM.completion_delivers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.completion_delivers

/-- info: 'ModalDistribution.LowerBound.BRM.completion_delivers_proposal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.completion_delivers_proposal

/-- info: 'ModalDistribution.LowerBound.BRM.fair_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.fair_extension

/-- info: 'ModalDistribution.LowerBound.BRM.brmProtocol_hidingCompletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.brmProtocol_hidingCompletion

/-- info: 'ModalDistribution.LowerBound.BRM.brmProtocol_correctOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.brmProtocol_correctOn

/-- info: 'ModalDistribution.LowerBound.BRM.brmProtocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.brmProtocol_correct

/-- info: 'ModalDistribution.LowerBound.BRM.envOK_of_envM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.envOK_of_envM

/-- info: 'ModalDistribution.LowerBound.BRM.Threshold.envM_of_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.Threshold.envM_of_safe

/-- info: 'ModalDistribution.LowerBound.BRM.Threshold.safe_of_envOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.Threshold.safe_of_envOK

/-- info: 'ModalDistribution.LowerBound.BRM.Threshold.protocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.Threshold.protocol_correct

/-- info: 'ModalDistribution.LowerBound.BRM.Threshold.protocol_hidingCompletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.Threshold.protocol_hidingCompletion

/-- info: 'ModalDistribution.LowerBound.BRM.Threshold.protocol_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.Threshold.protocol_covers

/-- info: 'ModalDistribution.LowerBound.BRM.Threshold.exact_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.Threshold.exact_witness

/-- info: 'ModalDistribution.LowerBound.BRM.Threshold.two_exposed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.Threshold.two_exposed

/-- info: 'ModalDistribution.LowerBound.BRM.Threshold.summary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.Threshold.summary

/-- info: 'ModalDistribution.LowerBound.BRK.Steps.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.Steps.mono

/-- info: 'ModalDistribution.LowerBound.BRK.EnvK.steps_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.EnvK.steps_le

/-- info: 'ModalDistribution.LowerBound.BRK.EnvK.steps_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.EnvK.steps_bound

/-- info: 'ModalDistribution.LowerBound.BRK.EnvK.of_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.EnvK.of_steps

/-- info: 'ModalDistribution.LowerBound.BRK.steps_of_depthChain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.steps_of_depthChain

/-- info: 'ModalDistribution.LowerBound.BRK.depthLE_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.depthLE_of_steps

/-- info: 'ModalDistribution.LowerBound.BRK.depthLE_of_envK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.depthLE_of_envK

/-- info: 'ModalDistribution.LowerBound.BRK.brkProtocol_depthLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRK.brkProtocol_depthLE

/-- info: 'ModalDistribution.LowerBound.BRM.EnvM.steps_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.EnvM.steps_le

/-- info: 'ModalDistribution.LowerBound.BRM.depthLE_of_envM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.depthLE_of_envM

/-- info: 'ModalDistribution.LowerBound.BRM.brmProtocol_depthLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.brmProtocol_depthLE

/-- info: 'ModalDistribution.LowerBound.BRM.Threshold.depthLE_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.Threshold.depthLE_one

/-- info: 'ModalDistribution.LowerBound.BRM.Threshold.not_depthLE_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.BRM.Threshold.not_depthLE_zero
