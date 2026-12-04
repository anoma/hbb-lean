import ModalDistribution.LowerBound.ConstantTotalOptimalProtocol
import ModalDistribution.LowerBound.ConstantTotalSelectedProtocol
import ModalDistribution.LowerBound.RichSeedCompiledExecutable
import ModalDistribution.LowerBound.ConstantTotalEnvironmentCertificate
import ModalDistribution.LowerBound.PayloadDomainRestrictionExact
import ModalDistribution.LowerBound.CountableUnaryCopies

/-! Kernel axiom gates for update 10. -/

/-- info: 'ModalDistribution.LowerBound.ConstantTotalRuleCompiler.compile_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.ConstantTotalRuleCompiler.compile_spec

/-- info: 'ModalDistribution.LowerBound.ConstantTotalRuleCompiler.compile_check_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.ConstantTotalRuleCompiler.compile_check_spec

/-- info: 'ModalDistribution.LowerBound.RichSeedCompiledExecutable.protocol_check_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.RichSeedCompiledExecutable.protocol_check_spec

/-- info: 'ModalDistribution.LowerBound.DepthThreeClassification.depthCheck_optimum_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.DepthThreeClassification.depthCheck_optimum_budget

/-- info: 'ModalDistribution.LowerBound.TripleQuorumLower.cap_three_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.TripleQuorumLower.cap_three_boundary

/-- info: 'ModalDistribution.LowerBound.ProtectedDepthTwoLower.cap_two_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.ProtectedDepthTwoLower.cap_two_boundary

/-- info: 'ModalDistribution.LowerBound.DoubleTripleFastCompiler.compile_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.DoubleTripleFastCompiler.compile_fast

/-- info: 'ModalDistribution.LowerBound.InfinitePayloadDepthClassification.nat_optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.InfinitePayloadDepthClassification.nat_optimum

/-- info: 'ModalDistribution.LowerBound.InfinitePayloadDepthClassification.finite_payload_equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.InfinitePayloadDepthClassification.finite_payload_equality

/-- info: 'ModalDistribution.LowerBound.ConstantTotalOptimalProtocol.synthesize_optimal_protocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.ConstantTotalOptimalProtocol.synthesize_optimal_protocol

/-- info: 'ModalDistribution.LowerBound.RichSeedFamilySafety.safeCheck_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.RichSeedFamilySafety.safeCheck_spec

/-- info: 'ModalDistribution.LowerBound.RichSeedFamilyFast.protocol_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.RichSeedFamilyFast.protocol_correct

/-- info: 'ModalDistribution.LowerBound.RichSeedFamilyFast.protocol_hiding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.RichSeedFamilyFast.protocol_hiding

/-- info: 'ModalDistribution.LowerBound.RichSeedFamilyFast.protocol_fastGuarantees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.RichSeedFamilyFast.protocol_fastGuarantees

/-- info: 'ModalDistribution.LowerBound.RichSeedFamilyFast.compile_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.RichSeedFamilyFast.compile_fast

/-- info: 'ModalDistribution.LowerBound.RichSeedFamilyFast.Executable.rulesCheck_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.RichSeedFamilyFast.Executable.rulesCheck_spec

/-- info: 'ModalDistribution.LowerBound.HubFast.fast_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.HubFast.fast_three

/-- info: 'ModalDistribution.LowerBound.PairToken.Fast.fast_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.PairToken.Fast.fast_three

/-- info: 'ModalDistribution.LowerBound.PairToken.Fast.Executable.rulesCheck_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.PairToken.Fast.Executable.rulesCheck_spec

/-- info: 'ModalDistribution.LowerBound.EmptySeedFast.within_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.EmptySeedFast.within_four

/-- info: 'ModalDistribution.LowerBound.EmptySeedFast.fast_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.EmptySeedFast.fast_three

/-- info: 'ModalDistribution.LowerBound.EmptySeedFast.Executable.protocol_check_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.EmptySeedFast.Executable.protocol_check_spec

/-- info: 'ModalDistribution.LowerBound.FiniteEnvironmentCertificate.check_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.FiniteEnvironmentCertificate.check_spec

/-- info: 'ModalDistribution.LowerBound.ConstantTotalEnvironmentCertificate.data_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.ConstantTotalEnvironmentCertificate.data_spec

/-- info: 'ModalDistribution.LowerBound.PayloadDomainRestriction.restriction_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.PayloadDomainRestriction.restriction_exact

/-- info: 'ModalDistribution.LowerBound.PayloadEnumerationObstruction.no_enumerable_protocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.PayloadEnumerationObstruction.no_enumerable_protocol

/-- info: 'ModalDistribution.LowerBound.PayloadEnumerationObstruction.bool_functions_not_listable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.PayloadEnumerationObstruction.bool_functions_not_listable

/-- info: 'ModalDistribution.LowerBound.CountableUnaryCopies.unary_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModalDistribution.LowerBound.CountableUnaryCopies.unary_family
