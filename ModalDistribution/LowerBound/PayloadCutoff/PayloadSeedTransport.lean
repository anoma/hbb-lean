import ModalDistribution.LowerBound.SyntaxTransport.PayloadProtocolTransport
import ModalDistribution.LowerBound.ExposureOptimum.ChangingExposureParameters
import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationChecksNecessary

/-! # Finite seeds under a permutation of payload slots

Transport acts only on proposal and delivery payload slots. The target learner,
whole quorum, designated author, topology, correlation rule and budgets remain
fixed. The finite guard tests for the renamed seed follow from the transported
original protocol, so no identification of finite state graphs is required.
-/

namespace ModalDistribution.LowerBound.PayloadSeedTransport

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureProfileEnvironment (Table QuorumBasis fromTable table_exposure)
open ExposureSeedProjection (SeedPermissions)
open SelectiveEventAutomorphism
open PayloadEventAutomorphism
open scoped PreHistory

variable {P V : Type} [Nonempty P]

abbrev Hist (P V : Type) := History P (signature V).EventType

def MemberImage (f : V ≃ V) (F G : Hist P V) : Prop :=
  ∀ w, w ∈ G.val ↔ ∃ u ∈ F.val, w = world (iso f) u

def target (f : V ≃ V) {T : Topology (signature V) P} (t : TopologyDepth.Synthesis.Target T) :
    TopologyDepth.Synthesis.Target T :=
  ⟨t.learner,f.toFun t.value,t.quorum,t.quorum_ok,t.deliverer,t.member,t.other⟩

theorem permissions (f : V ≃ V)
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (exposure : ExposureBased κ) {F G : Hist P V}
    (image : MemberImage f F G) (seed : SeedPermissions Proto T κ F) :
    SeedPermissions (PayloadProtocolTransport.protocol f Proto) T κ G := by
  intro d hd A label
  obtain ⟨w,hw,rfl⟩ := (image d).mp hd
  cases oldLabel : w.event with
  | none =>
    have null : (world (iso f) w).event = † := by
      change (iso f).equiv.toFun w.event = †
      rw [oldLabel,label_null]
    cases null.symm.trans label
  | some C =>
    obtain ⟨M,exec,topology,correlation,member⟩ := seed w hw C oldLabel
    refine ⟨model (iso f) M,?_,topology,?_,mem_map (iso f) member⟩
    · change inverseModel (iso f) (model (iso f) M) ∈ Proto.executions
      rwa [inverse_model]
    · apply PayloadProtocolTransport.correlation_of_inverse f κ exposure
      rw [inverse_model]
      exact correlation

omit [Nonempty P] in
theorem seed_input (f : V ≃ V) {F G : Hist P V} (image : MemberImage f F G)
    (κ : Correlation (signature V) P) (learners : Set V)
    (input : HonestExposureProvenance.SeedInput κ F learners) :
    HonestExposureProvenance.SeedInput κ G learners := by
  intro d hd a v label relevant
  obtain ⟨w,hw,rfl⟩ := (image d).mp hd
  have oldLabel : w.event = .some ⟨.deliverSlow,[a,f.invFun v]⟩ := by
    apply (slow_iff f w a (f.invFun v)).mp
    simpa only [apply_inverse f] using label
  obtain ⟨s,prior,proposal⟩ := input w hw a (f.invFun v) oldLabel relevant
  refine ⟨world (iso f) s,(accessible_iff (iso f) s w).mpr prior,?_⟩
  have renamed := (proposal_iff f s (f.invFun v)).mpr proposal
  simpa only [apply_inverse f] using renamed

omit [Nonempty P] in
theorem seed_target (f : V ≃ V) {F G : Hist P V} (image : MemberImage f F G)
    {T : Topology (signature V) P} {cap : Nat} {t : TopologyDepth.Synthesis.Target T}
    (witness : SeedReady.SeedTarget F cap t) : SeedReady.SeedTarget G cap (target f t) := by
  obtain ⟨d,hd,label,author,only,honest,after,depth,s,before,proposal,unique⟩ := witness
  refine ⟨world (iso f) d,(image _).mpr ⟨d,hd,rfl⟩,
    (slow_iff f d t.learner t.value).mpr label,author,
    PayloadProtocolTransport.usesOnly f t.quorum d only,PayloadProtocolTransport.honest f d honest,
    PayloadProtocolTransport.afterProposal f d after,?_,world (iso f) s,
    (accessible_iff (iso f) s d).mpr before,(proposal_iff f s t.value).mpr proposal,?_⟩
  · change PreHistory.height (forward (iso f) d.time) ≤ cap
    rwa [HistoryRelabel.height]
  · intro w hw u label
    obtain ⟨z,hz,rfl⟩ := (PayloadProtocolTransport.cone_member f d w).mp hw
    apply congrArg (world (iso f))
    apply unique z hz (f.invFun u)
    apply (proposal_iff f z (f.invFun u)).mp
    simpa only [apply_inverse f] using label

variable [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

theorem parameters_of_protocol (f : V ≃ V)
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (environment : Proto.env = Environment B T (fromTable table) 0)
    (correct : HBB4.Local.CorrectOn Proto (fun b => b ∈ learners))
    (hide : Proto.HidingCompletion)
    (F G : Hist P V) (image : MemberImage f F G)
    (seed : SeedPermissions Proto T (fromTable table) F)
    (input : HonestExposureProvenance.SeedInput (fromTable table) F (fun b => b ∈ learners)) :
    ChangingExposureParameters.Parameters T table B participants values learners bases G := by
  let Q := PayloadProtocolTransport.protocol f Proto
  have renamedSeed := permissions f Proto T (fromTable table) (table_exposure table) image seed
  have renamedCorrect := PayloadProtocolTransport.correctOn f Proto (fun b => b ∈ learners) correct
  have renamedEnv := PayloadProtocolTransport.environment_eq f Proto T (fromTable table) B
    (table_exposure table) stable environment
  refine ⟨seed_input f image (fromTable table) (fun b => b ∈ learners) input,
    SeedClass.originalSeedAgreement_of_extension Q T (fromTable table) B renamedCorrect.1
      renamedEnv G renamedSeed,?_⟩
  exact FiniteContinuationChecks.checks_of_protocol Q T participants allP values allV learners
    bases basis table B stable (InitialContinuationAnchors.anchors participants values G) G
    (InitialContinuationAnchors.seed_subset participants values G)
    (InitialContinuationAnchors.permissions Q T (fromTable table) participants values G renamedSeed)
    renamedEnv renamedCorrect (PayloadProtocolTransport.hiding_completion f Proto hide)

/-- info: 'ModalDistribution.LowerBound.PayloadSeedTransport.parameters_of_protocol' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parameters_of_protocol

end ModalDistribution.LowerBound.PayloadSeedTransport
