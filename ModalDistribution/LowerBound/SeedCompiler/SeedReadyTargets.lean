import ModalDistribution.LowerBound.SeedCompiler.SeedReadyProtocol
import ModalDistribution.LowerBound.TopologyOptimum.TopologyDepthSynthesis

/-! # Exact target latency is preserved by the seed extension

A target certificate is one honest finite cone with its designated delivery,
one proposal, and the original after-proposal condition. The extension protocol
keeps that exact cone; ordinary completion supplies fairness without changing
the designated world's depth or adding proposals.
-/

namespace ModalDistribution.LowerBound.SeedReady

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureSeedProjection
open TopologyDepth.Synthesis (Target Within)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

def SeedTarget (F : History P (signature V).EventType) {T : Topology (signature V) P}
    (cap : Nat) (target : Target T) : Prop :=
  ∃ d ∈ F.val, d.event = .some ⟨.deliverSlow,[target.learner,target.value]⟩ ∧
    d.place = target.deliverer ∧ UsesOnly target.quorum d ∧ HonestCone d ∧
    AfterProposal (symbols 0).toBase d ∧ worldDepth d ≤ cap ∧
    ∃ s ∈ d.time, s.event = .some ⟨.propose,[target.value]⟩ ∧
      ∀ w ∈ cone d, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → w = s

theorem seedTarget_of_witness
    {F : History P (signature V).EventType} {T : Topology (signature V) P}
    {cap : Nat} {target : Target T} {M : Model (signature V) P}
    {d : World P (signature V).EventType} (dSeed : d ∈ F.val) (dM : d ∈ M.history.val)
    (label : d.event = .some ⟨.deliverSlow,[target.learner,target.value]⟩)
    (author : d.place = target.deliverer) (only : UsesOnly target.quorum d)
    (honest : HonestCone d) (after : AfterProposal (symbols 0).toBase d)
    (depth : worldDepth d ≤ cap)
    (unique : ∃ s ∈ M.history.val, s.event = .some ⟨.propose,[target.value]⟩ ∧
      ∀ w ∈ M.history.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → w = s) :
    SeedTarget F cap target := by
  obtain ⟨s,_,sl,one⟩ := unique
  obtain ⟨t,td,u,tl⟩ := after d (mem_cone.mpr (Or.inl rfl)) rfl
  have ts : t = s := one t (M.history.time_subset dM t td) u tl
  subst t
  refine ⟨d,dSeed,label,author,only,honest,after,depth,s,td,sl,?_⟩
  intro w hw v wl
  apply one w _ v wl
  rcases mem_cone.mp hw with rfl | before
  · exact dM
  · exact M.history.time_subset dM w before

/-- Any protocol that permits the seed tuples in the original environment
attains every seed target: ordinary completion of the target's seed cone keeps
its depth and adds no proposal. -/
theorem target_attained (Proto : Protocol (signature V) P (symbols 0).toBase)
    {F : History P (signature V).EventType}
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    (seed : SeedPermissions Proto T κ F) (env : Proto.env = Environment B T κ 0)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (nonempty : ∃ M, Environment B T κ 0 M)
    {cap : Nat} {target : Target T} (witness : SeedTarget F cap target) :
    ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within cap target M := by
  obtain ⟨d,hd,label,author,only,honest,after,depth,s,sd,sl,one⟩ := witness
  let H := coneHist F d hd
  let M := PaddedEcho.run T κ ∅ H
  have within : H.val ⊆ F.val := by
    intro w hw
    rcases mem_coneHist.mp hw with rfl | before
    · exact hd
    · exact F.time_subset hd w before
  have exec : M ∈ Proto.executions :=
    generated_execution Proto T κ F seed H (fun w hw _ _ => Or.inl (within w hw)) ∅
  obtain ⟨M₀,valid₀⟩ := nonempty
  have valid : Proto.env M := env ▸
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid₀
      rfl (PaddedEcho.run_corr ..) (fun p _ => honest p)
  obtain ⟨N,execN,fairN,validN,topology,correlation,marks,sub,control⟩ :=
    Proto.fair_completion M exec valid target.quorum (fun p _ => honest p)
  have dH : d ∈ H.val := mem_coneHist.mpr (Or.inl rfl)
  have dN : d ∈ N.history.val := sub d dH
  have sH : s ∈ H.val := mem_coneHist.mpr (Or.inr sd)
  have sN : s ∈ N.history.val := sub s sH
  have unique : ∀ w ∈ N.history.val, ∀ u : V,
      w.event = .some ⟨.propose,[u]⟩ → w = s := by
    intro w hw u wl
    by_cases old : w ∈ H.val
    · exact one w old u wl
    · exact ((control w hw old).2 u wl).elim
  have uniqueValues : UniqueOccurrence N (symbols 0).toBase.propose := by
    refine ⟨target.value,⟨s,sN,ofEvent_iff.mpr ⟨sl,sN⟩⟩,?_⟩
    intro u occurred
    obtain ⟨w,hw,wl⟩ := occurred
    have lab := (ofEvent_iff.mp wl).1
    have same := unique w hw u lab
    subst w
    simpa using congrArg Signature.Event.args (MaybeEvent.some.inj (lab.symm.trans sl))
  refine ⟨N,execN,validN,fairN,marks,?_,⟨s,sN,sl,unique⟩,
    d,dN,ofEvent_iff.mpr ⟨label,dN⟩,author,only,honest,after,depth⟩
  refine ⟨?_,uniqueValues,?_⟩
  · exact ⟨target.quorum,topology.symm ▸ target.quorum_ok,
      fun p hp => (marks p N.history.val).mpr hp⟩
  · exact ⟨d,dN,(marks d.place d.time).mpr (author.symm ▸ target.member),
      s,sd,ofEvent_iff.mpr ⟨sl,sN⟩⟩


variable [DecidableEq P] [DecidableEq (World P (signature V).EventType)]

theorem seed_target_attained
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (seedInput : SeedInput F)
    (nonempty : ∃ M, Environment B T κ 0 M)
    {cap : Nat} {target : Target T} (witness : SeedTarget F cap target) :
    let Proto := protocol F T κ B participants allP values allV learners anchor
      exposure stable total checks seedInput
    ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within cap target M := by
  intro Proto
  exact target_attained Proto (protocol_preserves_seed F T κ B participants allP values allV
    learners anchor exposure stable total checks seedInput) rfl exposure stable nonempty witness

end ModalDistribution.LowerBound.SeedReady
