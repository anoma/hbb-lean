import ModalDistribution.LowerBound.SeedCompiler.SeedReadyTargets

/-! # Target attainment from exact seed permissions

This theorem is independent of the fallback rules. Ordinary completion of
the exact target cone preserves its depth, single proposal, live quorum,
and honest after-proposal witness.
-/

namespace ModalDistribution.LowerBound.SeedTargetAttainment

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureSeedProjection
open TopologyDepth.Synthesis (Target Within)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

theorem attained
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (F : History P (signature V).EventType)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (environment : Proto.env = Environment B T κ 0)
    (permissions : SeedPermissions Proto T κ F)
    (nonempty : ∃ M, Environment B T κ 0 M)
    {cap : Nat} {target : Target T} (witness : SeedReady.SeedTarget F cap target) :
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
    generated_execution Proto T κ F permissions H (fun w hw _ _ => Or.inl (within w hw)) ∅
  obtain ⟨M₀,valid₀⟩ := nonempty
  have valid : Proto.env M := environment ▸
    ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid₀
      rfl (PaddedEcho.run_corr ..) (fun p _ => honest p)
  obtain ⟨N,execN,fairN,validN,topology,_,marks,sub,control⟩ :=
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

/-- info: 'ModalDistribution.LowerBound.SeedTargetAttainment.attained' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms attained

end ModalDistribution.LowerBound.SeedTargetAttainment
