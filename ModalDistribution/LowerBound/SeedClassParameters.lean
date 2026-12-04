import ModalDistribution.LowerBound.SeedClassRules
import ModalDistribution.LowerBound.SeedNormalizationTransport

/-! # Necessary finite parameters for class-specific seed compilation -/

namespace ModalDistribution.LowerBound.SeedClass

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment)
open ExposureSeedProjection
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

theorem seedAgreement_of_extension
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (agreement : Proto.Agreement) (environment : Proto.env = Environment B T κ 0)
    (code : Code V) (rows : FixedRows T κ B code)
    (F : History P (signature V).EventType) (seed : SeedPermissions Proto T κ F) :
    SeedAgreement F T κ B code := by
  intro d hd e he a b v u dl el related valid
  let H := unionHist (coneHist F d hd) (coneHist F e he)
  let M := PaddedEcho.run T κ ∅ H
  have within : H.val ⊆ F.val := by
    intro w hw
    rcases mem_unionHist.mp hw with left | right
    · rcases mem_coneHist.mp left with rfl | before
      · exact hd
      · exact F.time_subset hd w before
    · rcases mem_coneHist.mp right with rfl | before
      · exact he
      · exact F.time_subset he w before
  have exec : M ∈ Proto.executions := generated_execution Proto T κ F seed H
    (fun w hw _ _ => Or.inl (within w hw)) ∅
  have dM : d ∈ M.history.val := mem_unionHist.mpr (Or.inl (mem_coneHist.mpr (Or.inl rfl)))
  have eM : e ∈ M.history.val := mem_unionHist.mpr (Or.inr (mem_coneHist.mpr (Or.inl rfl)))
  apply agreement M exec (environment ▸ valid) a b v u
  · intro p
    change corrOf (symbols 0).toBase M p M.history.val a b
    rw [show corrOf (symbols 0).toBase M = κ from PaddedEcho.run_corr ..]
    exact (rows M valid p a b).mpr related
  · exact ⟨d,dM,ofEvent_iff.mpr ⟨dl,dM⟩⟩
  · exact ⟨e,eM,ofEvent_iff.mpr ⟨el,eM⟩⟩

omit [Nonempty P] in
/-- Normalization preserves the class-local proposal provenance condition. -/
theorem seedInput_of_image
    (f : HistoryListAutomorphism.ListIso (World P (signature V).EventType))
    (e : EventLabelAutomorphism.Iso V)
    {F G : History P (signature V).EventType} {learners : Set V} {code : Code V}
    (image : SeedNormalizationTransport.MemberImage f e F G)
    (input : SeedInput F learners code) : SeedInput G learners code := by
  intro d hd a v label related
  obtain ⟨u,hu,rfl⟩ := (image d).mp hd
  obtain ⟨s,sd,sl⟩ := input u hu a v
    ((SeedNormalizationTransport.critical_label f e u ⟨.deliverSlow,[a,v]⟩ trivial).mp label)
    related
  exact ⟨SeedNormalizationTransport.world f e s,
    (SeedNormalizationTransport.past_member f e u _).mpr ⟨s,sd,rfl⟩,
    (SeedNormalizationTransport.critical_label f e s ⟨.propose,[v]⟩ trivial).mpr sl⟩

/-- info: 'ModalDistribution.LowerBound.SeedClass.seedAgreement_of_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seedAgreement_of_extension

end ModalDistribution.LowerBound.SeedClass
