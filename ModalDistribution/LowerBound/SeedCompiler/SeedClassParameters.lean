import ModalDistribution.LowerBound.SeedCompiler.SeedClassRules
import ModalDistribution.LowerBound.SeedSearch.SeedNormalizationTransport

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
  exact SeedReady.seed_cones_agree Proto T κ B agreement environment F seed hd he dl el valid
    (fun p => (rows _ valid p a b).mpr related)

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

/-- info: 'ModalDistribution.LowerBound.SeedClass.seedAgreement_of_extension' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seedAgreement_of_extension

end ModalDistribution.LowerBound.SeedClass
