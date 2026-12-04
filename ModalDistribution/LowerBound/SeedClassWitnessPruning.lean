import ModalDistribution.LowerBound.SeedWitnessPruning
import ModalDistribution.LowerBound.SeedClassProtocol
import ModalDistribution.LowerBound.SeedClassParameters
import ModalDistribution.LowerBound.SeedClassStartupSafety

/-! # Class-local unary seed provenance after executable witness pruning -/

namespace ModalDistribution.LowerBound.SeedClassWitnessPruning

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureProfileEnvironment (QuorumBasis)
open SeedHistoryFinite (W H)
open TopologyDepth.Synthesis (Target)
open SeedWitnessPruning (prune subset selected_mem selected_witness built permissions targets)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (W P V) := ExposureSeedFiniteTest.Executable.worldDecidableEq

omit [Nonempty P] in
theorem input (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (F : H P V) (cap : Nat) (code : SeedClass.Code V)
    (original : SeedClass.SeedInput F (fun a => a ∈ learners) code) :
    SeedClass.SeedInput (prune participants values learners bases F cap) (fun a => a ∈ learners) code :=
  fun d hd => original d (subset participants values learners bases F cap d hd)

omit [Nonempty P] in
theorem unary (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (F : H P V) (cap : Nat) (code : SeedClass.Code V)
    (original : SeedClass.SeedInput F (fun a => a ∈ learners) code) :
    SeedClass.Startup.Unary (prune participants values learners bases F cap) (fun a => a ∈ learners) code := by
  intro d hd a u label relevant s sd v sl
  obtain ⟨root,listed,dr⟩ := (SeedHistoryFinite.build_sound
    (built participants values learners bases F cap)).1 d |>.mp hd
  have rootF := selected_mem participants values learners bases F cap listed
  obtain ⟨k,_,_,_,_,_,_,_,p,_,_,one⟩ :=
    selected_witness participants allP values allV learners bases F cap listed
  have within (w : W P V) (wd : w ∈ cone d) : w ∈ cone root := by
    rcases mem_cone.mp dr with rfl | before
    · exact wd
    · rcases mem_cone.mp wd with rfl | prior
      · exact mem_cone.mpr (Or.inr before)
      · exact mem_cone.mpr (Or.inr ((F.time_hered rootF).trans d.time
          ⟨d.place,d.event,before⟩ w prior))
  have dF := subset participants values learners bases F cap d hd
  obtain ⟨t,td,tl⟩ := original d dF a u label relevant
  have same : s = t := (one s (within s sd) v sl).trans
    (one t (within t (mem_cone.mpr (Or.inr td))) u tl).symm
  subst s
  have hs := congrArg Signature.Event.args (MaybeEvent.some.inj (sl.symm.trans tl))
  simp at hs
  exact hs

/-- All compiler conditions survive executable pruning. This uses the
already proved explicit seed-ready protocol, not an unknown optimizer. -/
theorem conditions (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (code : SeedClass.Code V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B) (rows : SeedClass.FixedRows T κ B code)
    (F : H P V) (cap : Nat) (seedInput : SeedClass.SeedInput F (fun a => a ∈ learners) code)
    (early : SeedClass.SeedAgreement F T κ B code)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (serves : ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget F cap x) :
    let G := prune participants values learners bases F cap
    SeedClass.SeedInput G (fun a => a ∈ learners) code ∧
    SeedClass.Startup.Unary G (fun a => a ∈ learners) code ∧ SeedClass.SeedAgreement G T κ B code ∧
      ExposureSeedFiniteTest.Checks G participants values learners T κ B ∧
      ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget G cap x := by
  let Proto := SeedClass.protocol F T κ B participants allP values allV learners code
    exposure stable rows checks seedInput
  have correct := SeedClass.protocol_correct F T κ B participants allP values allV learners code
    exposure stable rows checks seedInput early
  have hide := SeedClass.protocol_hiding F T κ B participants allP values allV learners code
    exposure stable rows checks seedInput
  have permitted := permissions Proto T κ participants values learners bases F cap
    (SeedClass.protocol_preserves_seed F T κ B participants allP values allV learners code
      exposure stable rows checks seedInput)
  exact ⟨input participants values learners bases F cap code seedInput,
    unary participants allP values allV learners bases F cap code seedInput,
    SeedClass.seedAgreement_of_extension Proto T κ B correct.1 rfl code rows _ permitted,
    ExposureSeedFiniteTest.checks_of_extension Proto T κ B exposure stable _ participants values learners
      correct hide rfl permitted,
    targets T participants allP values allV learners bases basis F cap serves⟩


/-- info: 'ModalDistribution.LowerBound.SeedClassWitnessPruning.conditions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conditions

end ModalDistribution.LowerBound.SeedClassWitnessPruning
