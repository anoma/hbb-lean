import ModalDistribution.LowerBound.SeedWitnessPruning
import ModalDistribution.LowerBound.SeedClassScopedProtocol
import ModalDistribution.LowerBound.SeedClassScopedParameters
import ModalDistribution.LowerBound.SeedClassWitnessPruning
import ModalDistribution.LowerBound.SeedClassParameters
import ModalDistribution.LowerBound.SeedClassStartupSafety

/-! # Class-local unary seed provenance after executable witness pruning -/

namespace ModalDistribution.LowerBound.SeedClassScopedWitnessPruning

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureProfileEnvironment (QuorumBasis)
open SeedHistoryFinite (W H)
open TopologyDepth.Synthesis (Target)
open SeedWitnessPruning (prune subset selected_mem selected_witness built permissions targets)
open SeedClassWitnessPruning (input unary)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (W P V) := ExposureSeedFiniteTest.Executable.worldDecidableEq

/-- All compiler conditions survive executable pruning. This uses the
already proved explicit seed-ready protocol, not an unknown optimizer. -/
theorem conditions (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (code : SeedClass.Code V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B) (rows : SeedClass.FixedRowsOn T κ B (fun a => a ∈ learners) code)
    (F : H P V) (cap : Nat) (seedInput : SeedClass.SeedInput F (fun a => a ∈ learners) code)
    (early : SeedClass.OriginalSeedAgreement F T κ B)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (serves : ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget F cap x) :
    let G := prune participants values learners bases F cap
    SeedClass.SeedInput G (fun a => a ∈ learners) code ∧
    SeedClass.Startup.Unary G (fun a => a ∈ learners) code ∧ SeedClass.OriginalSeedAgreement G T κ B ∧
      ExposureSeedFiniteTest.Checks G participants values learners T κ B ∧
      ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget G cap x := by
  let Proto := SeedClass.Scoped.protocol F T κ B participants allP values allV learners code
    exposure stable rows checks seedInput
  have correct := SeedClass.Scoped.protocol_correct F T κ B participants allP values allV learners code
    exposure stable rows checks seedInput early
  have hide := SeedClass.Scoped.protocol_hiding F T κ B participants allP values allV learners code
    exposure stable rows checks seedInput
  have permitted := permissions Proto T κ participants values learners bases F cap
    (SeedClass.Scoped.protocol_preserves_seed F T κ B participants allP values allV learners code
      exposure stable rows checks seedInput)
  exact ⟨input participants values learners bases F cap code seedInput,
    unary participants allP values allV learners bases F cap code seedInput,
    SeedClass.originalSeedAgreement_of_extension Proto T κ B correct.1 rfl _ permitted,
    ExposureSeedFiniteTest.checks_of_extension Proto T κ B exposure stable _ participants values learners
      correct hide rfl permitted,
    targets T participants allP values allV learners bases basis F cap serves⟩


/-- info: 'ModalDistribution.LowerBound.SeedClassScopedWitnessPruning.conditions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conditions

end ModalDistribution.LowerBound.SeedClassScopedWitnessPruning
