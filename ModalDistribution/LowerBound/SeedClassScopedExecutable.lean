import ModalDistribution.LowerBound.SeedClassScopedParameters

/-! # Finite parameters for the scoped class compiler

Tuple permissions and their executable implementation remain those of
`SeedClass.Executable`. The acceptance test replaces the class-only early
agreement check by agreement under the original correlation program.
-/

namespace ModalDistribution.LowerBound.SeedClass.Scoped.Executable

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature)
open HBB4.HeterogeneousRecovery.Concrete (LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open SeedClass.Executable
  (H seedInputCheck seedInputCheck_spec originalAgreementCheck originalAgreementCheck_spec)
open ExposureSeedFiniteTest.Executable (checksCheck checksCheck_spec)

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

def parametersCheck (F : H P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (code : Code V) : Bool :=
  seedInputCheck F values learners code &&
    (originalAgreementCheck F participants values bases table B &&
      checksCheck F participants values learners bases table B)

theorem parametersCheck_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (F : H P V) (code : Code V) :
    parametersCheck F participants values learners bases table B code = true ↔
      SeedInput F (fun a => a ∈ learners) code ∧ OriginalSeedAgreement F T (fromTable table) B ∧
        ExposureSeedFiniteTest.Checks F participants values learners T (fromTable table) B := by
  simp only [parametersCheck,Bool.and_eq_true,seedInputCheck_spec F values allV learners code,
    originalAgreementCheck_spec T participants allP values allV bases basis table B stable,
    checksCheck_spec T participants allP values allV learners bases basis table B stable]

end ModalDistribution.LowerBound.SeedClass.Scoped.Executable
