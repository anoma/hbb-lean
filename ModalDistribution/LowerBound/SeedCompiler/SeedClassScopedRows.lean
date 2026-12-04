import ModalDistribution.LowerBound.SeedCompiler.ProtectedZeroBudgetRows

/-! # Protected zero budgets fix the protected and coded rows

The class compiler only needs complete row information for a protected learner
or a learner with a class key. Other learners may have changing admitted rows.
This module keeps their original correlation program and environment intact.
-/

namespace ModalDistribution.LowerBound.SeedClass

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureSeedExtension ExposureSeedSafety ExposureSeedProjection
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

theorem fixedRowsOn_of_protected_zero [DecidableEq P] [DecidableEq V]
    (T : Topology (signature V) P) (table : ExposureProfileEnvironment.Table P V)
    (B : V → Nat)
    (admitted : ∃ M, Environment B T (ExposureProfileEnvironment.fromTable table) 0 M)
    (observer : P) (values : List V) (allV : ∀ v, v ∈ values)
    (learners : List V) (defaultValue : V)
    (stable : LocalEnvStable T (ExposureProfileEnvironment.fromTable table) B)
    (zero : ∀ a ∈ learners, B a = 0) :
    FixedRowsOn T (ExposureProfileEnvironment.fromTable table) B (fun a => a ∈ learners)
      (ProtectedZeroBudgetRows.code T table B admitted observer values allV learners defaultValue) :=
  ProtectedZeroBudgetRows.fixed_protected_or_active T table B admitted observer
    values allV learners defaultValue stable zero

/-- info: 'ModalDistribution.LowerBound.SeedClass.fixedRowsOn_of_protected_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedRowsOn_of_protected_zero

end ModalDistribution.LowerBound.SeedClass
