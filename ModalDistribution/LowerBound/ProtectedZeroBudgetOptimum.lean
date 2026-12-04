import ModalDistribution.LowerBound.SeedClassScopedOptimumBounds
import ModalDistribution.LowerBound.SeedClassScopedRowsCheck

/-! # Exact finite optimization with zero budgets only on protected learners

The class code is computed from the empty-history relation restricted to
classes meeting the protected list. Unrelated unprotected exposure rows may
change. The search and its output preserve the original correlation program,
individual budgets, global agreement, protected liveness, and hiding contract.
-/

namespace ModalDistribution.LowerBound.ProtectedZeroBudgetOptimum

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open SeedProtectedOptimum (RealizableOn)
open TopologyDepth.Synthesis (Target)

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]

def synthesize (T : Topology (signature V) P)
    (participants : List P) (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (admitted : ∃ M, Environment B T (fromTable table) 0 M) (observer : P) (defaultValue : V) :
    Option (SeedOptimumSearch.Output P V) :=
  SeedClassScopedOptimumSearch.synthesize participants values learners bases table B
    (ProtectedZeroBudgetRows.code T table B admitted observer values allV learners defaultValue) 4

theorem synthesize_optimum (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (admitted : ∃ M, Environment B T (fromTable table) 0 M) (observer : P) (defaultValue : V)
    (zero : ∀ a ∈ learners, B a = 0) :
    ∃ output : SeedOptimumSearch.Output P V,
      synthesize T participants values allV learners bases table B admitted observer defaultValue = some output ∧
      output.depth ≤ 4 ∧
      RealizableOn T (Environment B T (fromTable table) 0) learners output.depth ∧
      (∀ k, RealizableOn T (Environment B T (fromTable table) 0) learners k → output.depth ≤ k) ∧
      ((∃ x : Target T, x.learner ∈ learners) →
        output.depth = 2 ∨ output.depth = 3 ∨ output.depth = 4) ∧
      ((¬ ∃ x : Target T, x.learner ∈ learners) → output.depth = 0) :=
  SeedClassScopedOptimum.synthesize_optimum T participants allP values allV learners bases basis table B stable
    (ProtectedZeroBudgetRows.code T table B admitted observer values allV learners defaultValue)
    (SeedClass.fixedRowsOn_of_protected_zero T table B admitted observer
      values allV learners defaultValue stable zero) admitted

/-- info: 'ModalDistribution.LowerBound.ProtectedZeroBudgetOptimum.synthesize_optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms synthesize_optimum

end ModalDistribution.LowerBound.ProtectedZeroBudgetOptimum
