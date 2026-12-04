import ModalDistribution.LowerBound.SeedClassScopedOptimum
import ModalDistribution.LowerBound.SeedClassScopedBounds
import ModalDistribution.LowerBound.SeedProtectedOptimumBounds

/-! # Terminating exact optimization on fixed protected and active rows

Protected learners have realized correlation depth zero. Search
through depths zero to four therefore terminates with an exact optimum and
finite parameters for its executable class-specific protocol.
-/

namespace ModalDistribution.LowerBound.SeedClassScopedOptimum

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open SeedProtectedOptimum (RealizableOn firstOn_spec lower_two realizable_zero_of_no_targets)
open SeedClass (Code FixedRowsOn)
open TopologyDepth.Synthesis (Target Within)

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]

/-- The executable output attains the exact protected optimum. Correctness,
hiding completion, the original environment, and `ThyLive` are all in the
`RealizableOn` conclusion; the output history parameterizes executable rules. -/
theorem synthesize_optimum
    (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (code : Code V) (rows : FixedRowsOn T (fromTable table) B (fun a => a ∈ learners) code)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) :
    ∃ output : SeedOptimumSearch.Output P V,
      SeedClassScopedOptimumSearch.synthesize participants values learners bases table B code 4 = some output ∧
      output.depth ≤ 4 ∧
      RealizableOn T (Environment B T (fromTable table) 0) learners output.depth ∧
      (∀ k, RealizableOn T (Environment B T (fromTable table) 0) learners k → output.depth ≤ k) ∧
      ((∃ x : Target T, x.learner ∈ learners) →
        output.depth = 2 ∨ output.depth = 3 ∨ output.depth = 4) ∧
      ((¬ ∃ x : Target T, x.learner ∈ learners) → output.depth = 0) := by
  obtain ⟨n,first,bound,realized,minimal⟩ := firstOn_spec T
    (Environment B T (fromTable table) 0) learners 4
    (SeedClass.Scoped.upper_four T (fromTable table) B code participants allP values allV learners
      (ExposureProfileEnvironment.table_exposure table) stable rows nonempty)
  have found : SeedClassScopedOptimumSearch.firstCap participants values learners bases table B code 4 = some n :=
    (firstCap_eq_firstOn T participants allP values allV learners bases basis table B
      stable code rows nonempty 4).trans first
  have mapped := SeedClassScopedOptimumSearch.synthesize_depth participants values learners bases table B code 4
  rw [found] at mapped
  cases result : SeedClassScopedOptimumSearch.synthesize participants values learners bases table B code 4 with
  | none => rw [result] at mapped; cases mapped
  | some output =>
    rw [result] at mapped
    have depth : output.depth = n := Option.some.inj mapped
    refine ⟨output,rfl,depth.symm ▸ bound,depth.symm ▸ realized,depth.symm ▸ minimal,?_,?_⟩
    · intro targetExists
      have lower := lower_two T _ learners realized targetExists
      omega
    · intro noTargets
      have zero := minimal 0 (realizable_zero_of_no_targets T _ learners realized noTargets)
      omega

/-- info: 'ModalDistribution.LowerBound.SeedClassScopedOptimum.synthesize_optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms synthesize_optimum

end ModalDistribution.LowerBound.SeedClassScopedOptimum
