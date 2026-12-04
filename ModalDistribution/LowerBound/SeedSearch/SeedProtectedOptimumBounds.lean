import ModalDistribution.LowerBound.SeedSearch.SeedProtectedOptimum
import ModalDistribution.LowerBound.ConstantTotal.ConstantTotalOptimumBounds

/-! # A bounded exact optimizer for protected learners

The same terminating search through depths zero to four works for every
designated finite protected learner list. Empty target families have depth
zero. Every nonempty target family has optimum two, three, or four.
-/

namespace ModalDistribution.LowerBound.SeedProtectedOptimum

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open TopologyDepth.Synthesis (Target Within)

variable {P V : Type} [Nonempty P]

theorem lower_two (T : Topology (signature V) P)
    (E : Model (signature V) P → Prop) (learners : List V) {cap : Nat}
    (realized : RealizableOn T E learners cap)
    (targetExists : ∃ x : Target T, x.learner ∈ learners) : 2 ≤ cap := by
  obtain ⟨x,member⟩ := targetExists
  obtain ⟨_,_,_,_,_,targets⟩ := realized
  obtain ⟨_,_,_,_,within⟩ := targets x member
  obtain ⟨_,_,_,d,_,_,_,_,_,after,depth⟩ := within
  exact Nat.le_trans (TopologyDepth.after_lower after) depth

theorem realizable_zero_of_no_targets (T : Topology (signature V) P)
    (E : Model (signature V) P → Prop) (learners : List V) {cap : Nat}
    (realized : RealizableOn T E learners cap)
    (noTargets : ¬ ∃ x : Target T, x.learner ∈ learners) : RealizableOn T E learners 0 := by
  obtain ⟨Proto,correct,hide,env,network,_⟩ := realized
  exact ⟨Proto,correct,hide,env,network,fun x member => (noTargets ⟨x,member⟩).elim⟩

theorem upper_four (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (B : V → Nat) (total : ∀ p h a b, κ p h a b)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (nonempty : ∃ M, Environment B T κ 0 M) :
    RealizableOn T (Environment B T κ 0) learners 4 :=
  realizableOn_of_realizable T _ learners
    (ConstantTotalOptimum.upper_four T κ B total participants allP values allV nonempty)

variable [DecidableEq P] [DecidableEq V]

/-- The executable output attains the exact protected optimum. Correctness,
hiding completion, the original environment, and `ThyLive` are all in the
`RealizableOn` conclusion; the output history parameterizes executable rules. -/
theorem synthesize_optimum
    (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (total : ∀ p h a b, fromTable table p h a b)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) :
    ∃ output : SeedOptimumSearch.Output P V,
      SeedOptimumSearch.synthesize participants values learners bases table B 4 = some output ∧
      output.depth ≤ 4 ∧
      RealizableOn T (Environment B T (fromTable table) 0) learners output.depth ∧
      (∀ k, RealizableOn T (Environment B T (fromTable table) 0) learners k → output.depth ≤ k) ∧
      ((∃ x : Target T, x.learner ∈ learners) →
        output.depth = 2 ∨ output.depth = 3 ∨ output.depth = 4) ∧
      ((¬ ∃ x : Target T, x.learner ∈ learners) → output.depth = 0) := by
  obtain ⟨n,first,bound,realized,minimal⟩ := firstOn_spec T
    (Environment B T (fromTable table) 0) learners 4
    (upper_four T (fromTable table) B total participants allP values allV learners nonempty)
  have found : SeedOptimumSearch.firstCap participants values learners bases table B 4 = some n :=
    (firstCap_eq_firstOn T participants allP values allV learners anchor bases basis table B
      stable total nonempty 4).trans first
  have mapped := SeedOptimumSearch.synthesize_depth participants values learners bases table B 4
  rw [found] at mapped
  cases result : SeedOptimumSearch.synthesize participants values learners bases table B 4 with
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

/-- info: 'ModalDistribution.LowerBound.SeedProtectedOptimum.synthesize_optimum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms synthesize_optimum

end ModalDistribution.LowerBound.SeedProtectedOptimum
