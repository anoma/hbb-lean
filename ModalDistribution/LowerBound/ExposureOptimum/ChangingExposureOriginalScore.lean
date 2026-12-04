import ModalDistribution.LowerBound.ExposureOptimum.ChangingExposureOptimumFast

/-! # Equality with the original topology score

With every learner protected, the executable answer is exactly the earlier
finite-history score `TopologyDepth.Synthesis.first`. Every previously proved
exact value for that score therefore transfers to the executable answer.
-/

namespace ModalDistribution.LowerBound.ChangingExposureOptimum

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open ChangingExposureOptimumSearch (firstCap synthesize)
open SeedOptimumSearch (Output)

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

theorem firstCap_eq_original (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (allLearners : ∀ a, a ∈ learners)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) (bound : Nat) :
    firstCap participants values learners bases table B bound =
      TopologyDepth.Synthesis.first (Environment B T (fromTable table) 0) T bound :=
  (firstCap_eq_firstOn T participants allP values allV learners bases basis table B stable nonempty bound).trans
    (SeedProtectedOptimum.firstOn_eq_original T (fromTable table) _
      (fun _ valid => valid.2) learners allLearners bound)

theorem synthesized_depth_eq_original (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (allLearners : ∀ a, a ∈ learners)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) (bound : Nat) :
    (synthesize participants values learners bases table B bound).map Output.depth =
      TopologyDepth.Synthesis.first (Environment B T (fromTable table) 0) T bound :=
  (ChangingExposureOptimumSearch.synthesize_depth participants values learners bases table B bound).trans
    (firstCap_eq_original T participants allP values allV learners allLearners bases basis table B stable
      nonempty bound)

theorem known_depth (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (allLearners : ∀ a, a ∈ learners)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) (bound depth : Nat)
    (known : TopologyDepth.Synthesis.first (Environment B T (fromTable table) 0) T bound = some depth) :
    (synthesize participants values learners bases table B bound).map Output.depth = some depth :=
  (synthesized_depth_eq_original T participants allP values allV learners allLearners
    bases basis table B stable nonempty bound).trans known

/-- info: 'ModalDistribution.LowerBound.ChangingExposureOptimum.known_depth'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms known_depth

end ModalDistribution.LowerBound.ChangingExposureOptimum
