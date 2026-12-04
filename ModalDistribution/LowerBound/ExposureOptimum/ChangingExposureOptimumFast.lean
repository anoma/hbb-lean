import ModalDistribution.LowerBound.ExposureOptimum.ChangingExposureOptimum
import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerFastCompiler

/-! # One optimal protocol with the original fast contracts

The same finite search output parameterizes the public-echo guarded protocol.
Its slow target cap is the exact original instance optimum, and its fast
backward, agreement, cascade, forward, and happy contracts are retained.
-/

namespace ModalDistribution.LowerBound.ChangingExposureOptimum.Fast

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open ChangingExposureOptimumSearch (synthesize)
open SeedOptimumSearch (Output)
open SeedProtectedOptimum (RealizableOn)
open TopologyDepth.Synthesis (Target Within)
open ChangingExposureOptimumBounds (searchBound)

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

noncomputable def protocol (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (bound : Nat) {output : Output P V}
    (result : synthesize participants values learners bases table B bound = some output) :
    Protocol (signature V) P (symbols 0).toBase :=
  let conditions :=
    synthesized_conditions T participants allP values allV learners bases basis table B stable bound result
  GuardedLearnerFast.Compiler.protocol output.history T participants allP values allV learners
    bases basis table B stable conditions.1 conditions.2.1

theorem compiled (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (bound : Nat) {output : Output P V}
    (result : synthesize participants values learners bases table B bound = some output) :
    let Proto := protocol T participants allP values allV learners bases basis table B stable bound result
    HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧ Proto.HidingCompletion ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees Proto (fun a => a ∈ learners) ∧
      Proto.env = Environment B T (fromTable table) 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ x : Target T, x.learner ∈ learners →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within output.depth x M := by
  have conditions :=
    synthesized_conditions T participants allP values allV learners bases basis table B stable bound result
  exact GuardedLearnerFast.Compiler.compiled output.history T participants allP values allV learners
    bases basis table B stable conditions.1 conditions.2.1 nonempty conditions.2.2

/-- The finite computation returns one concrete protocol that reaches the
original optimum on every protected target, preserves all original fast
contracts, and has a matching lower bound against every original protocol. -/
theorem synthesize_optimal_protocol (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) :
    ∃ (output : Output P V)
      (result : synthesize participants values learners bases table B (searchBound B learners) = some output),
      let Proto := protocol T participants allP values allV learners bases basis table B stable
        (searchBound B learners) result
      output.depth ≤ searchBound B learners ∧
      HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧ Proto.HidingCompletion ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees Proto (fun a => a ∈ learners) ∧
      Proto.env = Environment B T (fromTable table) 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      (∀ x : Target T, x.learner ∈ learners →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within output.depth x M) ∧
      (∀ k, RealizableOn T (Environment B T (fromTable table) 0) learners k → output.depth ≤ k) ∧
      ((∃ x : Target T, x.learner ∈ learners) → 2 ≤ output.depth) ∧
      ((¬ ∃ x : Target T, x.learner ∈ learners) → output.depth = 0) := by
  obtain ⟨output,result,bounded,_,minimal,lower,vacuous⟩ :=
    ChangingExposureOptimum.synthesize_optimum T participants allP values allV learners bases basis
      table B stable nonempty
  obtain ⟨correct,hide,fast,env,network,targets⟩ :=
    compiled T participants allP values allV learners bases basis table B stable nonempty
      (searchBound B learners) result
  exact ⟨output,result,bounded,correct,hide,fast,env,network,targets,minimal,lower,vacuous⟩

/-- info: 'ModalDistribution.LowerBound.ChangingExposureOptimum.Fast.synthesize_optimal_protocol'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms synthesize_optimal_protocol

end ModalDistribution.LowerBound.ChangingExposureOptimum.Fast
