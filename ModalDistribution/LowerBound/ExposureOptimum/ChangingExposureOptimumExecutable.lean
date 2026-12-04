import ModalDistribution.LowerBound.ExposureOptimum.ChangingExposureOptimumFast
import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerFastExecutable

/-! # Executable rules of the actual optimal search result

The computation receives only finite input data and the returned seed. Its
specification identifies execution membership with the actual optimal fast
protocol, rather than with an uninstantiated guard predicate.
-/

namespace ModalDistribution.LowerBound.ChangingExposureOptimum.Fast

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open ChangingExposureOptimumSearch (synthesize)
open SeedOptimumSearch (Output)
open scoped PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

def rulesCheck (output : Output P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (history : History P (signature V).EventType) : Bool :=
  GuardedLearnerFast.Executable.compilerRulesCheck output.history participants values learners
    bases table B history

def perform (output : Output P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (history : History P (signature V).EventType) (p : P) (event : (signature V).EventType) :
    Option (History P (signature V).EventType) :=
  GuardedLearnerFast.Executable.compilerPerform output.history participants values learners
    bases table B history p event

theorem rulesCheck_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (bound : Nat) {output : Output P V}
    (result : synthesize participants values learners bases table B bound = some output)
    (M : Model (signature V) P) :
    rulesCheck output participants values learners bases table B M.history = true ↔
      M ∈ (protocol T participants allP values allV learners bases basis table B stable bound result).executions :=
  GuardedLearnerFast.Executable.compilerRulesCheck_spec output.history T participants allP values allV
    learners bases basis table B stable M.history

theorem perform_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (output : Output P V) (history : History P (signature V).EventType)
    (p : P) (event : (signature V).EventType) :
    perform output participants values learners bases table B history p event =
      some (HBB4.Stable.Construction.append history p (.some event)) ↔
      GuardedLearnerFast.Step
        (GuardedLearnerFast.Compiler.config output.history T participants values allV learners bases table B)
        (p,.some event,history.val) :=
  GuardedLearnerFast.Executable.compilerPerform_spec output.history T participants allP values allV
    learners bases basis table B stable history p event

/-- info: 'ModalDistribution.LowerBound.ChangingExposureOptimum.Fast.rulesCheck_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rulesCheck_spec

/-- info: 'ModalDistribution.LowerBound.ChangingExposureOptimum.Fast.perform_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms perform_spec

end ModalDistribution.LowerBound.ChangingExposureOptimum.Fast
