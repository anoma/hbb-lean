import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerPool

/-! # A finite list of recovery rows for protected learners

There are finitely many participant sequentiality profiles. Exposure-based
correlation therefore supplies a finite list of rows for a finite learner
list, even when the value type is not enumerated. The rows themselves remain
sets of the original learner universe; this file does not change their scope.
-/

namespace ModalDistribution.LowerBound.GuardedLearner.Completion

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureProfileEnvironment
open Completion
open scoped PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P]

def rowClasses (cfg : Config P V) (participants : List P) (learners : List V) : List (Set V) :=
  participants.flatMap fun p => (profiles participants).flatMap fun profile =>
    learners.map fun a => cfg.correlation p (canonical participants profile).val a

theorem rowClasses_complete (cfg : Config P V) (exposure : ExposureBased cfg.correlation)
    (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V)
    (H : Hist P V) (p : P) {a : V} (member : a ∈ learners) :
    cfg.correlation p H.val a ∈ rowClasses cfg participants learners := by
  classical
  let profile : P → Bool := fun q => decide (isSequential q H.val)
  have same : ∀ q, isSequential q H.val ↔ isSequential q (canonical (V := V) participants profile).val := by
    intro q
    rw [canonical_sequential participants allP profile q]
    change isSequential q H.val ↔ decide (isSequential q H.val) = true
    simp only [decide_eq_true_eq]
  have equal := congrFun (exposure p H.val (canonical participants profile).val same) a
  rw [equal]
  exact List.mem_flatMap.mpr ⟨p,allP p,List.mem_flatMap.mpr
    ⟨profile,profiles_complete participants allP profile,List.mem_map.mpr ⟨a,member,rfl⟩⟩⟩

/-- info: 'ModalDistribution.LowerBound.GuardedLearner.Completion.rowClasses_complete'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rowClasses_complete

end ModalDistribution.LowerBound.GuardedLearner.Completion
