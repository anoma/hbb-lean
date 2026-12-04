import ModalDistribution.LowerBound.SeedCompiler.ProtectedZeroBudgetRows
import ModalDistribution.LowerBound.SeedSearch.SeedProtectedOptimum

/-! # A depth-four upper bound when only protected budgets are zero

The original heterogeneous protocol already serves a learner at depth
`max 1 (B a) + 3`. Thus zero budgets on the protected list suffice for a
uniform protected depth-four upper bound; unprotected rows may keep their
positive budgets and changing exposure behavior.
-/

namespace ModalDistribution.LowerBound.ProtectedZeroBudgetRows

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open SeedProtectedOptimum (RealizableOn)

variable {P V : Type} [Nonempty P]

theorem upper_of_budget_bound (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (stable : LocalEnvStable T κ B) (exposure : ExposureBased κ)
    (admitted : ∃ M, Environment B T κ 0 M)
    (cap : Nat) (bound : ∀ a ∈ learners, max 1 (B a) + 3 ≤ cap) :
    RealizableOn T (Environment B T κ 0) learners cap := by
  obtain ⟨Proto,correct,hide,env,network,targets⟩ :=
    HBB4.HeterogeneousRecovery.Concrete.exists_protocol_of_exposure T κ B participants allP
      values allV stable exposure admitted
  refine ⟨Proto,⟨correct.1,
    fun M hx he hf l v _ => correct.2.1 M hx he hf l v,
    fun M hx he hf a b v _ => correct.2.2 M hx he hf a b v⟩,
    hide,env,network,?_⟩
  intro x member
  obtain ⟨p,hp,different⟩ := x.other
  obtain ⟨M,execution,valid,fair,_,_,marks,happy,unique,d,hd,delivered,author,only,honest,after,depth⟩ :=
    targets x.learner x.value x.quorum x.quorum_ok p x.deliverer hp x.member different
  refine ⟨M,execution,valid,fair,marks,happy,unique,d,hd,delivered,author,only,honest,after,?_⟩
  rw [depth,HBB4.HeterogeneousRecovery.Concrete.witness_depth]
  exact bound x.learner member

theorem upper_four (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (stable : LocalEnvStable T κ B) (exposure : ExposureBased κ)
    (admitted : ∃ M, Environment B T κ 0 M) (zero : ∀ a ∈ learners, B a = 0) :
    RealizableOn T (Environment B T κ 0) learners 4 :=
  upper_of_budget_bound T κ B participants allP values allV learners stable exposure admitted 4
    (fun a member => by rw [zero a member]; exact Nat.le_refl _)

/-- info: 'ModalDistribution.LowerBound.ProtectedZeroBudgetRows.upper_four' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upper_four

end ModalDistribution.LowerBound.ProtectedZeroBudgetRows
