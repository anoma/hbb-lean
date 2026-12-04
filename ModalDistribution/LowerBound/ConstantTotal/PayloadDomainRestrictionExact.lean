import ModalDistribution.LowerBound.ConstantTotal.PayloadDomainRestriction
import ModalDistribution.LowerBound.ConstantTotal.DepthThreeClassification

/-! Exact endpoints for the joint learner/payload restriction example. -/

namespace ModalDistribution.LowerBound.PayloadDomainRestriction

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open SeedProtectedOptimum (RealizableOn)
open scoped Formula PreHistory

theorem pair_basis : DepthTwoClassification.Executable.Basis pairSystem [[0,1]] := by
  constructor
  · intro Q member
    have same : Q = [0,1] := List.mem_singleton.mp member
    subst Q
    intro p hp
    exact List.mem_cons.mpr (hp.elim Or.inl (fun h => Or.inr (List.mem_singleton.mpr h)))
  · intro Q quorum
    refine ⟨[0,1],List.mem_singleton.mpr rfl,?_⟩
    intro p member
    exact quorum p ((List.mem_cons.mp member).elim Or.inl
      (fun h => Or.inr (List.mem_singleton.mp h)))

theorem pair_doubleTriple : TripleQuorumLower.DoubleTripleIntersection pairSystem := by
  intro U hu W hw R hr
  exact ⟨0,1,by decide,
    ⟨hu 0 (Or.inl rfl),hw 0 (Or.inl rfl),hr 0 (Or.inl rfl)⟩,
    ⟨hu 1 (Or.inr rfl),hw 1 (Or.inr rfl),hr 1 (Or.inr rfl)⟩⟩

theorem restricted_three (m : Nat) :
    RealizableOn (principal (V := Fin (m+2)))
      (TopologyDepth.Synthesis.Zero.Environment principal κTop) [0] 3 := by
  exact DepthThreeClassification.upper_three pairSystem pair_doubleTriple participants allP
    (List.finRange (m+2)) (fun v => List.mem_ofFn.mpr ⟨v,rfl⟩) [0] 0 [[0,1]] pair_basis

/-- The infinite original optimum is two and the restricted finite optimum
is three, for every retained interval size m+2. This changes the learner
universe, and is not a payload-only cutoff counterexample. -/
theorem restriction_exact (m : Nat) :
    (RealizableOn (extended (m+2)) (extendedEnvironment (m+2)) [0] 2 ∧
      ∀ cap, RealizableOn (extended (m+2)) (extendedEnvironment (m+2)) [0] cap → 2 ≤ cap) ∧
    (RealizableOn (principal (V := Fin (m+2)))
      (TopologyDepth.Synthesis.Zero.Environment principal κTop) [0] 3 ∧
      ∀ cap, RealizableOn (principal (V := Fin (m+2)))
        (TopologyDepth.Synthesis.Zero.Environment principal κTop) [0] cap → 3 ≤ cap) := by
  refine ⟨⟨extended_two (m+2),extended_lower (m+2)⟩,⟨restricted_three m,?_⟩⟩
  intro cap realized
  exact principal_lower [0] (a := (0 : Fin (m+2))) (v := (0 : Fin (m+2)))
    (u := (1 : Fin (m+2))) (List.mem_singleton.mpr rfl) (by
      intro equal
      have values := congrArg Fin.val equal
      simp only [Fin.val_zero,Fin.val_one] at values
      omega) cap realized

/-- info: 'ModalDistribution.LowerBound.PayloadDomainRestriction.restriction_exact' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms restriction_exact

end ModalDistribution.LowerBound.PayloadDomainRestriction
