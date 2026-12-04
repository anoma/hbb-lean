import ModalDistribution.LowerBound.ConstantTotal.ConstantTotalArbitraryUpper
import ModalDistribution.LowerBound.ConstantTotal.RichSeedFamilyCompiler
import ModalDistribution.LowerBound.ConstantTotal.RichSeedFamilyExecutable

/-! # Exact constant-total optimum with infinitely many payloads

The finite quorum formula remains exact whenever fresh values can be chosen
outside finite lists. Nat supplies a computable such operation. Runtime
enumerability additionally requires an effective enumeration of the value
type; a fresh-value operation alone does not imply countability.
-/

namespace ModalDistribution.LowerBound.InfinitePayloadDepthClassification

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open DepthTwoClassification (T Environment Hub Pair)
open DepthTwoClassification.Executable (Basis boundaryCheck boundaryCheck_spec)
open DepthThreeQuorumCheck (depthCheck doubleTripleCheck doubleTripleCheck_spec)
open TripleQuorumLower (DoubleTripleIntersection)
open SeedProtectedOptimum (RealizableOn firstOn)
open TopologyDepth.Synthesis (Target Within)
open RichSeedFamilyFast.Executable (FreshSupply natFresh)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]

theorem upper_three (L : Semifilter P) (triple : DoubleTripleIntersection L)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V) (member : anchor ∈ learners)
    (bases : List (List P)) (basis : Basis L bases) (supply : FreshSupply V) :
    RealizableOn (T L) (Environment L) learners 3 := by
  let B : V → Nat := fun _ => 0
  have stable : HBB4.HeterogeneousRecovery.Concrete.LocalEnvStable (T L) κTop B :=
    (HBB4.HeterogeneousRecovery.Concrete.localEnvStable_constant (T L) κTop 0).mpr
      (HBB4.Local.Hiding.top_envStable (T L) 0)
  have uniform : ExposureProfileEnvironment.QuorumBasis (T (V := V) L) (fun _ => bases) :=
    ⟨fun _ Q hq => basis.sound Q hq,fun _ Q hq => basis.covers Q hq⟩
  have environment : HBB4.HeterogeneousRecovery.Concrete.Environment B (T L) κTop 0 =
      Environment (V := V) L :=
    ConstantTotalOptimum.environment_eq_zero (T L) κTop B (fun _ _ _ _ => trivial)
  have nonempty : ∃ M, HBB4.HeterogeneousRecovery.Concrete.Environment B (T L) κTop 0 M := by
    rw [environment]
    exact DepthThreeClassification.nonempty_environment L
  have realized := RichSeedFamilyFast.realizable L
    ((DepthThreeClassification.doubleTriple_iff L).mp triple) B participants allP learners anchor
    member (fun _ => bases) uniform stable supply.choose supply.absent nonempty
  exact environment ▸ realized

/-- The same computed number is attained on every payload and is a lower
bound against every original protected correct hiding-completable protocol. -/
theorem depthCheck_optimum (L : Semifilter P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V) (member : anchor ∈ learners)
    (bases : List (List P)) (basis : Basis L bases) (supply : FreshSupply V)
    (targets : ∃ x : Target (T L), x.learner ∈ learners) :
    RealizableOn (T L) (Environment L) learners (depthCheck participants bases) ∧
      ∀ cap, RealizableOn (T L) (Environment L) learners cap → depthCheck participants bases ≤ cap := by
  let other := supply.choose [anchor]
  have different : anchor ≠ other := by
    intro same
    exact supply.absent [anchor] (List.mem_singleton.mpr same.symm)
  have boundarySpec := boundaryCheck_spec L participants allP bases basis
  have tripleSpec := doubleTripleCheck_spec L bases basis
  unfold depthCheck
  split
  · rename_i yes
    refine ⟨?_,fun _ real => DepthThreeClassification.lower_two L learners targets real⟩
    rcases boundarySpec.mp yes with hub | pair
    · exact ConstantTotalArbitraryUpper.hub_realizable L hub anchor participants allP learners
    · exact ConstantTotalArbitraryUpper.pair_realizable L pair anchor learners
  · rename_i noBoundary
    split
    · rename_i yesTriple
      refine ⟨upper_three L (tripleSpec.mp yesTriple) participants allP learners anchor member
        bases basis supply,?_⟩
      intro cap real
      apply Classical.byContradiction
      intro small
      have two := ProtectedDepthTwoLower.cap_mono (T L) (Environment L) learners (by omega : cap ≤ 2) real
      exact noBoundary (boundarySpec.mpr
        (ProtectedDepthTwoLower.cap_two_boundary L participants allP learners member different two))
    · rename_i noTriple
      refine ⟨ConstantTotalArbitraryUpper.four_realizable L participants allP learners,?_⟩
      intro cap real
      apply Classical.byContradiction
      intro small
      have three := ProtectedDepthTwoLower.cap_mono (T L) (Environment L) learners (by omega : cap ≤ 3) real
      rcases TripleQuorumLower.cap_three_boundary L participants allP learners member different three with
        hub | triple
      · exact noBoundary (boundarySpec.mpr (Or.inl hub))
      · exact noTriple (tripleSpec.mpr triple)

theorem depthCheck_eq_firstOn (L : Semifilter P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V) (member : anchor ∈ learners)
    (bases : List (List P)) (basis : Basis L bases) (supply : FreshSupply V)
    (targets : ∃ x : Target (T L), x.learner ∈ learners) :
    firstOn (T L) (Environment L) learners 4 = some (depthCheck participants bases) := by
  have optimum := depthCheck_optimum L participants allP learners anchor member bases basis supply targets
  obtain ⟨n,equal,_,attained,least⟩ := SeedProtectedOptimum.firstOn_spec (T L) (Environment L) learners 4
    (ConstantTotalArbitraryUpper.four_realizable L participants allP learners)
  have same : n = depthCheck participants bases :=
    Nat.le_antisymm (least _ optimum.1) (optimum.2 n attained)
  exact same ▸ equal

theorem depthCheck_optimum_budget (L : Semifilter P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V) (member : anchor ∈ learners)
    (bases : List (List P)) (basis : Basis L bases) (supply : FreshSupply V)
    (targets : ∃ x : Target (T L), x.learner ∈ learners) :
    let E := HBB4.HeterogeneousRecovery.Concrete.Environment B (T L) κTop 0
    RealizableOn (T L) E learners (depthCheck participants bases) ∧
      ∀ cap, RealizableOn (T L) E learners cap → depthCheck participants bases ≤ cap := by
  dsimp only
  rw [ConstantTotalOptimum.environment_eq_zero (T L) κTop B (fun _ _ _ _ => trivial)]
  exact depthCheck_optimum L participants allP learners anchor member bases basis supply targets

/-- Equality is between the two original minimax quantities. Every learner
uses exactly L on both types; no unprotected learner constraints are deleted. -/
theorem finite_payload_equality {U : Type} [DecidableEq U]
    (L : Semifilter P) (participants : List P) (allP : ∀ p, p ∈ participants)
    (bases : List (List P)) (basis : Basis L bases)
    (learners : List V) (anchor : V) (member : anchor ∈ learners) (supply : FreshSupply V)
    (targets : ∃ x : Target (T L), x.learner ∈ learners)
    (finiteValues : List U) (allU : ∀ u, u ∈ finiteValues) (finiteLearners : List U)
    {a v u : U} (finiteMember : a ∈ finiteLearners) (different : v ≠ u)
    (finiteTargets : ∃ x : Target (T L), x.learner ∈ finiteLearners) :
    firstOn (T L) (Environment L) learners 4 =
      firstOn (T L) (Environment L) finiteLearners 4 := by
  rw [depthCheck_eq_firstOn L participants allP learners anchor member bases basis supply targets,
    DepthThreeClassification.depthCheck_eq_firstOn L participants allP finiteValues allU finiteLearners
      bases basis finiteMember different finiteTargets]

/-- A concrete computable infinite payload type needs no additional supply input. -/
theorem nat_optimum (L : Semifilter P) (B : Nat → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List Nat) (anchor : Nat) (member : anchor ∈ learners)
    (bases : List (List P)) (basis : Basis L bases)
    (targets : ∃ x : Target (T L), x.learner ∈ learners) :
    let E := HBB4.HeterogeneousRecovery.Concrete.Environment B (T L) κTop 0
    RealizableOn (T L) E learners (depthCheck participants bases) ∧
      ∀ cap, RealizableOn (T L) E learners cap → depthCheck participants bases ≤ cap :=
  depthCheck_optimum_budget L B participants allP learners anchor member bases basis natFresh targets

/-- info: 'ModalDistribution.LowerBound.InfinitePayloadDepthClassification.finite_payload_equality' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_payload_equality

/-- info: 'ModalDistribution.LowerBound.InfinitePayloadDepthClassification.nat_optimum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nat_optimum

end ModalDistribution.LowerBound.InfinitePayloadDepthClassification
