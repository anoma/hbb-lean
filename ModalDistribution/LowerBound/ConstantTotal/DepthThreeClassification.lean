import ModalDistribution.LowerBound.ConstantTotal.DepthThreeQuorumCheck
import ModalDistribution.LowerBound.ConstantTotal.ProtectedDepthTwoLower
import ModalDistribution.LowerBound.ConstantTotal.DoubleTripleFastCompiler
import ModalDistribution.LowerBound.ConstantTotal.ConstantTotalOptimumBounds

/-! # Exact constant-total depth in singly exponential time

For one shared quorum system, a nonempty protected target family, and at
least two payloads, the original optimum is two at the established hub/pair
boundary, three when every triple quorum intersection has two participants,
and four otherwise. Lower bounds quantify over the original CorrectOn and
hiding-completable protocol class. Advertised budgets do not affect this
constant-total environment.
-/

namespace ModalDistribution.LowerBound.DepthThreeClassification

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open DepthTwoClassification (T Environment Hub Pair)
open DepthTwoClassification.Executable (Basis boundaryCheck boundaryCheck_spec)
open TripleQuorumLower (DoubleTripleIntersection)
open DepthThreeQuorumCheck (doubleTripleCheck doubleTripleCheck_spec depthCheck)
open SeedProtectedOptimum (RealizableOn firstOn)
open TopologyDepth.Synthesis (Target Within)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

theorem doubleTriple_iff (L : Semifilter P) :
    DoubleTripleIntersection L ↔ DoubleTripleSeedSafety.DoubleTriple L := by
  constructor
  · intro property U hu W hw R hr q
    obtain ⟨p, r, different, hp, hq⟩ := property U hu W hw R hr
    by_cases equal : p = q
    · exact ⟨r, hq.1, hq.2.1, hq.2.2, fun same => different (equal.trans same.symm)⟩
    · exact ⟨p, hp.1, hp.2.1, hp.2.2, equal⟩
  · intro property U hu W hw R hr
    let q : P := Classical.ofNonempty
    obtain ⟨p, pu, pw, pr, _⟩ := property U hu W hw R hr q
    obtain ⟨r, ru, rw, rr, different⟩ := property U hu W hw R hr p
    exact ⟨p, r, Ne.symm different, ⟨pu, pw, pr⟩, ⟨ru, rw, rr⟩⟩

theorem nonempty_environment (L : Semifilter P) :
    ∃ M : Model (signature V) P, Environment L M := by
  let M : Model (signature V) P := PaddedEcho.run (T L) κTop ∅ emptyHist
  refine ⟨M, DepthTwoClassification.standard_of_hits (S := Set.univ) ?_
    rfl (PaddedEcho.run_corr ..) ?_⟩
  · intro U hu W hw
    obtain ⟨p, pu, pw⟩ := L.pairwiseInter hu hw
    exact ⟨p, trivial, pu, pw⟩
  · intro p _ w z hw
    exact (mem_emptyHist w hw).elim

theorem lower_two (L : Semifilter P) (learners : List V)
    (targets : ∃ x : Target (T L), x.learner ∈ learners)
    {cap : Nat} (realized : RealizableOn (T L) (Environment L) learners cap) : 2 ≤ cap := by
  obtain ⟨x, member⟩ := targets
  obtain ⟨_, _, _, _, _, witnesses⟩ := realized
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, after, depth⟩ := witnesses x member
  exact Nat.le_trans (TopologyDepth.after_lower after) depth

variable [DecidableEq P] [DecidableEq V]

theorem upper_three (L : Semifilter P) (property : DoubleTripleIntersection L)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (bases : List (List P)) (basis : Basis L bases) :
    RealizableOn (T L) (Environment L) learners 3 := by
  let B : V → Nat := fun _ => 0
  have stable : HBB4.HeterogeneousRecovery.Concrete.LocalEnvStable (T L) κTop B :=
    (HBB4.HeterogeneousRecovery.Concrete.localEnvStable_constant (T L) κTop 0).mpr
      (HBB4.Local.Hiding.top_envStable (T L) 0)
  have uniform : ExposureProfileEnvironment.QuorumBasis (T (V := V) L) (fun _ => bases) :=
    ⟨fun _ Q hq => basis.sound Q hq, fun _ Q hq => basis.covers Q hq⟩
  have environment : HBB4.HeterogeneousRecovery.Concrete.Environment B (T L) κTop 0 =
      Environment (V := V) L := ConstantTotalOptimum.environment_eq_zero (T L) κTop B
        (fun _ _ _ _ => trivial)
  have inhabited : ∃ M, HBB4.HeterogeneousRecovery.Concrete.Environment B (T L) κTop 0 M :=
    environment ▸ nonempty_environment L
  have real := DoubleTripleFiniteAssembly.realizable L ((doubleTriple_iff L).mp property) B
    participants allP values allV learners anchor (fun _ => bases) uniform stable inhabited
  exact environment ▸ real

omit [DecidableEq P] [DecidableEq V] in
theorem cap_two_iff (L : Semifilter P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    {a v u : V} (member : a ∈ learners) (different : v ≠ u) :
    RealizableOn (T L) (Environment L) learners 2 ↔ Hub L ∨ Pair L := by
  constructor
  · exact ProtectedDepthTwoLower.cap_two_boundary L participants allP learners member different
  · intro boundary
    exact SeedProtectedOptimum.realizableOn_of_realizable (T L) (Environment L) learners
      ((DepthTwoClassification.cap_two_iff L v u different participants allP values allV).mpr boundary)

theorem cap_three_iff (L : Semifilter P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : List (List P)) (basis : Basis L bases)
    {a v u : V} (member : a ∈ learners) (different : v ≠ u) :
    RealizableOn (T L) (Environment L) learners 3 ↔ Hub L ∨ DoubleTripleIntersection L := by
  constructor
  · exact TripleQuorumLower.cap_three_boundary L participants allP learners member different
  · rintro (hub | triple)
    · exact ProtectedDepthTwoLower.cap_mono (T L) (Environment L) learners (by decide)
        ((cap_two_iff L participants allP values allV learners member different).mpr (Or.inl hub))
    · exact upper_three L triple participants allP values allV learners a bases basis

/-- The executable answer is attained and is a lower bound for every
original protected correct protocol with hiding completion. -/
theorem depthCheck_optimum (L : Semifilter P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : List (List P)) (basis : Basis L bases)
    {a v u : V} (member : a ∈ learners) (different : v ≠ u)
    (targets : ∃ x : Target (T L), x.learner ∈ learners) :
    RealizableOn (T L) (Environment L) learners (depthCheck participants bases) ∧
      ∀ cap, RealizableOn (T L) (Environment L) learners cap → depthCheck participants bases ≤ cap := by
  have boundarySpec := boundaryCheck_spec L participants allP bases basis
  have tripleSpec := doubleTripleCheck_spec L bases basis
  unfold depthCheck
  split
  · rename_i yes
    refine ⟨(cap_two_iff L participants allP values allV learners member different).mpr
      (boundarySpec.mp yes), fun _ real => lower_two L learners targets real⟩
  · rename_i noBoundary
    split
    · rename_i yesTriple
      refine ⟨upper_three L (tripleSpec.mp yesTriple) participants allP values allV learners a bases basis, ?_⟩
      intro cap real
      apply Classical.byContradiction
      intro small
      have two := ProtectedDepthTwoLower.cap_mono (T L) (Environment L) learners (by omega : cap ≤ 2) real
      exact noBoundary (boundarySpec.mpr
        ((cap_two_iff L participants allP values allV learners member different).mp two))
    · rename_i noTriple
      refine ⟨SeedProtectedOptimum.realizableOn_of_realizable (T L) (Environment L) learners
        (DepthTwoClassification.four_realizable L participants allP values allV), ?_⟩
      intro cap real
      apply Classical.byContradiction
      intro small
      have three := ProtectedDepthTwoLower.cap_mono (T L) (Environment L) learners (by omega : cap ≤ 3) real
      rcases (cap_three_iff L participants allP values allV learners bases basis member different).mp three with
        hub | triple
      · exact noBoundary (boundarySpec.mpr (Or.inl hub))
      · exact noTriple (tripleSpec.mpr triple)

theorem depthCheck_eq_firstOn (L : Semifilter P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : List (List P)) (basis : Basis L bases)
    {a v u : V} (member : a ∈ learners) (different : v ≠ u)
    (targets : ∃ x : Target (T L), x.learner ∈ learners) :
    firstOn (T L) (Environment L) learners 4 = some (depthCheck participants bases) := by
  have optimum := depthCheck_optimum L participants allP values allV learners bases basis member different targets
  have four := SeedProtectedOptimum.realizableOn_of_realizable (T L) (Environment L) learners
    (DepthTwoClassification.four_realizable L participants allP values allV)
  obtain ⟨n, equal, _, attained, least⟩ := SeedProtectedOptimum.firstOn_spec (T L) (Environment L) learners 4 four
  have left := least _ optimum.1
  have right := optimum.2 n attained
  have same : n = depthCheck participants bases := Nat.le_antisymm left right
  exact same ▸ equal

/-- Individual advertised budgets leave the exact answer unchanged because
the original constant-total environments are equal. -/
theorem depthCheck_optimum_budget (L : Semifilter P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : List (List P)) (basis : Basis L bases)
    {a v u : V} (member : a ∈ learners) (different : v ≠ u)
    (targets : ∃ x : Target (T L), x.learner ∈ learners) :
    let E := HBB4.HeterogeneousRecovery.Concrete.Environment B (T L) κTop 0
    RealizableOn (T L) E learners (depthCheck participants bases) ∧
      ∀ cap, RealizableOn (T L) E learners cap → depthCheck participants bases ≤ cap := by
  dsimp only
  rw [ConstantTotalOptimum.environment_eq_zero (T L) κTop B (fun _ _ _ _ => trivial)]
  exact depthCheck_optimum L participants allP values allV learners bases basis member different targets

/-- info: 'ModalDistribution.LowerBound.DepthThreeClassification.depthCheck_optimum_budget' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms depthCheck_optimum_budget

end ModalDistribution.LowerBound.DepthThreeClassification
