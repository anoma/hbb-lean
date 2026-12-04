import ModalDistribution.LowerBound.ConstantTotal.RichSeedFiniteSlices
import ModalDistribution.LowerBound.ConstantTotal.DoubleTripleFiniteAssembly

/-! # A finite payload-independent list of all protected target templates

One placeholder value suffices while enumerating participant masks, learner
identifiers and designated deliverers. It is discarded from every template.
The resulting finite template list serves every payload of the ambient sort.
-/

namespace ModalDistribution.LowerBound.RichSeedTemplateEnumeration

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open TopologyDepth.Synthesis (Target)
open ExposureProfileEnvironment (QuorumBasis)
open RichSeedFamilySafety (Template)
open RichSeedFiniteSlices (Eligible)
open DoubleTripleSeedSafety (T DoubleTriple)
open SeedTargetEnumeration (Key Matches)
open scoped Formula PreHistory

variable {P V : Type} [DecidableEq P]

/-- The old enumeration proof only needs the queried payload to be listed. -/
theorem enumerate_selected (topology : Topology (signature V) P)
    (bases : V → List (List P)) (basis : QuorumBasis topology bases)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values learners : List V) (x : Target topology)
    (selected : x.value ∈ values) (learnerListed : x.learner ∈ learners) :
    ∃ k ∈ SeedTargetEnumeration.enumerate participants values learners bases, Matches k x := by
  obtain ⟨quorum,listed,same⟩ := ExposureSeedFiniteTest.liveLists_complete participants allP x.quorum
  let k : Key P V := ⟨x.learner,x.value,quorum,x.deliverer⟩
  have matching : Matches k x := ⟨rfl,rfl,same,rfl⟩
  refine ⟨k,List.mem_filter.mpr ⟨?_,
    (SeedTargetEnumeration.eligibleCheck_spec topology bases basis k).mpr
      (SeedTargetEnumeration.matches_eligible matching)⟩,matching⟩
  exact List.mem_flatMap.mpr ⟨x.learner,learnerListed,List.mem_flatMap.mpr
    ⟨x.value,selected,List.mem_flatMap.mpr ⟨quorum,listed,
      List.mem_map.mpr ⟨x.deliverer,allP x.deliverer,rfl⟩⟩⟩⟩

def fromKey (k : Key P V) : Template P V :=
  ⟨k.quorum,DoubleTripleFiniteAssembly.chosenProposer k,k.deliverer,k.learner⟩

def enumerate (participants : List P) (learners : List V) (placeholder : V)
    (bases : V → List (List P)) : List (Template P V) :=
  (SeedTargetEnumeration.enumerate participants [placeholder] learners bases).map fromKey

theorem eligible (L : Semifilter P) (participants : List P) (learners : List V)
    (placeholder : V) (bases : V → List (List P)) (basis : QuorumBasis (T L) bases) :
    ∀ t ∈ enumerate participants learners placeholder bases, Eligible L t := by
  intro t member
  obtain ⟨k,listed,rfl⟩ := List.mem_map.mp member
  have good := SeedTargetEnumeration.enumerate_eligible (T L) bases basis
    participants [placeholder] learners listed
  obtain ⟨proposer,different⟩ := DoubleTripleFiniteAssembly.chosenProposer_spec L k good
  exact ⟨good.1,proposer,good.2.1,different⟩

theorem learner_member (participants : List P) (learners : List V)
    (placeholder : V) (bases : V → List (List P))
    {t : Template P V} (member : t ∈ enumerate participants learners placeholder bases) :
    t.learner ∈ learners := by
  obtain ⟨k,listed,rfl⟩ := List.mem_map.mp member
  exact SeedTargetEnumeration.enumerate_learner participants [placeholder] learners bases listed

/-- Every original target has one template, for every ambient payload. -/
theorem coverage (L : Semifilter P) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (placeholder : V)
    (bases : V → List (List P)) (basis : QuorumBasis (T L) bases)
    (x : Target (T L)) (learnerListed : x.learner ∈ learners) :
    ∃ t ∈ enumerate participants learners placeholder bases,
      SeedReady.SeedTarget (t.history x.value) 3 x := by
  let y : Target (T L) := { x with value := placeholder }
  obtain ⟨k,listed,matching⟩ := enumerate_selected (T L) bases basis participants allP
    [placeholder] learners y (List.mem_singleton.mpr rfl) learnerListed
  have good := SeedTargetEnumeration.matches_eligible matching
  obtain ⟨proposer,different⟩ := DoubleTripleFiniteAssembly.chosenProposer_spec L k good
  let t := fromKey k
  refine ⟨t,List.mem_map.mpr ⟨k,listed,rfl⟩,?_⟩
  let actual : Key P V := ⟨k.learner,x.value,k.quorum,k.deliverer⟩
  have actualMatching : Matches actual x := ⟨matching.1,rfl,matching.2.2.1,matching.2.2.2⟩
  have actualGood := SeedTargetEnumeration.matches_eligible actualMatching
  have targetEqual := SeedTargetEnumeration.target_eq actualMatching actualGood
  rw [← targetEqual]
  exact ⟨t.root x.value,RichSeedFamilySafety.root_member t x.value,
    DoubleTripleSeedConstruction.witness k.quorum (DoubleTripleFiniteAssembly.chosenProposer k)
      k.deliverer k.learner x.value proposer good.2.1 different⟩

theorem nonempty_of_target (L : Semifilter P) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (placeholder : V)
    (bases : V → List (List P)) (basis : QuorumBasis (T L) bases)
    (target : ∃ x : Target (T L), x.learner ∈ learners) :
    ∃ t, t ∈ enumerate participants learners placeholder bases := by
  obtain ⟨x,learnerListed⟩ := target
  obtain ⟨t,listed,_⟩ := coverage L participants allP learners placeholder bases basis x learnerListed
  exact ⟨t,listed⟩

theorem nonempty_of_protected (L : Semifilter P) (triple : DoubleTriple L)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (placeholder : V) (learnerListed : placeholder ∈ learners)
    (bases : V → List (List P)) (basis : QuorumBasis (T L) bases) :
    ∃ t, t ∈ enumerate participants learners placeholder bases := by
  obtain ⟨Q,quorum⟩ := L.nonempty
  obtain ⟨q,hq⟩ := Semifilter.quorum_nonempty quorum
  obtain ⟨p,hp,_,_,different⟩ := triple Q quorum Q quorum Q quorum q
  apply nonempty_of_target L participants allP learners placeholder bases basis
  exact ⟨⟨placeholder,placeholder,Q,quorum,q,hq,p,hp,different⟩,learnerListed⟩

/-- info: 'ModalDistribution.LowerBound.RichSeedTemplateEnumeration.coverage' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coverage

end ModalDistribution.LowerBound.RichSeedTemplateEnumeration
