import ModalDistribution.LowerBound.SeedSearch.SeedNormalizationTransport
import ModalDistribution.LowerBound.SeedSearch.SeedWitnessExtraction
import ModalDistribution.LowerBound.SeedSearch.SeedOptimumSearch
import ModalDistribution.LowerBound.SeedSearch.SeedSingletonComplete

/-! # Exact finite synthesis for constant total correlation

This file discharges the normalization premise of the executable search.
Every original correct hiding protocol with bounded honest target witnesses
supplies a checked finite seed assignment. The converse is the explicit
seed-ready protocol, so the terminating Boolean test decides the original
feasibility predicate on this class.
-/

namespace ModalDistribution.LowerBound.ConstantTotalOptimum

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open SeedOptimumSearch (Complete Accepted)
open TopologyDepth.Synthesis (Within Realizable)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

theorem complete_two_values
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b) (v u : V) (different : v ≠ u) :
    Complete T κ B participants values bases := by
  intro cap realized
  obtain ⟨Proto,ok,hide,env,_,targets⟩ := realized
  have correct : HBB4.Local.CorrectOn Proto (fun a => a ∈ values) :=
    ⟨ok.1,fun M hx he hf l v _ => ok.2.1 M hx he hf l v,
      fun M hx he hf a b v _ => ok.2.2 M hx he hf a b v⟩
  obtain ⟨seeds,count,formed,honest,depth,F,built,permissions,input,serves⟩ :=
    SeedWitnessExtraction.select_all_targets Proto T κ B participants allP values allV values
      bases basis correct exposure stable env total v u different cap (fun x _ => targets x)
  obtain ⟨f,labels,fixed,candidates⟩ :=
    SeedHistoryFinite.normalized_assignments participants allP values allV seeds cap formed honest depth
  let e : EventLabelAutomorphism.Iso V := ⟨labels,fixed⟩
  let normalized := seeds.map (SeedNormalizationTransport.world f e)
  have normalizedFormed : ∀ d ∈ normalized, isHereditarilyTransitive d.time := by
    intro d hd
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hd
    exact SeedNormalizationTransport.hereditary f e s (formed s hs)
  obtain ⟨G,builtG⟩ := SeedHistoryFinite.build_complete normalized normalizedFormed
  have image : SeedNormalizationTransport.MemberImage f e F G :=
    SeedNormalizationTransport.image_of_covers f e
      (SeedHistoryFinite.build_sound built).1 (SeedHistoryFinite.build_sound builtG).1
  let Next := SeedNormalizationTransport.protocol f e Proto
  have nextCorrect : HBB4.Local.CorrectOn Next (fun a => a ∈ values) :=
    SeedNormalizationTransport.correctOn f e Proto _ correct
  have nextHide : Next.HidingCompletion :=
    SeedNormalizationTransport.hiding_completion f e Proto hide
  have nextEnv : Next.env = Environment B T κ 0 :=
    SeedNormalizationTransport.environment_eq f e Proto T κ B exposure stable env
  have nextSeed : ExposureSeedProjection.SeedPermissions Next T κ G :=
    SeedNormalizationTransport.seedPermissions f e Proto T κ exposure image permissions
  refine ⟨normalized,?_,G,builtG,SeedNormalizationTransport.seedInput f e image input,
    SeedReady.seedAgreement_of_extension Next T κ B nextCorrect.1 nextEnv total G nextSeed,
    ExposureSeedFiniteTest.checks_of_extension Next T κ B exposure stable G participants values
      values nextCorrect nextHide nextEnv nextSeed,?_⟩
  · change normalized ∈ SeedHistoryFinite.boundedAssignments participants values
      (SeedTargetEnumeration.enumerate participants values values bases).length cap
    change normalized ∈ SeedHistoryFinite.boundedAssignments participants values seeds.length cap
      at candidates
    rwa [count] at candidates
  · intro x member
    exact SeedNormalizationTransport.seedTarget f e image (serves x member)

/-- The finite search completeness premise holds without any cardinality
restriction on the finite payload type. Empty and singleton types use the
explicit depth-two singleton construction. -/
theorem complete
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b) : Complete T κ B participants values bases := by
  classical
  by_cases distinct : ∃ v u : V, v ≠ u
  · obtain ⟨v,u,ne⟩ := distinct
    exact complete_two_values T κ B participants allP values allV bases basis exposure stable total v u ne
  · letI : Subsingleton V := ⟨fun v u => Classical.byContradiction
      (fun ne => distinct ⟨v,u,ne⟩)⟩
    exact SeedSingletonComplete.complete T κ B participants allP values allV bases basis

/-- A terminating Boolean test for the original unbounded-history
feasibility predicate, for finite constant-total exposure instances. -/
theorem select_iff_realizable
    (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (anchor : V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (total : ∀ p h a b, fromTable table p h a b)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) (cap : Nat) :
    (SeedOptimumSearch.select participants values values bases table B cap).isSome = true ↔
      Realizable (Environment B T (fromTable table) 0) (Within (T := T) cap) :=
  SeedOptimumSearch.select_iff_realizable T participants allP values allV anchor bases basis table B
    stable total nonempty
    (complete T (fromTable table) B participants allP values allV bases basis
      (ExposureProfileEnvironment.table_exposure table) stable total) cap

/-- The executable least accepted depth equals the original mathematical
least feasible depth. There is no completeness oracle in this statement. -/
theorem firstCap_eq_original
    (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (anchor : V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (total : ∀ p h a b, fromTable table p h a b)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) (bound : Nat) :
    SeedOptimumSearch.firstCap participants values values bases table B bound =
      TopologyDepth.Synthesis.first (Environment B T (fromTable table) 0) T bound :=
  SeedOptimumSearch.firstCap_eq_original T participants allP values allV anchor bases basis table B
    stable total nonempty
    (complete T (fromTable table) B participants allP values allV bases basis
      (ExposureProfileEnvironment.table_exposure table) stable total) bound

/-- info: 'ModalDistribution.LowerBound.ConstantTotalOptimum.complete' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms complete

/-- info: 'ModalDistribution.LowerBound.ConstantTotalOptimum.select_iff_realizable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms select_iff_realizable

end ModalDistribution.LowerBound.ConstantTotalOptimum
