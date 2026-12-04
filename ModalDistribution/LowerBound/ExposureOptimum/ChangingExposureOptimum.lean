import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerRecoveryCompiler
import ModalDistribution.LowerBound.ExposureOptimum.ChangingExposureOptimumComplete
import ModalDistribution.LowerBound.ExposureOptimum.ChangingExposureOptimumBounds
import ModalDistribution.LowerBound.SeedSearch.SeedProtectedOptimumBounds

/-! # Exact computable depth for finite changing exposure tables

The finite selector passes exactly when an original correct protocol with
hiding completion realizes every protected target at the requested depth.
The constructed guarded protocol gives soundness; normalization of arbitrary
original protocols gives completeness. The bounded search therefore returns
the exact instance optimum and a concrete finite rule parameterization.
-/

namespace ModalDistribution.LowerBound.ChangingExposureOptimum

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open ChangingExposureOptimumSearch
open ChangingExposureParameters (Parameters)
open SeedOptimumSearch (assignments Output)
open SeedProtectedOptimum (RealizableOn firstOn firstOn_spec lower_two realizable_zero_of_no_targets)
open GuardedLearnerRecovery.Compiler (NormalizedSeed normalized_of_assignment)
open TopologyDepth.Synthesis (Target Within)
open ChangingExposureOptimumBounds (searchBound)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

theorem accepted_realizableOn (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    {cap : Nat} {seeds : List (World P (signature V).EventType)}
    (listed : seeds ∈ assignments participants values learners bases cap)
    (accepted : Accepted T table B participants values learners bases cap seeds) :
    RealizableOn T (Environment B T (fromTable table) 0) learners cap := by
  obtain ⟨F,built,parameters,targets⟩ := accepted
  have normal : NormalizedSeed F := normalized_of_assignment listed built
  let Proto := GuardedLearnerRecovery.Compiler.protocol F T participants allP values allV learners
    bases basis table B stable normal parameters
  have checked := GuardedLearnerRecovery.Compiler.compiled F T participants allP values allV learners
    bases basis table B stable normal parameters nonempty targets
  exact ⟨Proto,checked⟩

/-- The executable finite selector decides the original protected objective
without a fixed-row or common-budget assumption. -/
theorem select_iff_realizableOn (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) (cap : Nat) :
    (select participants values learners bases table B cap).isSome = true ↔
      RealizableOn T (Environment B T (fromTable table) 0) learners cap := by
  rw [select_spec T participants allP values allV learners bases basis table B stable]
  exact ⟨fun ⟨_,listed,accepted⟩ => accepted_realizableOn T participants allP values allV learners
    bases basis table B stable nonempty listed accepted,
    ChangingExposureOptimumComplete.complete T table B participants allP values allV learners bases basis stable cap⟩

theorem firstCap_eq_firstOn (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) (bound : Nat) :
    firstCap participants values learners bases table B bound =
      firstOn T (Environment B T (fromTable table) 0) learners bound := by
  classical
  unfold firstCap firstOn
  congr 1
  funext cap
  have same := select_iff_realizableOn T participants allP values allV learners bases basis table B stable nonempty cap
  cases passed : (select participants values learners bases table B cap).isSome <;>
    simp only [passed,Bool.false_eq_true,Bool.true_eq] at same ⊢
  · exact (decide_eq_false_iff_not.mpr (fun yes => same.mpr yes)).symm
  · exact decide_eq_true (same.mp trivial)

theorem synthesized_depth_eq_firstOn (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) (bound : Nat) :
    (synthesize participants values learners bases table B bound).map Output.depth =
      firstOn T (Environment B T (fromTable table) 0) learners bound :=
  (synthesize_depth participants values learners bases table B bound).trans
    (firstCap_eq_firstOn T participants allP values allV learners bases basis table B stable nonempty bound)

omit [Nonempty P] in
theorem output_selected (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (bound : Nat)
    {output : Output P V}
    (result : synthesize participants values learners bases table B bound = some output) :
    select participants values learners bases table B output.depth = some output.seeds := by
  cases depth : firstCap participants values learners bases table B bound with
  | none => simp only [synthesize,depth] at result; cases result
  | some cap =>
    cases picked : select participants values learners bases table B cap with
    | none => simp only [synthesize,depth,picked] at result; cases result
    | some seeds =>
      cases built : SeedHistoryFinite.build seeds with
      | none => simp only [synthesize,depth,picked,built] at result; cases result
      | some F =>
        have equal : (⟨cap,seeds,F⟩ : Output P V) = output := by
          simpa only [synthesize,depth,picked,built,Option.some.injEq] using result
        subst output
        exact picked

theorem synthesized_conditions (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (bound : Nat) {output : Output P V}
    (result : synthesize participants values learners bases table B bound = some output) :
    NormalizedSeed output.history ∧ Parameters T table B participants values learners bases output.history ∧
      ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget output.history output.depth x := by
  obtain ⟨_,_,built,parameters,targets⟩ := synthesize_sound T participants allP values allV learners
    bases basis table B stable bound result
  have picked := output_selected participants values learners bases table B bound result
  have listed := (select_sound T participants allP values allV learners bases basis table B stable picked).1
  exact ⟨normalized_of_assignment listed built,parameters,targets⟩

/-- The actual protocol produced from a successful finite search. -/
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
  GuardedLearnerRecovery.Compiler.protocol output.history T participants allP values allV learners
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
      Proto.env = Environment B T (fromTable table) 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ x : Target T, x.learner ∈ learners →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within output.depth x M := by
  have conditions :=
    synthesized_conditions T participants allP values allV learners bases basis table B stable bound result
  exact GuardedLearnerRecovery.Compiler.compiled output.history T participants allP values allV learners
    bases basis table B stable conditions.1 conditions.2.1 nonempty conditions.2.2

/-- This terminating finite computation is the exact instance minimax depth.
It returns zero precisely when no protected target exists. -/
theorem synthesize_optimum (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) :
    ∃ output : Output P V,
      synthesize participants values learners bases table B (searchBound B learners) = some output ∧
      output.depth ≤ searchBound B learners ∧
      RealizableOn T (Environment B T (fromTable table) 0) learners output.depth ∧
      (∀ k, RealizableOn T (Environment B T (fromTable table) 0) learners k → output.depth ≤ k) ∧
      ((∃ x : Target T, x.learner ∈ learners) → 2 ≤ output.depth) ∧
      ((¬ ∃ x : Target T, x.learner ∈ learners) → output.depth = 0) := by
  obtain ⟨n,first,bound,realized,minimal⟩ := firstOn_spec T
    (Environment B T (fromTable table) 0) learners (searchBound B learners)
    (ChangingExposureOptimumBounds.upper T (fromTable table) B participants allP learners
      (ExposureProfileEnvironment.table_exposure table) stable nonempty)
  have found : firstCap participants values learners bases table B (searchBound B learners) = some n :=
    (firstCap_eq_firstOn T participants allP values allV learners bases basis table B stable nonempty _).trans first
  have mapped := synthesize_depth participants values learners bases table B (searchBound B learners)
  rw [found] at mapped
  cases result : synthesize participants values learners bases table B (searchBound B learners) with
  | none => rw [result] at mapped; cases mapped
  | some output =>
    rw [result] at mapped
    have depth : output.depth = n := Option.some.inj mapped
    refine ⟨output,rfl,depth.symm ▸ bound,depth.symm ▸ realized,depth.symm ▸ minimal,?_,?_⟩
    · intro existsTarget
      exact depth.symm ▸ lower_two T _ learners realized existsTarget
    · intro noTargets
      have zero := minimal 0 (realizable_zero_of_no_targets T _ learners realized noTargets)
      omega

/-- info: 'ModalDistribution.LowerBound.ChangingExposureOptimum.select_iff_realizableOn'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms select_iff_realizableOn

/-- info: 'ModalDistribution.LowerBound.ChangingExposureOptimum.synthesize_optimum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms synthesize_optimum

end ModalDistribution.LowerBound.ChangingExposureOptimum
