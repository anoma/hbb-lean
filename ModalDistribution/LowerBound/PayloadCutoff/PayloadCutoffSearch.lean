import ModalDistribution.LowerBound.PayloadCutoff.SelectedPayloadCutoff
import ModalDistribution.LowerBound.PayloadCutoff.SelectedPayloadOptimumSearch
import ModalDistribution.LowerBound.ExposureOptimum.ChangingExposureStartupOptimum

/-! # Exact depth search using the finite payload threshold

Each depth test uses only the computed selected payload targets when the
ambient type has at least two listed distinct values. The empty and singleton
cases use the existing exact selector. After finding the least depth, one
full-target seed search at that depth provides executable protocol parameters;
the existing pruning and startup construction adds the actual depth-three
fast path. No noncomputable prototype choice occurs in these functions.
-/

namespace ModalDistribution.LowerBound.PayloadCutoffSearch

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open SeedProtectedOptimum (RealizableOn firstOn)
open TopologyDepth.Synthesis (Target Within)
open ChangingExposureOptimumBounds (searchBound)
open scoped Formula

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

def check (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (cap : Nat) : Bool :=
  if 2 ≤ (FiniteUnaryDiagram.distinct values).length then
    (SelectedPayloadOptimumSearch.select participants values learners
      (SelectedPayloadCutoff.testPayloads participants.length learners.length cap values)
      bases table B cap).isSome
  else (ChangingExposureOptimumSearch.select participants values learners bases table B cap).isSome

theorem check_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) (cap : Nat) :
    check participants values learners bases table B cap = true ↔
      RealizableOn T (Environment B T (fromTable table) 0) learners cap := by
  by_cases rich : 2 ≤ (FiniteUnaryDiagram.distinct values).length
  · rw [check,if_pos rich]
    obtain ⟨v,_,u,_,different⟩ := SelectedPayloadCutoff.two_distinct (FiniteUnaryDiagram.distinct values)
      (FiniteUnaryDiagram.distinct_nodup values) rich
    exact (SelectedPayloadOptimumSearch.select_iff_realizable T participants allP values allV learners
      _ bases basis table B stable nonempty v u different cap).trans
      (SelectedPayloadCutoff.testPayloads_iff_full T table B participants allP values allV learners
        bases basis stable nonempty cap)
  · rw [check,if_neg rich]
    exact ChangingExposureOptimum.select_iff_realizableOn T participants allP values allV learners
      bases basis table B stable nonempty cap

def firstCap (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (bound : Nat) : Option Nat :=
  (List.range (bound + 1)).find? (check participants values learners bases table B)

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
  have same := check_spec T participants allP values allV learners bases basis table B stable nonempty cap
  cases passed : check participants values learners bases table B cap <;>
    simp only [passed,Bool.false_eq_true,Bool.true_eq] at same ⊢
  · exact (decide_eq_false_iff_not.mpr (fun yes => same.mpr yes)).symm
  · exact decide_eq_true (same.mp trivial)

theorem firstCap_eq_search (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) (bound : Nat) :
    firstCap participants values learners bases table B bound =
      ChangingExposureOptimumSearch.firstCap participants values learners bases table B bound :=
  (firstCap_eq_firstOn T participants allP values allV learners bases basis table B stable nonempty bound).trans
    (ChangingExposureOptimum.firstCap_eq_firstOn T participants allP values allV learners bases basis
      table B stable nonempty bound).symm

/-- Construct full-target seed parameters only after the selected-target
depth search has found the least cap. -/
def rawSynthesize (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (bound : Nat) :
    Option (SeedOptimumSearch.Output P V) :=
  match firstCap participants values learners bases table B bound with
  | none => none
  | some cap => match ChangingExposureOptimumSearch.select participants values learners bases table B cap with
    | none => none
    | some seeds => match SeedHistoryFinite.build seeds with
      | none => none
      | some F => some ⟨cap,seeds,F⟩

theorem rawSynthesize_eq (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) (bound : Nat) :
    rawSynthesize participants values learners bases table B bound =
      ChangingExposureOptimumSearch.synthesize participants values learners bases table B bound := by
  unfold rawSynthesize ChangingExposureOptimumSearch.synthesize
  rw [firstCap_eq_search T participants allP values allV learners bases basis table B stable nonempty bound]
  rfl

def synthesize (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (bound : Nat) :
    Option (ChangingExposureStartupOptimum.Output P V) :=
  (rawSynthesize participants values learners bases table B bound).map
    (ChangingExposureStartupOptimum.prepare participants values learners bases)

theorem synthesize_eq (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) (bound : Nat) :
    synthesize participants values learners bases table B bound =
      ChangingExposureStartupOptimum.synthesize participants values learners bases table B bound := by
  unfold synthesize ChangingExposureStartupOptimum.synthesize
  rw [rawSynthesize_eq T participants allP values allV learners bases basis table B stable nonempty bound]

theorem firstCap_optimum (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) :
    ∃ cap, firstCap participants values learners bases table B (searchBound B learners) = some cap ∧
      cap ≤ searchBound B learners ∧ RealizableOn T (Environment B T (fromTable table) 0) learners cap ∧
      ∀ k, RealizableOn T (Environment B T (fromTable table) 0) learners k → cap ≤ k := by
  rw [firstCap_eq_firstOn T participants allP values allV learners bases basis table B stable nonempty]
  exact SeedProtectedOptimum.firstOn_spec T (Environment B T (fromTable table) 0) learners
    (searchBound B learners) (ChangingExposureOptimumBounds.upper T (fromTable table) B participants allP
      learners (ExposureProfileEnvironment.table_exposure table) stable nonempty)

/-- The computed output has the original exact minimax depth, executable
local rules, hiding completion, the original live theory and environment,
and an honest one-proposal fast delivery of depth three. -/
theorem synthesize_optimal_protocol (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) :
    ∃ (original : SeedOptimumSearch.Output P V)
      (result : ChangingExposureOptimumSearch.synthesize participants values learners bases table B
        (searchBound B learners) = some original),
      let output := ChangingExposureStartupOptimum.prepare participants values learners bases original
      let Proto := ChangingExposureStartupOptimum.protocol T participants allP values allV learners bases basis
        table B stable (searchBound B learners) result
      synthesize participants values learners bases table B (searchBound B learners) = some output ∧
      output.depth ≤ searchBound B learners ∧
      HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧ Proto.HidingCompletion ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees Proto (fun a => a ∈ learners) ∧
      Proto.env = Environment B T (fromTable table) 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      (∀ x : Target T, x.learner ∈ learners →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within output.depth x M) ∧
      (∀ k, RealizableOn T (Environment B T (fromTable table) 0) learners k → output.depth ≤ k) ∧
      (∀ proposer receiver a v, a ∈ learners →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧
          ChangingExposureStartupOptimum.FastWithin proposer receiver a v M) ∧
      (∀ M, ChangingExposureStartupOptimum.rulesCheck participants values learners bases table B output
          M.history = true ↔ M ∈ Proto.executions) ∧
      ((∃ x : Target T, x.learner ∈ learners) → 2 ≤ output.depth) ∧
      ((¬ ∃ x : Target T, x.learner ∈ learners) → output.depth = 0) := by
  obtain ⟨original,result,checked⟩ :=
    ChangingExposureStartupOptimum.synthesize_optimal_protocol T participants allP values allV learners
      bases basis table B stable nonempty
  refine ⟨original,result,?_,checked.2⟩
  exact (synthesize_eq T participants allP values allV learners bases basis table B stable nonempty _).trans checked.1

/-- info: 'ModalDistribution.LowerBound.PayloadCutoffSearch.check_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_spec

/-- info: 'ModalDistribution.LowerBound.PayloadCutoffSearch.synthesize_optimal_protocol' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms synthesize_optimal_protocol

end ModalDistribution.LowerBound.PayloadCutoffSearch
