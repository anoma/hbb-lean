import ModalDistribution.LowerBound.SeedClassOptimumBounds
import ModalDistribution.LowerBound.SeedClassOptimumFast
import ModalDistribution.LowerBound.SeedClassFixedRowsCheck
import ModalDistribution.LowerBound.SeedSearchSize

/-! # Exact finite synthesis for static admitted exposure rows

The finite profile check recognizes the scope of this compiler. Every
zero-budget exposure instance passes. Arbitrary advertised budgets are
retained, and entries at non-admitted profiles are not changed. The returned
protocol achieves the original protected optimum and preserves the original
fast contracts and an honest one-proposal depth-three fast witness.
-/

namespace ModalDistribution.LowerBound.StaticExposureSynthesis

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open TopologyDepth.Synthesis (Target Within)
open SeedProtectedOptimum (RealizableOn)

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]

/-- An explicit optimizer and compiler for each finite instance with fixed admitted rows.
The protocol in the conclusion is the checked executable constructor applied
to the actual return value of the terminating finite search. -/
theorem fixed_rows
    (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (code : SeedClass.Code V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (rows : SeedClass.FixedRows T (fromTable table) B code)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) :
    ∃ output : SeedOptimumSearch.Output P V,
      ∃ result : SeedClassOptimumSearch.synthesize participants values learners bases table B code 4 = some output,
        let Proto := SeedClassOptimumSearch.Fast.protocol T participants allP values allV learners code
          bases basis table B stable rows 4 result
        HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧ Proto.HidingCompletion ∧
        HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (r := 0) Proto (fun a => a ∈ learners) ∧
        Proto.env = Environment B T (fromTable table) 0 ∧
        (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
        (∀ x : Target T, x.learner ∈ learners →
          ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within output.depth x M) ∧
        (∀ proposer receiver : P, ∀ a v : V, a ∈ learners →
          ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧
            (∀ p h, IsLive (symbols 0).toBase M p h) ∧
            (M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
            (∃ s ∈ M.history.val, s.place = proposer ∧ s.event = .some ⟨.propose,[v]⟩ ∧
              ∀ w ∈ M.history.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
            ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols 0).deliverFast a v) ∧
              d.place = receiver ∧ HonestCone d ∧ worldDepth d = 3) ∧
        (∀ cap, RealizableOn T (Environment B T (fromTable table) 0) learners cap →
          output.depth ≤ cap) ∧ output.depth ≤ 4 := by
  obtain ⟨output,result,bound,_,minimal,_,_⟩ :=
    SeedClassOptimum.synthesize_optimum T participants allP values allV learners
      bases basis table B stable code rows nonempty
  obtain ⟨correct,hide,fast,env,net,targets⟩ :=
    SeedClassOptimumSearch.Fast.compiled T participants allP values allV learners code
      bases basis table B stable rows nonempty 4 result
  exact ⟨output,result,correct,hide,fast,env,net,targets,
    fun p q a v member => SeedClassOptimumSearch.Fast.compiled_fast_three T participants allP values allV
      learners code bases basis table B stable rows nonempty 4 result p q a v member,
    minimal,bound⟩

/-- The class code is mechanically computed from the finite exposure table.
The only extra scope premise is the executable admitted-profile check. -/
theorem checked_rows
    (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (observer : P) (defaultValue : V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (passed : SeedClassFixedRowsCheck.check participants values bases table B observer = true) :
    let code := SeedClassFiniteCode.code T table B nonempty observer values allV defaultValue
    let rows := (SeedClassFixedRowsCheck.check_iff_fixedRows T participants allP values allV
      bases basis table B stable nonempty observer defaultValue).mp passed
    ∃ output : SeedOptimumSearch.Output P V,
      ∃ result : SeedClassOptimumSearch.synthesize participants values learners bases table B code 4 = some output,
        let Proto := SeedClassOptimumSearch.Fast.protocol T participants allP values allV learners code
          bases basis table B stable rows 4 result
        HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧ Proto.HidingCompletion ∧
        HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (r := 0) Proto (fun a => a ∈ learners) ∧
        Proto.env = Environment B T (fromTable table) 0 ∧
        (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
        (∀ x : Target T, x.learner ∈ learners →
          ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within output.depth x M) ∧
        (∀ proposer receiver : P, ∀ a v : V, a ∈ learners →
          ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧
            (∀ p h, IsLive (symbols 0).toBase M p h) ∧
            (M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
            (∃ s ∈ M.history.val, s.place = proposer ∧ s.event = .some ⟨.propose,[v]⟩ ∧
              ∀ w ∈ M.history.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
            ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols 0).deliverFast a v) ∧
              d.place = receiver ∧ HonestCone d ∧ worldDepth d = 3) ∧
        (∀ cap, RealizableOn T (Environment B T (fromTable table) 0) learners cap →
          output.depth ≤ cap) ∧ output.depth ≤ 4 := by
  exact fixed_rows T participants allP values allV learners
    (SeedClassFiniteCode.code T table B nonempty observer values allV defaultValue)
    bases basis table B stable
    ((SeedClassFixedRowsCheck.check_iff_fixedRows T participants allP values allV
      bases basis table B stable nonempty observer defaultValue).mp passed) nonempty

/-- Every zero-budget exposure table is in the decidable synthesis class. -/
theorem zero_budget
    (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (observer : P) (defaultValue : V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (zero : ∀ a, B a = 0) :
    let passed := SeedClassFixedRowsCheck.check_of_zero T participants allP values allV
      bases basis table B stable zero observer
    let code := SeedClassFiniteCode.code T table B nonempty observer values allV defaultValue
    let rows := (SeedClassFixedRowsCheck.check_iff_fixedRows T participants allP values allV
      bases basis table B stable nonempty observer defaultValue).mp passed
    ∃ output : SeedOptimumSearch.Output P V,
      ∃ result : SeedClassOptimumSearch.synthesize participants values learners bases table B code 4 = some output,
        let Proto := SeedClassOptimumSearch.Fast.protocol T participants allP values allV learners code
          bases basis table B stable rows 4 result
        HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧ Proto.HidingCompletion ∧
        HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (r := 0) Proto (fun a => a ∈ learners) ∧
        Proto.env = Environment B T (fromTable table) 0 ∧
        (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
        (∀ x : Target T, x.learner ∈ learners →
          ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within output.depth x M) ∧
        (∀ proposer receiver : P, ∀ a v : V, a ∈ learners →
          ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧
            (∀ p h, IsLive (symbols 0).toBase M p h) ∧
            (M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
            (∃ s ∈ M.history.val, s.place = proposer ∧ s.event = .some ⟨.propose,[v]⟩ ∧
              ∀ w ∈ M.history.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
            ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols 0).deliverFast a v) ∧
              d.place = receiver ∧ HonestCone d ∧ worldDepth d = 3) ∧
        (∀ cap, RealizableOn T (Environment B T (fromTable table) 0) learners cap →
          output.depth ≤ cap) ∧ output.depth ≤ 4 := by
  exact checked_rows T participants allP values allV learners observer defaultValue bases basis
    table B stable nonempty
    (SeedClassFixedRowsCheck.check_of_zero T participants allP values allV
      bases basis table B stable zero observer)

/-- info: 'ModalDistribution.LowerBound.StaticExposureSynthesis.fixed_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_rows

/-- info: 'ModalDistribution.LowerBound.StaticExposureSynthesis.checked_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checked_rows

/-- info: 'ModalDistribution.LowerBound.StaticExposureSynthesis.zero_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_budget

end ModalDistribution.LowerBound.StaticExposureSynthesis
