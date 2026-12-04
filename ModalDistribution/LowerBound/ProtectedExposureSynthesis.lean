import ModalDistribution.LowerBound.SeedClassScopedOptimumBounds
import ModalDistribution.LowerBound.SeedClassScopedOptimumFast
import ModalDistribution.LowerBound.SeedClassScopedRowsCheck
import ModalDistribution.LowerBound.SeedSearchSize

/-! # Exact finite synthesis with fixed protected and active exposure rows

The finite profile check recognizes the scope of this compiler. Every exposure instance whose protected learners have budget zero passes.
Uncoded unprotected rows may change. Arbitrary advertised budgets are
retained, and entries at non-admitted profiles are not changed. The returned
protocol achieves the original protected optimum and preserves the original
fast contracts and an honest one-proposal depth-three fast witness.
-/

namespace ModalDistribution.LowerBound.ProtectedExposureSynthesis

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open TopologyDepth.Synthesis (Target Within)
open SeedProtectedOptimum (RealizableOn)

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]

/-- An explicit optimizer and compiler for each finite instance with fixed protected and active admitted rows.
The protocol in the conclusion is the checked executable constructor applied
to the actual return value of the terminating finite search. -/
theorem fixed_rows
    (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (code : SeedClass.Code V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (rows : SeedClass.FixedRowsOn T (fromTable table) B (fun a => a ∈ learners) code)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) :
    ∃ output : SeedOptimumSearch.Output P V,
      ∃ result : SeedClassScopedOptimumSearch.synthesize participants values learners bases table B code 4 = some output,
        let Proto := SeedClassScopedOptimumSearch.Fast.protocol T participants allP values allV learners code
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
    SeedClassScopedOptimum.synthesize_optimum T participants allP values allV learners
      bases basis table B stable code rows nonempty
  obtain ⟨correct,hide,fast,env,net,targets⟩ :=
    SeedClassScopedOptimumSearch.Fast.compiled T participants allP values allV learners code
      bases basis table B stable rows nonempty 4 result
  exact ⟨output,result,correct,hide,fast,env,net,targets,
    fun p q a v member => SeedClassScopedOptimumSearch.Fast.compiled_fast_three T participants allP values allV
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
    (passed : SeedClassScopedRowsCheck.check participants values learners bases table B
      (ProtectedZeroBudgetRows.code T table B nonempty observer values allV learners defaultValue) = true) :
    let code := ProtectedZeroBudgetRows.code T table B nonempty observer values allV learners defaultValue
    let rows := (SeedClassScopedRowsCheck.check_spec T participants allP values allV learners
      bases basis table B stable code).mp passed
    ∃ output : SeedOptimumSearch.Output P V,
      ∃ result : SeedClassScopedOptimumSearch.synthesize participants values learners bases table B code 4 = some output,
        let Proto := SeedClassScopedOptimumSearch.Fast.protocol T participants allP values allV learners code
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
    (ProtectedZeroBudgetRows.code T table B nonempty observer values allV learners defaultValue)
    bases basis table B stable
    ((SeedClassScopedRowsCheck.check_spec T participants allP values allV learners
      bases basis table B stable
      (ProtectedZeroBudgetRows.code T table B nonempty observer values allV learners defaultValue)).mp passed) nonempty

/-- Zero budgets on protected learners alone place an exposure table in the decidable synthesis class. -/
theorem protected_zero
    (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (observer : P) (defaultValue : V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (zero : ∀ a ∈ learners, B a = 0) :
    let passed := SeedClassScopedRowsCheck.check_of_protected_zero T participants allP values allV learners
      bases basis table B stable nonempty observer defaultValue zero
    let code := ProtectedZeroBudgetRows.code T table B nonempty observer values allV learners defaultValue
    let rows := (SeedClassScopedRowsCheck.check_spec T participants allP values allV learners
      bases basis table B stable code).mp passed
    ∃ output : SeedOptimumSearch.Output P V,
      ∃ result : SeedClassScopedOptimumSearch.synthesize participants values learners bases table B code 4 = some output,
        let Proto := SeedClassScopedOptimumSearch.Fast.protocol T participants allP values allV learners code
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
    (SeedClassScopedRowsCheck.check_of_protected_zero T participants allP values allV learners
      bases basis table B stable nonempty observer defaultValue zero)

/-- info: 'ModalDistribution.LowerBound.ProtectedExposureSynthesis.fixed_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_rows

/-- info: 'ModalDistribution.LowerBound.ProtectedExposureSynthesis.checked_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checked_rows

/-- info: 'ModalDistribution.LowerBound.ProtectedExposureSynthesis.protected_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms protected_zero

end ModalDistribution.LowerBound.ProtectedExposureSynthesis
