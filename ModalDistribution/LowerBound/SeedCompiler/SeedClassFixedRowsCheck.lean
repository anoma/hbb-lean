import ModalDistribution.LowerBound.SeedCompiler.SeedClassFiniteCode

/-! # Deciding whether admitted exposure rows are fixed

The check compares every admitted sequentiality profile with the empty-history
relation. Thus the class compiler can be selected for any table passing this
finite check, including positive advertised budgets. Budget zero is a proved
sufficient condition, not a restriction built into the executable test.
-/

namespace ModalDistribution.LowerBound.SeedClassFixedRowsCheck

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]

private theorem bool_eq_of_true_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

omit [Nonempty P] in
private theorem canonical_row (participants : List P) (allP : ∀ p, p ∈ participants)
    (table : Table P V) (profile : P → Bool) (p : P) (a b : V) :
    fromTable table p (canonical (V := V) participants profile).val a b ↔ table p profile a b = true := by
  have same : (fun q => HubFast.Executable.sequentialCheck q
      (canonical (V := V) participants profile).val) = profile := by
    funext q
    exact bool_eq_of_true_iff ((HubFast.Executable.sequentialCheck_spec q _).trans
      (canonical_sequential participants allP profile q))
  simp only [fromTable,rowCheck,same]

def check (participants : List P) (values : List V) (bases : V → List (List P))
    (table : Table P V) (B : V → Nat) (observer : P) : Bool :=
  (validProfiles participants values bases table B).all fun profile =>
    decide (∀ p ∈ participants, ∀ a ∈ values, ∀ b ∈ values,
      table p profile a b = ZeroBudgetExposureRows.relationCheck table observer a b)

def StaticRows (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (observer : P) : Prop :=
  ∀ M : Model (signature V) P, Environment B T κ 0 M →
    ∀ p, κ p M.history.val = ZeroBudgetExposureRows.relation κ observer

theorem check_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (observer : P) :
    check participants values bases table B observer = true ↔ StaticRows T (fromTable table) B observer := by
  simp only [check,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro tested M valid p
    let profile : P → Bool := fun q => HubFast.Executable.sequentialCheck q M.history.val
    have member : profile ∈ validProfiles participants values bases table B :=
      (finite_environment_spec T participants allP values allV bases basis table B stable
        M valid.2.1 valid.2.2).mpr valid
    funext a b
    have same := tested profile member p (allP p) a (allV a) b (allV b)
    change (table p profile a b = true) =
      (ZeroBudgetExposureRows.relationCheck table observer a b = true)
    rw [same]
  · intro fixed profile member p _ a _ b _
    have admitted := (canonicalCheck_spec T participants allP values allV bases basis table B profile).mp
      ((mem_validProfiles participants allP values bases table B profile).mp member)
    have same := congrFun (congrFun (fixed _ admitted p) a) b
    apply bool_eq_of_true_iff
    exact (canonical_row participants allP table profile p a b).symm.trans
      ((Iff.of_eq same).trans (ZeroBudgetExposureRows.relationCheck_spec table observer a b).symm)

theorem check_iff_fixedRows (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (admitted : ∃ M, Environment B T (fromTable table) 0 M) (observer : P) (defaultValue : V) :
    check participants values bases table B observer = true ↔
      SeedClass.FixedRows T (fromTable table) B
        (SeedClassFiniteCode.code T table B admitted observer values allV defaultValue) := by
  rw [check_spec T participants allP values allV bases basis table B stable observer]
  constructor
  · intro fixed M valid p a b
    rw [fixed M valid p]
    exact (SeedClassFiniteCode.code_related T table B admitted observer values allV defaultValue a b).symm
  · intro fixed M valid p
    funext a b
    exact propext ((fixed M valid p a b).trans
      (SeedClassFiniteCode.code_related T table B admitted observer values allV defaultValue a b))

theorem check_of_zero (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (zero : ∀ a, B a = 0) (observer : P) :
    check participants values bases table B observer = true := by
  apply (check_spec T participants allP values allV bases basis table B stable observer).mpr
  intro M valid p
  exact ZeroBudgetExposureRows.correlation_eq_relation (table_exposure table) stable zero valid p observer

/-- info: 'ModalDistribution.LowerBound.SeedClassFixedRowsCheck.check_iff_fixedRows' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_iff_fixedRows

end ModalDistribution.LowerBound.SeedClassFixedRowsCheck
