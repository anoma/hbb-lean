import ModalDistribution.LowerBound.ExposureCorrelation.FiniteCorrelationClasses
import ModalDistribution.LowerBound.SeedCompiler.SeedClassRules

/-! # Finite class codes for zero-budget exposure tables

All data fields of the class code are executable: a first related index,
a list lookup for its representative, and the list of active class indices.
The original exposure table and its exact environment remain unchanged.
-/

namespace ModalDistribution.LowerBound.SeedClassFiniteCode

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table fromTable)

variable {P V : Type}

def ofRelation (related : V → V → Bool)
    (symmetric : ∀ {a b}, FiniteCorrelationClasses.Related related a b →
      FiniteCorrelationClasses.Related related b a)
    (transitive : ∀ {a b c}, FiniteCorrelationClasses.Related related a b →
      FiniteCorrelationClasses.Related related b c → FiniteCorrelationClasses.Related related a c)
    (values : List V) (allV : ∀ v, v ∈ values) (defaultValue : V) : SeedClass.Code V where
  key := FiniteCorrelationClasses.key related values
  anchor := FiniteCorrelationClasses.representative values defaultValue
  classes := FiniteCorrelationClasses.classes related values values
  cover := fun _ _ => FiniteCorrelationClasses.all_cover related values allV
  anchor_key := fun _ => FiniteCorrelationClasses.classes_representative_key
    related symmetric transitive values values defaultValue

theorem ofRelation_related (related : V → V → Bool)
    (symmetric : ∀ {a b}, FiniteCorrelationClasses.Related related a b →
      FiniteCorrelationClasses.Related related b a)
    (transitive : ∀ {a b c}, FiniteCorrelationClasses.Related related a b →
      FiniteCorrelationClasses.Related related b c → FiniteCorrelationClasses.Related related a c)
    (values : List V) (allV : ∀ v, v ∈ values) (defaultValue : V) (a b : V) :
    (ofRelation related symmetric transitive values allV defaultValue).Related a b ↔
      related a b = true :=
  (FiniteCorrelationClasses.related_iff_keys related symmetric transitive values allV defaultValue a b).symm

variable [Nonempty P] [DecidableEq P] [DecidableEq V]

private theorem table_symmetric (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (admitted : ∃ M, Environment B T (fromTable table) 0 M) (observer : P) :
    ∀ {a b}, FiniteCorrelationClasses.Related (ZeroBudgetExposureRows.relationCheck table observer) a b →
      FiniteCorrelationClasses.Related (ZeroBudgetExposureRows.relationCheck table observer) b a := by
  obtain ⟨M,valid⟩ := admitted
  intro a b edge
  apply (ZeroBudgetExposureRows.relationCheck_spec table observer b a).mpr
  exact ZeroBudgetExposureRows.relation_symmetric valid observer
    ((ZeroBudgetExposureRows.relationCheck_spec table observer a b).mp edge)

private theorem table_transitive (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (admitted : ∃ M, Environment B T (fromTable table) 0 M) (observer : P) :
    ∀ {a b c}, FiniteCorrelationClasses.Related (ZeroBudgetExposureRows.relationCheck table observer) a b →
      FiniteCorrelationClasses.Related (ZeroBudgetExposureRows.relationCheck table observer) b c →
      FiniteCorrelationClasses.Related (ZeroBudgetExposureRows.relationCheck table observer) a c := by
  obtain ⟨M,valid⟩ := admitted
  intro a b c left right
  apply (ZeroBudgetExposureRows.relationCheck_spec table observer a c).mpr
  exact ZeroBudgetExposureRows.relation_transitive valid observer
    ((ZeroBudgetExposureRows.relationCheck_spec table observer a b).mp left)
    ((ZeroBudgetExposureRows.relationCheck_spec table observer b c).mp right)

def code (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (admitted : ∃ M, Environment B T (fromTable table) 0 M) (observer : P)
    (values : List V) (allV : ∀ v, v ∈ values) (defaultValue : V) : SeedClass.Code V :=
  ofRelation (ZeroBudgetExposureRows.relationCheck table observer)
    (table_symmetric T table B admitted observer) (table_transitive T table B admitted observer)
    values allV defaultValue

theorem code_related (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (admitted : ∃ M, Environment B T (fromTable table) 0 M) (observer : P)
    (values : List V) (allV : ∀ v, v ∈ values) (defaultValue : V) (a b : V) :
    (code T table B admitted observer values allV defaultValue).Related a b ↔
      ZeroBudgetExposureRows.relation (fromTable table) observer a b :=
  (ofRelation_related _ _ _ values allV defaultValue a b).trans
    (ZeroBudgetExposureRows.relationCheck_spec table observer a b)

theorem fixedRows (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (admitted : ∃ M, Environment B T (fromTable table) 0 M) (observer : P)
    (values : List V) (allV : ∀ v, v ∈ values) (defaultValue : V)
    (stable : LocalEnvStable T (fromTable table) B) (zero : ∀ a, B a = 0) :
    SeedClass.FixedRows T (fromTable table) B (code T table B admitted observer values allV defaultValue) := by
  intro M valid p a b
  rw [ZeroBudgetExposureRows.correlation_eq_relation
    (ExposureProfileEnvironment.table_exposure table) stable zero valid p observer]
  exact (code_related T table B admitted observer values allV defaultValue a b).symm

/-- info: 'ModalDistribution.LowerBound.SeedClassFiniteCode.fixedRows' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedRows

end ModalDistribution.LowerBound.SeedClassFiniteCode
