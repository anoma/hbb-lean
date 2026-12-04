import ModalDistribution.LowerBound.SeedCompiler.SeedClassScopedParameters

/-! # Deciding fixed rows on the protected and active scope

Only admitted sequentiality profiles are tested. Uncoded unprotected rows
are unrestricted, and the original correlation program remains unchanged.
-/

namespace ModalDistribution.LowerBound.SeedClassScopedRowsCheck

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment
open SeedClass (Code FixedRowsOn)
open SeedClass.Executable (relatedCheck relatedCheck_spec)

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]

private theorem bool_eq_of_true_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

def check (participants : List P) (values learners : List V) (bases : V → List (List P))
    (table : Table P V) (B : V → Nat) (code : Code V) : Bool :=
  (validProfiles participants values bases table B).all fun profile =>
    decide (∀ p ∈ participants, ∀ a ∈ values,
      (a ∈ learners ∨ relatedCheck code a a = true) → ∀ b ∈ values,
      rowCheck table p (canonical (V := V) participants profile).val a b = relatedCheck code a b)

theorem check_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (code : Code V) :
    check participants values learners bases table B code = true ↔
      FixedRowsOn T (fromTable table) B (fun a => a ∈ learners) code := by
  simp only [check,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro tested M valid p a scope b
    let profile : P → Bool := fun q => HubFast.Executable.sequentialCheck q M.history.val
    have member : profile ∈ validProfiles participants values bases table B :=
      (finite_environment_spec T participants allP values allV bases basis table B stable
        M valid.2.1 valid.2.2).mpr valid
    have scope' : a ∈ learners ∨ relatedCheck code a a = true := by
      rcases scope with memberA | ⟨c,key⟩
      · exact Or.inl memberA
      · exact Or.inr ((relatedCheck_spec code a a).mpr ⟨c,key,key⟩)
    have same := tested profile member p (allP p) a (allV a) scope' b (allV b)
    have equal := table_exposure table p (canonical (V := V) participants profile).val M.history.val
      (fun q => (canonical_sequential participants allP profile q).trans
        (HubFast.Executable.sequentialCheck_spec q M.history.val))
    rw [← equal]
    change rowCheck table p (canonical (V := V) participants profile).val a b = true ↔ _
    rw [same]
    exact relatedCheck_spec code a b
  · intro rows profile member p _ a _ scope b _
    have admitted := (canonicalCheck_spec T participants allP values allV bases basis table B profile).mp
      ((mem_validProfiles participants allP values bases table B profile).mp member)
    have scope' : a ∈ learners ∨ ∃ c, code.key a = some c := by
      rcases scope with memberA | active
      · exact Or.inl memberA
      · obtain ⟨c,key,_⟩ := (relatedCheck_spec code a a).mp active
        exact Or.inr ⟨c,key⟩
    apply bool_eq_of_true_iff
    exact (rows _ admitted p a scope' b).trans (relatedCheck_spec code a b).symm

theorem check_of_protected_zero (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (admitted : ∃ M, Environment B T (fromTable table) 0 M) (observer : P) (defaultValue : V)
    (zero : ∀ a ∈ learners, B a = 0) :
    check participants values learners bases table B
      (ProtectedZeroBudgetRows.code T table B admitted observer values allV learners defaultValue) = true :=
  (check_spec T participants allP values allV learners bases basis table B stable _).mpr
    (SeedClass.fixedRowsOn_of_protected_zero T table B admitted observer
      values allV learners defaultValue stable zero)

/-- info: 'ModalDistribution.LowerBound.SeedClassScopedRowsCheck.check_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_spec

end ModalDistribution.LowerBound.SeedClassScopedRowsCheck
