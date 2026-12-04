import ModalDistribution.LowerBound.ProtectedZeroBudgetRows

/-! # Fixed rows restricted to protected and coded learners

The class compiler only needs complete row information for a protected learner
or a learner with a class key. Other learners may have changing admitted rows.
This module keeps their original correlation program and environment intact.
-/

namespace ModalDistribution.LowerBound.SeedClass

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureSeedExtension ExposureSeedSafety ExposureSeedProjection
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

def FixedRowsOn (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (learners : Set V) (code : Code V) : Prop :=
  ∀ M : Model (signature V) P, Environment B T κ 0 M → ∀ p a,
    (a ∈ learners ∨ ∃ c, code.key a = some c) → ∀ b,
      κ p M.history.val a b ↔ code.Related a b

/-- Every coded edge is an edge of the original admitted correlation relation. -/
def SoundRows (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (code : Code V) : Prop :=
  ∀ M : Model (signature V) P, Environment B T κ 0 M →
    ∀ p a b, code.Related a b → κ p M.history.val a b

theorem FixedRows.on
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    {code : Code V} (rows : FixedRows T κ B code) (learners : Set V) :
    FixedRowsOn T κ B learners code :=
  fun M valid p a _ b => rows M valid p a b

theorem FixedRowsOn.sound
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    {learners : Set V} {code : Code V} (rows : FixedRowsOn T κ B learners code) :
    SoundRows T κ B code := by
  intro M valid p a b edge
  obtain ⟨c,ac,bc⟩ := edge
  exact (rows M valid p a (Or.inr ⟨c,ac⟩) b).mpr ⟨c,ac,bc⟩

theorem FixedRowsOn.protected
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    {learners : Set V} {code : Code V} (rows : FixedRowsOn T κ B learners code)
    {M : Model (signature V) P} (valid : Environment B T κ 0 M)
    (p : P) {a b : V} (member : a ∈ learners) :
    κ p M.history.val a b ↔ code.Related a b :=
  rows M valid p a (Or.inl member) b

theorem FixedRowsOn.right
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    {learners : Set V} {code : Code V} (rows : FixedRowsOn T κ B learners code)
    {M : Model (signature V) P} (valid : Environment B T κ 0 M)
    (p : P) {a b : V} (scope : b ∈ learners ∨ ∃ c, code.key b = some c) :
    κ p M.history.val a b ↔ code.Related a b := by
  constructor
  · intro edge
    have semantic : Correlated M (symbols 0).correlationSymb (finalWorld M p) a b := by
      change corrOf (symbols 0).toBase M p M.history.val a b
      rwa [valid.2.2]
    have reverse := valid.1.1.correlationSymm (w := finalWorld M p)
      (PreHistory.happensBeforeEq_refl _) semantic
    change corrOf (symbols 0).toBase M p M.history.val b a at reverse
    rw [valid.2.2] at reverse
    exact code.related_symm ((rows M valid p b scope a).mp reverse)
  · exact rows.sound M valid p a b

theorem FixedRowsOn.safe_change_learner
    {T : Topology (signature V) P} {κ : Correlation (signature V) P} {B : V → Nat}
    {learners : Set V} {code : Code V} (rows : FixedRowsOn T κ B learners code)
    {F H : History P (signature V).EventType} {a b v : V}
    (related : code.Related a b) (safe : Safe F H T κ B a v) : Safe F H T κ B b v := by
  intro d hd c u label
  dsimp only
  intro valid edge
  apply safe d hd c u label valid
  intro p
  change corrOf (symbols 0).toBase (PaddedEcho.run T κ ∅ (unionHist H (coneHist F d hd))) p
    (unionHist H (coneHist F d hd)).val a c
  rw [PaddedEcho.run_corr]
  apply rows.sound _ valid p a c
  apply code.related_trans related
  obtain ⟨k,_,bk⟩ := related
  apply (rows _ valid p b (Or.inr ⟨k,bk⟩) c).mp
  have old := edge p
  change corrOf (symbols 0).toBase (PaddedEcho.run T κ ∅ (unionHist H (coneHist F d hd))) p
    (unionHist H (coneHist F d hd)).val b c at old
  simp only [PaddedEcho.run_corr] at old; exact old

theorem fixedRowsOn_of_protected_zero [DecidableEq P] [DecidableEq V]
    (T : Topology (signature V) P) (table : ExposureProfileEnvironment.Table P V)
    (B : V → Nat)
    (admitted : ∃ M, Environment B T (ExposureProfileEnvironment.fromTable table) 0 M)
    (observer : P) (values : List V) (allV : ∀ v, v ∈ values)
    (learners : List V) (defaultValue : V)
    (stable : LocalEnvStable T (ExposureProfileEnvironment.fromTable table) B)
    (zero : ∀ a ∈ learners, B a = 0) :
    FixedRowsOn T (ExposureProfileEnvironment.fromTable table) B (fun a => a ∈ learners)
      (ProtectedZeroBudgetRows.code T table B admitted observer values allV learners defaultValue) :=
  ProtectedZeroBudgetRows.fixed_protected_or_active T table B admitted observer
    values allV learners defaultValue stable zero

/-- info: 'ModalDistribution.LowerBound.SeedClass.fixedRowsOn_of_protected_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedRowsOn_of_protected_zero

end ModalDistribution.LowerBound.SeedClass
