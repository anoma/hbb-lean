import ModalDistribution.LowerBound.SeedClassScopedRows
import ModalDistribution.LowerBound.ProtectedZeroBudgetBounds

/-! # Depth four for fixed protected rows

Protected rows have realized correlation depth zero at every admitted
history. Reducing only their budgets to zero preserves the exact original
environment; unrelated unprotected rows and their budgets are retained.
-/

namespace ModalDistribution.LowerBound.SeedClass.Scoped

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open SeedProtectedOptimum (RealizableOn)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

theorem possible_row_eq {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {code : Code V} {learners : Set V}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (rows : FixedRowsOn T κ B learners code) {M : Model (signature V) P}
    (valid : Environment B T κ 0 M) {w : World P (signature V).EventType}
    (possible : w.time ⪯ M.history.val) {a : V} (member : a ∈ learners) :
    correlationRow (Correlated M (symbols 0).correlationSymb) a w = code.Related a := by
  have formed : isHereditarilyTransitive w.time := by
    rcases possible with before | same
    · exact M.history.hered.desc before
    · rw [same]
      exact M.history.hered
  let H : History P (signature V).EventType := ⟨w.time,formed⟩
  have admitted := ExposureProfileEnvironment.environment_of_sequential_mono exposure stable valid
    (N := PaddedEcho.run T κ ∅ H) rfl (PaddedEcho.run_corr ..)
    (fun p seq => isSequential_of_possible possible seq)
  funext b
  change corrOf (symbols 0).toBase M w.place w.time a b = code.Related a b
  rw [valid.2.2]
  exact propext (rows.protected admitted w.place member)

theorem realized_depth_zero {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {code : Code V} {learners : Set V}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (rows : FixedRowsOn T κ B learners code) {M : Model (signature V) P}
    (valid : Environment B T κ 0 M) {a : V} (member : a ∈ learners) :
    maxDepth M (Correlated M (symbols 0).correlationSymb) a = 0 := by
  by_cases zero : maxDepth M (Correlated M (symbols 0).correlationSymb) a = 0
  · exact zero
  · have positive : 0 < maxDepth M (Correlated M (symbols 0).correlationSymb) a := by omega
    obtain ⟨worlds,possible,_,different⟩ := maxDepth_attained M
      (Correlated M (symbols 0).correlationSymb) a
    have left := possible_row_eq exposure stable rows valid (possible ⟨0,by omega⟩) member
    have right := possible_row_eq exposure stable rows valid (possible ⟨1,by omega⟩) member
    exact (different ⟨0,by omega⟩ ⟨1,by omega⟩ (by show 0 < 1; omega)
      (left.trans right.symm)).elim

variable [DecidableEq V]

def reducedBudget (learners : List V) (B : V → Nat) (a : V) : Nat :=
  if a ∈ learners then 0 else B a

theorem environment_eq_reduced {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {code : Code V} {learners : List V}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (rows : FixedRowsOn T κ B (fun a => a ∈ learners) code) :
    Environment B T κ 0 = Environment (reducedBudget learners B) T κ 0 := by
  funext M
  apply propext
  constructor
  · intro valid
    refine ⟨⟨{ depthBound_dominates := fun a => ?_,
                correlationSeq := valid.1.1.correlationSeq,
                correlationSymm := valid.1.1.correlationSymm,
                correlationTrans := valid.1.1.correlationTrans,
                correlationPast := valid.1.1.correlationPast },valid.1.2⟩,valid.2⟩
    change maxDepth M (Correlated M (symbols 0).correlationSymb) a ≤ reducedBudget learners B a
    by_cases member : a ∈ learners
    · rw [reducedBudget,if_pos member]
      exact Nat.le_of_eq (realized_depth_zero exposure stable rows valid member)
    · rw [reducedBudget,if_neg member]
      exact valid.1.1.depthBound_dominates a
  · intro valid
    refine ⟨⟨{ depthBound_dominates := fun a => ?_,
                correlationSeq := valid.1.1.correlationSeq,
                correlationSymm := valid.1.1.correlationSymm,
                correlationTrans := valid.1.1.correlationTrans,
                correlationPast := valid.1.1.correlationPast },valid.1.2⟩,valid.2⟩
    apply Nat.le_trans (valid.1.1.depthBound_dominates a)
    change reducedBudget learners B a ≤ B a
    by_cases member : a ∈ learners
    · rw [reducedBudget,if_pos member]
      exact Nat.zero_le _
    · rw [reducedBudget,if_neg member]
      exact Nat.le_refl _

theorem reduced_envStable {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {code : Code V} {learners : List V}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (rows : FixedRowsOn T κ B (fun a => a ∈ learners) code) :
    LocalEnvStable T κ (reducedBudget learners B) := by
  intro M env topology correlation Live H _ keep
  have equal := environment_eq_reduced exposure stable rows
  have source : Environment B T κ 0 M :=
    (Iff.of_eq (congrFun equal M)).mpr ⟨env,topology,correlation⟩
  have target := ExposureProfileEnvironment.environment_of_sequential_mono exposure stable source
    (N := HBB4.Local.Hiding.model T κ Live H) rfl
    (HBB4.Local.Hiding.model_correlation T κ 0 Live H) keep
  exact ((Iff.of_eq (congrFun equal _)).mp target).1

theorem upper_four (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (B : V → Nat) (code : Code V)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (rows : FixedRowsOn T κ B (fun a => a ∈ learners) code)
    (nonempty : ∃ M, Environment B T κ 0 M) :
    RealizableOn T (Environment B T κ 0) learners 4 := by
  rw [environment_eq_reduced exposure stable rows] at nonempty ⊢
  exact ProtectedZeroBudgetRows.upper_four T κ (reducedBudget learners B)
    participants allP values allV learners (reduced_envStable exposure stable rows) exposure nonempty
    (fun a member => by rw [reducedBudget,if_pos member])

/-- info: 'ModalDistribution.LowerBound.SeedClass.Scoped.environment_eq_reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms environment_eq_reduced

/-- info: 'ModalDistribution.LowerBound.SeedClass.Scoped.upper_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upper_four

end ModalDistribution.LowerBound.SeedClass.Scoped
