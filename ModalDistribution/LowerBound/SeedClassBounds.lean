import ModalDistribution.LowerBound.SeedClassFixedRowsCheck
import ModalDistribution.LowerBound.TopologyDepthZero

/-! # Depth four suffices whenever admitted exposure rows are fixed

All possible pasts of an admitted history are admitted by exposure stability.
Their rows therefore equal the fixed class relation, so realized correlation
depth is zero. The original environment is exactly its zero-budget version
with the same correlation program. No additional profiles are admitted.
-/

namespace ModalDistribution.LowerBound.SeedClass

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased tick_of_exposure)
open TopologyDepth.Synthesis (Realizable Within)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

theorem possible_row_eq {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {code : Code V}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (rows : FixedRows T κ B code) {M : Model (signature V) P}
    (valid : Environment B T κ 0 M) {w : World P (signature V).EventType}
    (possible : w.time ⪯ M.history.val) (a : V) :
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
  exact propext (rows _ admitted w.place a b)

theorem realized_depth_zero {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {code : Code V}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (rows : FixedRows T κ B code) {M : Model (signature V) P}
    (valid : Environment B T κ 0 M) (a : V) :
    maxDepth M (Correlated M (symbols 0).correlationSymb) a = 0 := by
  by_cases zero : maxDepth M (Correlated M (symbols 0).correlationSymb) a = 0
  · exact zero
  · have positive : 0 < maxDepth M (Correlated M (symbols 0).correlationSymb) a := by omega
    obtain ⟨worlds,possible,_,different⟩ := maxDepth_attained M
      (Correlated M (symbols 0).correlationSymb) a
    have left := possible_row_eq exposure stable rows valid (possible ⟨0,by omega⟩) a
    have right := possible_row_eq exposure stable rows valid (possible ⟨1,by omega⟩) a
    exact (different ⟨0,by omega⟩ ⟨1,by omega⟩ (by show 0 < 1; omega)
      (left.trans right.symm)).elim

/-- The correlation function is identical on both sides. Only its advertised
budget changes, and fixed admitted rows prove that this changes no model. -/
theorem environment_eq_zero {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {code : Code V}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (rows : FixedRows T κ B code) :
    Environment B T κ 0 = TopologyDepth.Synthesis.Zero.Environment T κ := by
  funext M
  apply propext
  constructor
  · intro valid
    refine ⟨HBB4.env_of_budget (symbols 0) (B := 0) (fun _ => Nat.le_refl _) M
      valid.1.1.correlationSeq
      ⟨valid.1.1.correlationSymm,valid.1.1.correlationTrans,valid.1.1.correlationPast,valid.1.2⟩
      (fun a => Nat.le_of_eq (realized_depth_zero exposure stable rows valid a)),valid.2⟩
  · intro valid
    refine ⟨HBB4.env_of_budget {symbols 0 with depthBound := B} (B := 0)
      (fun a => Nat.zero_le (B a)) M valid.1.1.correlationSeq
      ⟨valid.1.1.correlationSymm,valid.1.1.correlationTrans,valid.1.1.correlationPast,valid.1.2⟩
      (fun a => valid.1.1.depthBound_dominates a),valid.2⟩

theorem zero_envStable {T : Topology (signature V) P}
    {κ : Correlation (signature V) P} {B : V → Nat} {code : Code V}
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (rows : FixedRows T κ B code) : HBB4.Local.Hiding.EnvStable T κ 0 := by
  intro M env topology correlation Live H _ keep
  have equal := environment_eq_zero exposure stable rows
  have source : Environment B T κ 0 M :=
    (Iff.of_eq (congrFun equal M)).mpr ⟨env,topology,correlation⟩
  have target := ExposureProfileEnvironment.environment_of_sequential_mono exposure stable source
    (N := HBB4.Local.Hiding.model T κ Live H) rfl
    (HBB4.Local.Hiding.model_correlation T κ 0 Live H) keep
  exact ((Iff.of_eq (congrFun equal _)).mp target).1

theorem upper_four (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (B : V → Nat) (code : Code V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (rows : FixedRows T κ B code)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (nonempty : ∃ M, Environment B T κ 0 M) :
    Realizable (Environment B T κ 0) (Within (T := T) 4) := by
  rw [environment_eq_zero exposure stable rows] at nonempty ⊢
  exact TopologyDepth.Synthesis.Zero.upper T κ (zero_envStable exposure stable rows)
    (tick_of_exposure exposure) participants allP values allV nonempty

/-- info: 'ModalDistribution.LowerBound.SeedClass.environment_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms environment_eq_zero

/-- info: 'ModalDistribution.LowerBound.SeedClass.upper_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upper_four

end ModalDistribution.LowerBound.SeedClass
