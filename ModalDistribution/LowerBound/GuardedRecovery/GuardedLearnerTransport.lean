import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerFastRules
import ModalDistribution.LowerBound.ExposureCorrelation.FiniteExposureRowCode

/-! # Finite row codes and exact transport to the original fast rules

`Config.ofExposure` uses the full original rows of a finite protected learner
list, without assuming that the payload type is finite. When a finite seed
history and its old global code are supplied, the rules restricted to a finite
row list have exactly the old guards and labels. The sole additional
condition is that emitted recovery rows belong to that list.
-/

namespace ModalDistribution.LowerBound.GuardedLearner

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open scoped PreHistory

variable {P V : Type} [Nonempty P]

/-- Recovery may use exactly the rows of the finite exposure code. -/
noncomputable def Config.ofExposure [DecidableEq P]
    (seed : SeedFamily P V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (learners : List V) (tag ceiling : Nat)
    (guarded : History P (signature V).EventType → V → V → Prop) (fast : Bool) : Config P V where
  seed := seed
  topology := T
  correlation := κ
  budget := B
  learners := fun a => a ∈ learners
  rows := fun C => C ∈ (FiniteExposureRows.exposureCode κ participants learners).rows
  index := (FiniteExposureRows.exposureCode κ participants learners).index
  injective := (FiniteExposureRows.exposureCode κ participants learners).injective
  tag := tag
  ceiling := ceiling
  guarded := guarded
  fast := fast

/-- Every learner's current row is a supported row. -/
def Config.RowsCover (cfg : Config P V) : Prop :=
  ∀ p (H : History P (signature V).EventType) a, a ∈ cfg.learners →
    cfg.correlation p H.val a ∈ cfg.rows

theorem Config.ofExposure_rows [DecidableEq P]
    (seed : SeedFamily P V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (tag ceiling : Nat)
    (guarded : History P (signature V).EventType → V → V → Prop) (fast : Bool)
    (exposure : ExposureBased κ) :
    (Config.ofExposure seed T κ B participants learners tag ceiling guarded fast).RowsCover := by
  intro p H a member
  exact FiniteExposureRows.exposureCode_supported κ exposure participants allP learners H p member

end ModalDistribution.LowerBound.GuardedLearner

namespace ModalDistribution.LowerBound.GuardedLearnerFast

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature)
open scoped PreHistory

variable {P V : Type} [Nonempty P]

/-- The original rules with recovery restricted to a finite row list. -/
def Config.restrict (cfg : Config P V) (rows : List (Set V)) : GuardedLearner.Config P V where
  seed := SeedFamily.ofHistory cfg.seed
  topology := cfg.topology
  correlation := cfg.correlation
  budget := cfg.budget
  learners := cfg.learners
  rows := fun C => C ∈ rows
  index := cfg.classCode.index
  injective := fun _ same => cfg.classCode.injective same
  tag := cfg.tag
  ceiling := cfg.ceiling
  guarded := cfg.guarded
  fast := true

/-- Restricting rows changes no permission. -/
theorem restrict_permitted (cfg : Config P V) (rows : List (Set V)) (p : P)
    (H : History P (signature V).EventType) (act : GuardedLearner.Action V cfg.ceiling) :
    GuardedLearner.Permitted (cfg.restrict rows) p H act ↔
      GuardedLearner.Permitted (cfg.core true) p H act := by
  cases act <;> rfl

/-- The row condition refers only to nonseed tuples. Exact seed tuples retain
their original unconditional permission. -/
def RowLabels (cfg : Config P V) (rows : List (Set V))
    (H : History P (signature V).EventType) : Prop :=
  ∀ w ∈ H.val, w ∉ cfg.seed.val → ∀ act : Action V cfg.ceiling,
    w.event = .some (act.atom cfg.classCode cfg.tag) → act.core.Qualified (fun C => C ∈ rows)

theorem rules_restrict_iff (cfg : Config P V) (rows : List (Set V))
    (H : History P (signature V).EventType) :
    GuardedLearner.Rules (cfg.restrict rows) H ↔ Rules cfg H ∧ RowLabels cfg rows H := by
  constructor
  · intro rules
    refine ⟨?_,?_⟩
    · intro w member E label
      cases rules w member E label with
      | seed old => exact .seed old
      | proposal v proposal => exact .proposal v proposal
      | late act event past nonempty _ permission =>
        refine .late (Action.ofCore act) ?_ past nonempty
          (by simpa [Permitted] using (restrict_permitted cfg rows _ _ act).mp permission)
        rw [← Action.core_atom,Action.core_ofCore]
        exact event
    · intro w member outside act label
      rw [← Action.core_atom] at label
      rcases GuardedLearner.permitted_or_seed (cfg.restrict rows) rules member label with seed | permission
      · exact (outside seed).elim
      · exact permission.1
  · rintro ⟨rules,labels⟩ w member E label
    cases rules w member E label with
    | seed old => exact .seed old
    | proposal v proposal => exact .proposal v proposal
    | late act event past nonempty permission =>
      by_cases seed : w ∈ cfg.seed.val
      · exact .seed seed
      · exact .late act.core ((act.core_atom cfg.classCode cfg.tag).symm ▸ event) past nonempty
          (labels w member seed act event) ((restrict_permitted cfg rows _ _ act.core).mpr permission)

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerFast.rules_restrict_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rules_restrict_iff

end ModalDistribution.LowerBound.GuardedLearnerFast
