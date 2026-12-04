import ModalDistribution.LowerBound.GuardedLearnerFamilyRules

/-! # Exact local-rule transport to the existing finite compiler

When a finite seed history and its old global code are supplied, the new
family rules have exactly the old guards and labels. The sole additional
condition is that emitted recovery rows belong to the selected finite list.
This file does not infer completion for a restriction of an old protocol.
-/

namespace ModalDistribution.LowerBound.GuardedLearnerFamily

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open scoped PreHistory

variable {P V : Type} [Nonempty P]

def Config.ofFast (cfg : GuardedLearnerFast.Config P V) (rows : List (Set V)) : Config P V where
  seed := SeedFamily.ofHistory cfg.seed
  topology := cfg.topology
  correlation := cfg.correlation
  budget := cfg.budget
  learners := cfg.learners
  classCode := FiniteExposureRows.Code.ofConcrete rows cfg.classCode
  tag := cfg.tag
  ceiling := cfg.ceiling
  guarded := cfg.guarded

/-- A configuration using the full original rows of the finite protected
learner list. This construction does not assume that the payload type is finite. -/
noncomputable def Config.ofExposure [DecidableEq P]
    (seed : SeedFamily P V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (learners : List V) (tag ceiling : Nat)
    (guarded : History P (signature V).EventType → V → V → Prop) : Config P V where
  seed := seed
  topology := T
  correlation := κ
  budget := B
  learners := fun a => a ∈ learners
  classCode := FiniteExposureRows.exposureCode κ participants learners
  tag := tag
  ceiling := ceiling
  guarded := guarded

def Config.RowsCover (cfg : Config P V) : Prop :=
  ∀ p (H : History P (signature V).EventType) a, a ∈ cfg.learners →
    cfg.correlation p H.val a ∈ cfg.classCode.rows

theorem Config.ofExposure_rows [DecidableEq P]
    (seed : SeedFamily P V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (tag ceiling : Nat)
    (guarded : History P (signature V).EventType → V → V → Prop)
    (exposure : ExposureBased κ) :
    (Config.ofExposure seed T κ B participants learners tag ceiling guarded).RowsCover := by
  intro p H a member
  exact FiniteExposureRows.exposureCode_supported κ exposure participants allP learners H p member

theorem permitted_ofFast_iff (cfg : GuardedLearnerFast.Config P V) (rows : List (Set V))
    (p : P) (H : History P (signature V).EventType) (act : Action V cfg.ceiling) :
    Permitted (Config.ofFast cfg rows) p H act ↔ GuardedLearnerFast.Permitted cfg p H act.toFast := by
  cases act <;>
    simp only [Permitted,GuardedLearnerFast.Permitted,Action.toFast,Config.ofFast,
      Config.rank,GuardedLearnerFast.Config.rank,EchoCert,GuardedLearnerFast.EchoCert,
      EchoLabel,GuardedLearnerFast.EchoLabel,echoAtom,GuardedLearnerFast.echoAtom,
      Input,GuardedLearnerFast.Input,VotePermission,GuardedLearnerFast.VotePermission,
      Handoff,GuardedLearnerFast.Handoff,Reported,GuardedLearnerFast.Reported,
      Support,GuardedLearnerFast.Support,EchoRoot,GuardedLearnerFast.EchoRoot,
      Action.atom,GuardedLearnerFast.Action.atom,FiniteExposureRows.Code.ofConcrete,
      SeedFamilySafety.ofHistory_iff]
  all_goals rfl

theorem step_toFast (cfg : GuardedLearnerFast.Config P V) (rows : List (Set V))
    {w : World P (signature V).EventType} (step : Step (Config.ofFast cfg rows) w) :
    GuardedLearnerFast.Step cfg w := by
  cases step with
  | seed member => exact .seed member
  | proposal v label => exact .proposal v label
  | late act label past nonempty _ permission =>
    exact .late act.toFast (by simpa [Config.ofFast] using label) past nonempty
      ((permitted_ofFast_iff cfg rows w.place ⟨w.time,past⟩ act).mp permission)

theorem rules_toFast (cfg : GuardedLearnerFast.Config P V) (rows : List (Set V))
    {H : History P (signature V).EventType} (rules : Rules (Config.ofFast cfg rows) H) :
    GuardedLearnerFast.Rules cfg H := fun w member E label => step_toFast cfg rows (rules w member E label)

/-- The row condition refers only to nonseed tuples. Exact seed tuples retain
their original unconditional permission. -/
def RowLabels (cfg : GuardedLearnerFast.Config P V) (rows : List (Set V))
    (H : History P (signature V).EventType) : Prop :=
  ∀ w ∈ H.val, w ∉ cfg.seed.val → ∀ act : GuardedLearnerFast.Action V cfg.ceiling,
    w.event = .some (act.atom cfg.classCode cfg.tag) →
      Qualified (FiniteExposureRows.Code.ofConcrete rows cfg.classCode) (Action.ofFast act)

theorem rules_ofFast_iff (cfg : GuardedLearnerFast.Config P V) (rows : List (Set V))
    (H : History P (signature V).EventType) :
    Rules (Config.ofFast cfg rows) H ↔ GuardedLearnerFast.Rules cfg H ∧ RowLabels cfg rows H := by
  constructor
  · intro rules
    refine ⟨rules_toFast cfg rows rules,?_⟩
    intro w member outside act label
    have same : w.event = .some
        ((Action.ofFast act).atom (Config.ofFast cfg rows).classCode (Config.ofFast cfg rows).tag) := by
      simpa [Config.ofFast] using label
    rcases permitted_or_seed (Config.ofFast cfg rows) rules member same with seed | permission
    · exact (outside seed).elim
    · exact permission.1
  · rintro ⟨rules,labels⟩ w member E label
    cases rules w member E label with
    | seed old => exact .seed old
    | proposal v proposal => exact .proposal v proposal
    | late act event past nonempty permission =>
      by_cases seed : w ∈ cfg.seed.val
      · exact .seed seed
      · exact .late (Action.ofFast act) (by simpa [Config.ofFast] using event) past nonempty
          (labels w member seed act event)
          ((permitted_ofFast_iff cfg rows w.place ⟨w.time,past⟩ (Action.ofFast act)).mpr
            (by simpa using permission))

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerFamily.rules_ofFast_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rules_ofFast_iff

end ModalDistribution.LowerBound.GuardedLearnerFamily
