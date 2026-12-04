import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerRecoveryProtocol
import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerFastCompiler

/-! # Finite-input compiler for changing exposure rows

The normalized seed, finite exposure table, quorum basis, and learner budgets
determine every local rule. All guard laws are discharged by the terminating
finite kernel checks. The original environment and exact seed latency remain
unchanged. Seed normalization and its freshness consequences are those of
`GuardedLearnerFast.Compiler`.
-/

namespace ModalDistribution.LowerBound.GuardedLearnerRecovery.Compiler

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable rankCeiling rank_le_ceiling)
open ExposureProfileEnvironment (Table QuorumBasis fromTable table_exposure)
open InitialContinuationAnchors (anchors)
open ChangingExposureParameters (Parameters)
open TopologyDepth.Synthesis (Target Within)
open GuardedLearner (Hist)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

abbrev NormalizedSeed (F : Hist P V) : Prop := GuardedLearnerFast.Compiler.NormalizedSeed F

variable [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

/-- The set code is specified extensionally here; its finite-table evaluator
is used by the executable local permission checker. -/
noncomputable def config (F : Hist P V) (T : Topology (signature V) P)
    (participants : List P) (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) : Config P V where
  seed := F
  topology := T
  correlation := fromTable table
  budget := B
  learners := fun a => a ∈ learners
  classCode := HBB4.FrozenRecovery.Concrete.finiteCode values allV
  tag := SeedReady.freshTag F
  ceiling := rankCeiling B learners
  guarded := FiniteContinuationGuard.Guard participants values learners bases table B
    (anchors participants values F) F

theorem assumptions (F : Hist P V) (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (normal : NormalizedSeed F) (parameters : Parameters T table B participants values learners bases F) :
    Assumptions (config F T participants values allV learners bases table B)
      (anchors participants values F) participants learners := by
  let cfg := config F T participants values allV learners bases table B
  refine ⟨allP,fun _ => Iff.rfl,
    (fresh_iff _).mpr
      (GuardedLearnerFast.Compiler.config_fresh F T participants values allV learners bases table B normal false),
    fun a member => rank_le_ceiling member,table_exposure table,stable,?_,?_,parameters.1⟩
  · exact ⟨InitialContinuationAnchors.seed_subset participants values F,
      InitialContinuationAnchors.null_initial participants allP values F,
      InitialContinuationAnchors.proposal_initial participants allP values allV F⟩
  · intro live listed
    exact GuardedLearner.guardLaws_of_checks cfg.toFast false (anchors participants values F)
      participants allP values allV
      learners bases basis table rfl (fun _ => Iff.rfl) (fun _ _ _ => Iff.rfl) stable
      (InitialContinuationAnchors.seed_subset participants values F) parameters.2.2 live listed

noncomputable def protocol (F : Hist P V) (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (normal : NormalizedSeed F) (parameters : Parameters T table B participants values learners bases F) :
    Protocol (signature V) P (symbols 0).toBase :=
  GuardedLearnerRecovery.protocol
    (assumptions F T participants allP values allV learners bases basis table B stable normal parameters)

theorem compiled (F : Hist P V) (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (normal : NormalizedSeed F) (parameters : Parameters T table B participants values learners bases F)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    {cap : Nat} (targets : ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget F cap x) :
    let Proto := protocol F T participants allP values allV learners bases basis table B stable normal parameters
    HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧ Proto.HidingCompletion ∧
      Proto.env = Environment B T (fromTable table) 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ x : Target T, x.learner ∈ learners →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within cap x M := by
  let h := assumptions F T participants allP values allV learners bases basis table B stable normal parameters
  exact ⟨GuardedLearnerRecovery.protocol_correct h parameters.2.1,
    GuardedLearnerRecovery.protocol_hiding h,rfl,fun _ fair => fair.1,
    fun x member => GuardedLearnerRecovery.seed_target_attained h nonempty (targets x member)⟩

omit [Nonempty P] in
theorem normalized_of_assignment
    {F : Hist P V} {seeds : List (World P (signature V).EventType)}
    {participants : List P} {values : List V} {count cap : Nat}
    (member : seeds ∈ SeedHistoryFinite.boundedAssignments participants values count cap)
    (built : SeedHistoryFinite.build seeds = some F) : NormalizedSeed F :=
  GuardedLearnerFast.Compiler.normalized_of_assignment member built

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerRecovery.Compiler.compiled'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled

end ModalDistribution.LowerBound.GuardedLearnerRecovery.Compiler
