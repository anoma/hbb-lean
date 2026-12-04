import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerFastProtocol
import ModalDistribution.LowerBound.ExposureOptimum.ChangingExposureParameters
import ModalDistribution.LowerBound.ExposureOptimum.ChangingExposureOptimumSearch
import ModalDistribution.LowerBound.Recovery.HeterogeneousRecovery

/-! # Finite-input compiler for changing exposure rows

The normalized seed, finite exposure table, quorum basis, and learner budgets
determine every local rule. All guard laws are discharged by the terminating
finite kernel checks. The original environment and exact seed latency remain
unchanged.
-/

namespace ModalDistribution.LowerBound.GuardedLearnerFast.Compiler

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

/-- Search normalization reserves all echo and two-argument vote labels for
the generated continuation layer. -/
def NormalizedSeed (F : Hist P V) : Prop :=
  ∀ w ∈ F.val, FiniteSeedLabels.Critical w.event ∨ ∃ n,
    w.event = FiniteSeedLabels.reserved n

omit [Nonempty P] in
theorem normalized_of_alphabet {F : Hist P V} {values : List V} {bound : Nat}
    (listed : ∀ w ∈ F.val, w.event ∈ FiniteSeedLabels.alphabet values bound) :
    NormalizedSeed F := by
  intro w member
  have label := listed w member
  rcases List.mem_append.mp label with critical | reserved
  · apply Or.inl
    simp only [FiniteSeedLabels.criticalLabels,List.mem_append,List.mem_singleton,
      List.mem_flatMap] at critical
    rcases critical with (label | ⟨v,_,label⟩) | ⟨a,_,v,_,label⟩ <;> rw [label] <;> trivial
  · obtain ⟨n,_,label⟩ := List.mem_map.mp reserved
    exact Or.inr ⟨n,label.symm⟩

omit [Nonempty P] in
theorem NormalizedSeed.no_echo {F : Hist P V} (normal : NormalizedSeed F)
    {w : World P (signature V).EventType} (member : w ∈ F.val) (args : List V) :
    w.event ≠ .some ⟨.echo,args⟩ := by
  intro label
  rcases normal w member with critical | ⟨n,reserved⟩
  · rw [label] at critical
    exact critical
  · cases label.symm.trans reserved

omit [Nonempty P] in
theorem NormalizedSeed.no_fast {F : Hist P V} (normal : NormalizedSeed F)
    {w : World P (signature V).EventType} (member : w ∈ F.val) (args : List V) :
    w.event ≠ .some ⟨.deliverFast,args⟩ := by
  intro label
  rcases normal w member with critical | ⟨n,reserved⟩
  · rw [label] at critical
    exact critical
  · cases label.symm.trans reserved

omit [Nonempty P] in
theorem NormalizedSeed.no_nonempty_vote {F : Hist P V} (normal : NormalizedSeed F)
    {w : World P (signature V).EventType} (member : w ∈ F.val) (n : Nat)
    (args : List V) (nonempty : args ≠ []) : w.event ≠ .some ⟨.vote n,args⟩ := by
  intro label
  rcases normal w member with critical | ⟨m,reserved⟩
  · rw [label] at critical
    exact critical
  · have same := congrArg Signature.Event.args (MaybeEvent.some.inj (label.symm.trans reserved))
    exact nonempty same

omit [Nonempty P] in
theorem fresh_vote {F : Hist P V} {w : World P (signature V).EventType}
    (member : w ∈ F.val) {n : Nat} (later : SeedReady.freshTag F ≤ n) (args : List V) :
    w.event ≠ .some ⟨.vote n,args⟩ := by
  intro label
  have bound := SeedReady.voteIndex_le (mem_toList.mpr member)
  have index : SeedReady.voteIndex w = n := by simp only [SeedReady.voteIndex,label]
  rw [index] at bound
  unfold SeedReady.freshTag at later
  omega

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

/-- The normalized seed carries no auxiliary label, whichever actions the
protocol has. -/
theorem config_fresh (F : Hist P V) (T : Topology (signature V) P)
    (participants : List P) (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (normal : NormalizedSeed F) (fast : Bool) :
    GuardedLearner.Fresh ((config F T participants values allV learners bases table B).core fast) := by
  refine ⟨?_,?_⟩
  · intro w member a v n
    exact normal.no_nonempty_vote member n [a,v] (by simp)
  · intro w member act auxiliary label
    cases act with
    | echo a v => exact normal.no_echo member [a,v] label
    | publicEcho v => exact normal.no_echo member [v] label
    | fast a v => exact auxiliary.elim
    | vote a v n => exact normal.no_nonempty_vote member n.val [a,v] (by simp) label
    | deliver a v => exact auxiliary.elim
    | trigger C a => exact normal.no_nonempty_vote member _ [a] (by simp) label
    | «seal» C => exact fresh_vote member (by dsimp only [config]; omega) [] label
    | echoR C v => exact normal.no_nonempty_vote member _ [v] (by simp) label
    | readyR C v => exact normal.no_nonempty_vote member _ [v] (by simp) label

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
    (fresh_iff _).mpr (config_fresh F T participants values allV learners bases table B normal true),
    (fun _ member a v => normal.no_fast member [a,v]),
    fun a member => rank_le_ceiling member,table_exposure table,stable,?_,?_,parameters.1⟩
  · exact ⟨InitialContinuationAnchors.seed_subset participants values F,
      InitialContinuationAnchors.null_initial participants allP values F,
      InitialContinuationAnchors.proposal_initial participants allP values allV F⟩
  · intro live listed
    exact GuardedLearner.guardLaws_of_checks cfg true (anchors participants values F) participants allP values allV
      learners bases basis table rfl (fun _ => Iff.rfl) (fun _ _ _ => Iff.rfl) stable
      (InitialContinuationAnchors.seed_subset participants values F) parameters.2.2 live listed

noncomputable def protocol (F : Hist P V) (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (normal : NormalizedSeed F) (parameters : Parameters T table B participants values learners bases F) :
    Protocol (signature V) P (symbols 0).toBase :=
  GuardedLearnerFast.protocol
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
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees Proto (fun a => a ∈ learners) ∧
      Proto.env = Environment B T (fromTable table) 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ x : Target T, x.learner ∈ learners →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within cap x M := by
  let h := assumptions F T participants allP values allV learners bases basis table B stable normal parameters
  exact ⟨GuardedLearnerFast.protocol_correct h parameters.2.1,
    GuardedLearnerFast.protocol_hiding h,GuardedLearnerFast.protocol_fastGuarantees h,rfl,fun _ fair => fair.1,
    fun x member => GuardedLearnerFast.seed_target_attained h nonempty (targets x member)⟩

omit [Nonempty P] in
theorem normalized_of_assignment
    {F : Hist P V} {seeds : List (World P (signature V).EventType)}
    {participants : List P} {values : List V} {count cap : Nat}
    (member : seeds ∈ SeedHistoryFinite.boundedAssignments participants values count cap)
    (built : SeedHistoryFinite.build seeds = some F) : NormalizedSeed F := by
  apply normalized_of_alphabet (values := values)
  intro w inside
  obtain ⟨d,listed,before⟩ := (SeedHistoryFinite.build_sound built).1 w |>.mp inside
  exact FiniteSeedSyntax.candidates_cone_labels participants _ _ cap
    (((SeedHistoryFinite.boundedAssignments_spec participants values count cap seeds).mp member).2 d listed)
    w before

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerFast.Compiler.compiled'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled

end ModalDistribution.LowerBound.GuardedLearnerFast.Compiler
