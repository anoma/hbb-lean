import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerState
import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerFastRules
import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationChecks

/-! # Checked guard laws for the concrete ranked recovery layer

The continuation kernel supplies each field of this interface. No monotone
transfer of pointwise seed safety across a changing correlation row is assumed.
Cross-learner transfer goes through the canonical live normalization.
-/

namespace ModalDistribution.LowerBound.GuardedLearner

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open FiniteFrontierExtension FiniteContinuationReachability SeedFamilySafety
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

structure GuardLaws (cfg : Config P V) (A : Hist P V) (live : List P) : Prop where
  safe : ∀ H a v, cfg.guarded H a v →
    Safe cfg.seed H cfg.topology cfg.correlation cfg.budget a v
  extend : ∀ H J a v, cfg.guarded H a v → InitialAnchors A H J →
    Environment cfg.budget cfg.topology cfg.correlation 0
      (PaddedEcho.run cfg.topology cfg.correlation ∅ J) → cfg.guarded J a v
  normalize : ∀ H a v, cfg.guarded H a v → (∃ w, w ∈ H.val) →
    cfg.guarded (normalized A H live) a v
  cross : ∀ H a b v, cfg.guarded H a v → (∃ w, w ∈ H.val) →
    (∀ p ∈ live, isSequential p H.val) → b ∈ cfg.learners →
    (∀ p, cfg.correlation p H.val a b) →
    (∃ Q ∈ (cfg.topology b).quorums, ∀ p ∈ Q, p ∈ live) →
    cfg.guarded (normalized A H live) b v
  cascade : ∀ H, InitialAnchors A emptyHist H → (∃ w, w ∈ H.val) →
    ∀ d (hd : cfg.seed.member d) a v, d.event = .some ⟨.deliverSlow,[a,v]⟩ →
    ∀ b, b ∈ cfg.learners →
    Environment cfg.budget cfg.topology cfg.correlation 0
      (PaddedEcho.run cfg.topology cfg.correlation ∅ (unionHist H (cfg.seed.cone d hd))) →
    (∀ p ∈ live, isSequential p (unionHist H (cfg.seed.cone d hd)).val) →
    (∀ w ∈ (cfg.seed.cone d hd).val, w.place ∈ live → w ∈ H.val) →
    (∀ p, cfg.correlation p (unionHist H (cfg.seed.cone d hd)).val a b) →
    (∃ Q ∈ (cfg.topology b).quorums, ∀ p ∈ Q, p ∈ live) →
    cfg.guarded (normalized A H live) b v
  happy : ∀ H, InitialAnchors A emptyHist H → (∃ w, w ∈ H.val) →
    ∀ b, b ∈ cfg.learners → ∀ v,
    Environment cfg.budget cfg.topology cfg.correlation 0
      (PaddedEcho.run cfg.topology cfg.correlation ∅ H) →
    (∀ p ∈ live, isSequential p H.val) →
    (∃ Q ∈ (cfg.topology b).quorums, ∀ p ∈ Q, p ∈ live) →
    (∀ w ∈ H.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → u = v) →
    cfg.guarded (normalized A H live) b v

theorem GuardLaws.cross_safe {cfg : Config P V} {A : Hist P V} {live : List P}
    (laws : GuardLaws cfg A live) {K G : Hist P V} {a b v : V}
    (guarded : cfg.guarded K a v) (extension : InitialAnchors A K G)
    (valid : Environment cfg.budget cfg.topology cfg.correlation 0
      (PaddedEcho.run cfg.topology cfg.correlation ∅ G))
    (nonempty : ∃ w, w ∈ G.val) (sequential : ∀ p ∈ live, isSequential p G.val)
    (member : b ∈ cfg.learners) (edge : ∀ p, cfg.correlation p G.val a b)
    (quorum : ∃ Q ∈ (cfg.topology b).quorums, ∀ p ∈ Q, p ∈ live) :
    Safe cfg.seed (normalized A G live) cfg.topology cfg.correlation cfg.budget b v :=
  laws.safe _ b v (laws.cross G a b v (laws.extend K G a v guarded extension valid)
    nonempty sequential member edge quorum)

/-- A guarded prior vote/echo must match a seed decision that forces the
normalized live target. The guard's source and the target may split in the
retained global history; only their local visible correlation is used. -/
theorem GuardLaws.cross_seed_agreement {cfg : Config P V} {A : Hist P V} {live : List P}
    (laws : GuardLaws cfg A live)
    (exposure : ExposureBased cfg.correlation) (stable : LocalEnvStable cfg.topology cfg.correlation cfg.budget)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    {K G J : Hist P V} {a b c u v : V}
    (guarded : cfg.guarded K a u) (extension : InitialAnchors A K G)
    (validG : Environment cfg.budget cfg.topology cfg.correlation 0
      (PaddedEcho.run cfg.topology cfg.correlation ∅ G))
    (nonempty : ∃ w, w ∈ G.val) (sequential : ∀ p ∈ live, isSequential p G.val)
    (member : b ∈ cfg.learners) (edgeG : ∀ p, cfg.correlation p G.val a b)
    (quorum : ∃ Q ∈ (cfg.topology b).quorums, ∀ p ∈ Q, p ∈ live)
    (sub : (normalized A G live).val ⊆ J.val)
    (validJ : Environment cfg.budget cfg.topology cfg.correlation 0
      (PaddedEcho.run cfg.topology cfg.correlation ∅ J))
    (edgeJ : ∀ p, cfg.correlation p J.val b c)
    {d : World P (signature V).EventType} (seed : cfg.seed.member d) (present : d ∈ J.val)
    (label : d.event = .some ⟨.deliverSlow,[c,v]⟩) : u = v :=
  safe_agrees_with_seed exposure stable participants allP sub validJ
    (laws.cross_safe guarded extension validG nonempty sequential member edgeG quorum)
    edgeJ seed present label

section Finite

variable [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

/-- The finite kernel and its finite initial checks discharge every guard
law required by the dynamic recovery compiler, in the original environment. -/
theorem guardLaws_of_checks (cfg : GuardedLearnerFast.Config P V) (fast : Bool) (A : Hist P V)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : ExposureProfileEnvironment.QuorumBasis cfg.topology bases)
    (table : ExposureProfileEnvironment.Table P V)
    (correlation : cfg.correlation = ExposureProfileEnvironment.fromTable table)
    (protectedLearners : ∀ b, b ∈ cfg.learners ↔ b ∈ learners)
    (guarded : ∀ H a v, cfg.guarded H a v ↔
      FiniteContinuationGuard.Guard participants values learners bases table cfg.budget A cfg.seed H a v)
    (stable : LocalEnvStable cfg.topology cfg.correlation cfg.budget)
    (within : cfg.seed.val ⊆ A.val)
    (checks : FiniteContinuationChecks.Checks cfg.topology table cfg.budget
      participants values learners bases A cfg.seed)
    (live : List P) (listed : live ∈ ExposureSeedFiniteTest.liveLists participants) :
    GuardLaws (cfg.core fast) A live := by
  have stable' : LocalEnvStable cfg.topology (ExposureProfileEnvironment.fromTable table) cfg.budget := by
    simpa only [correlation] using stable
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro H a v good
    have safe := ((guarded H a v).mp good).safe cfg.topology allP allV basis stable' within
    exact (ofHistory_iff ..).mpr (by simpa only [correlation] using safe)
  · intro H J a v good extension valid
    apply (guarded J a v).mpr
    exact ((guarded H a v).mp good).extend cfg.topology allP allV basis stable' extension
      (by simpa only [correlation] using valid)
  · intro H a v good nonempty
    exact (guarded _ a v).mpr (((guarded H a v).mp good).normalize allP nonempty live listed)
  · intro H a b v good nonempty sequential member edge quorum
    apply (guarded _ b v).mpr
    exact ((guarded H a v).mp good).cross cfg.topology allP basis nonempty live listed sequential
      ((protectedLearners b).mp member) (by simpa only [correlation] using edge) quorum
  · intro H initial nonempty d hd a v label b member valid sequential visible edge quorum
    apply (guarded _ b v).mpr
    rw [SeedFamily.cone_eq _ hd cfg.seed hd] at valid sequential visible edge
    exact checks.cascade_of_history allP stable' within initial nonempty live listed hd label
      ((protectedLearners b).mp member) (by simpa only [correlation] using valid) sequential visible
      (by simpa only [correlation] using edge) quorum
  · intro H initial nonempty b member v valid sequential quorum unique
    apply (guarded _ b v).mpr
    exact checks.happy_of_history allP stable' initial nonempty live listed
      ((protectedLearners b).mp member) (by simpa only [correlation] using valid) sequential quorum unique

end Finite

/-- info: 'ModalDistribution.LowerBound.GuardedLearner.guardLaws_of_checks'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardLaws_of_checks

end ModalDistribution.LowerBound.GuardedLearner
