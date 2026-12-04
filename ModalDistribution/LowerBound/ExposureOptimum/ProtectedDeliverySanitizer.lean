import ModalDistribution.LowerBound.ExposureOptimum.ProtectedDeliverySwap
import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerFastProtocol

/-! # Same-depth sanitization of compiled protocols

The retained learner set may be any subset of the source protected set.
The output retains the original exposure environment, ordinary and hiding
completion, and the original live theory. Every proper slow delivery in an
output execution names a retained learner. Honest single-proposal target
depths of retained learners are unchanged.
-/

namespace ModalDistribution.LowerBound.ProtectedDeliverySanitizer

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open SelectiveEventAutomorphism
open ProtectedDeliverySwap
open TopologyDepth.Synthesis (Target Within)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

def protocol (keep : V → Bool) (tag : Nat)
    (Proto : Protocol (signature V) P (symbols 0).toBase) :
    Protocol (signature V) P (symbols 0).toBase :=
  SelectiveEventProtocolTransport.protocol (iso keep tag) Proto

theorem correct_restrict (Proto : Protocol (signature V) P (symbols 0).toBase)
    {source retained : Set V} (included : ∀ a ∈ retained, a ∈ source)
    (correct : HBB4.Local.CorrectOn Proto source) : HBB4.Local.CorrectOn Proto retained :=
  ⟨correct.1,
    fun M execution valid fair a v member =>
      correct.2.1 M execution valid fair a v (included a member),
    fun M execution valid fair a b v member =>
      correct.2.2 M execution valid fair a b v (included b member)⟩

theorem contracts (keep : V → Bool) (tag : Nat)
    (Proto : Protocol (signature V) P (symbols 0).toBase)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (source : Set V) (included : ∀ a, keep a = true → a ∈ source)
    (absent : NoVote Proto tag) (correct : HBB4.Local.CorrectOn Proto source)
    (hidden : Proto.HidingCompletion) (environment : Proto.env = Environment B T κ 0)
    (network : ∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb)
    {cap : Nat}
    (targets : ∀ x : Target T, keep x.learner = true →
      ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within cap x M) :
    let New := protocol keep tag Proto
    HBB4.Local.CorrectOn New (fun a => keep a = true) ∧
      New.HidingCompletion ∧ New.env = Environment B T κ 0 ∧
      (∀ M, New.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      (∀ x : Target T, keep x.learner = true →
        ∃ M ∈ New.executions, New.env M ∧ New.fair M ∧ Within cap x M) ∧
      (∀ M ∈ New.executions, ∀ w ∈ M.history.val, ∀ a v,
        w.event = .some ⟨.deliverSlow,[a,v]⟩ → keep a = true) := by
  refine ⟨ProtectedDeliverySwap.correctOn keep tag Proto absent
    (correct_restrict Proto included correct),
    SelectiveEventProtocolTransport.hiding_completion (iso keep tag) Proto hidden,
    SelectiveEventProtocolTransport.environment_eq (iso keep tag) Proto T κ B exposure stable environment,
    SelectiveEventProtocolTransport.network (iso keep tag) Proto network,?_,?_⟩
  · intro x retained
    obtain ⟨M,execution,valid,fair,good⟩ := targets x retained
    refine ⟨model (iso keep tag).toBaseIso M,?_,?_,?_,
      SelectiveEventProtocolTransport.within (iso keep tag) x M retained good⟩
    · change inverseModel (iso keep tag).toBaseIso (model (iso keep tag).toBaseIso M) ∈ Proto.executions
      rwa [inverse_model]
    · change Proto.env (inverseModel (iso keep tag).toBaseIso (model (iso keep tag).toBaseIso M))
      rwa [inverse_model]
    · change Proto.fair (inverseModel (iso keep tag).toBaseIso (model (iso keep tag).toBaseIso M))
      rwa [inverse_model]
  · intro M execution w member a v label
    exact transformed_slow_protected keep tag Proto absent execution member label

/-- The concrete guarded compiler discharges the unused-label premise.
Its seed target witnesses can be restricted to an arbitrary retained set. -/
theorem compiled [DecidableEq P] {cfg : GuardedLearnerFast.Config P V}
    {A : History P (signature V).EventType} {participants : List P} {learners : List V}
    (assumptions : GuardedLearnerFast.Assumptions cfg A participants learners)
    (early : SeedClass.OriginalSeedAgreement cfg.seed cfg.topology cfg.correlation cfg.budget)
    (nonempty : ∃ M, Environment cfg.budget cfg.topology cfg.correlation 0 M)
    (keep : V → Bool) (included : ∀ a, keep a = true → a ∈ cfg.learners)
    {cap : Nat} (targets : ∀ x : Target cfg.topology, keep x.learner = true →
      SeedReady.SeedTarget cfg.seed cap x) :
    let New := protocol keep (cfg.ceiling+2) (GuardedLearnerFast.protocol assumptions)
    HBB4.Local.CorrectOn New (fun a => keep a = true) ∧
      New.HidingCompletion ∧ New.env = Environment cfg.budget cfg.topology cfg.correlation 0 ∧
      (∀ M, New.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      (∀ x : Target cfg.topology, keep x.learner = true →
        ∃ M ∈ New.executions, New.env M ∧ New.fair M ∧ Within cap x M) ∧
      (∀ M ∈ New.executions, ∀ w ∈ M.history.val, ∀ a v,
        w.event = .some ⟨.deliverSlow,[a,v]⟩ → keep a = true) := by
  exact contracts keep (cfg.ceiling+2) (GuardedLearnerFast.protocol assumptions)
    cfg.topology cfg.correlation cfg.budget assumptions.exposure assumptions.stable cfg.learners included
    (compiler_noVote assumptions) (GuardedLearnerFast.protocol_correct assumptions early)
    (GuardedLearnerFast.protocol_hiding assumptions) rfl (fun _ fair => fair.1)
    (fun x retained => GuardedLearnerFast.seed_target_attained assumptions nonempty (targets x retained))

/-- info: 'ModalDistribution.LowerBound.ProtectedDeliverySanitizer.compiled'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled

end ModalDistribution.LowerBound.ProtectedDeliverySanitizer
