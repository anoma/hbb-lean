import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerRules
import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationGuard

/-! # Invariants for normalized guarded recovery completion -/

namespace ModalDistribution.LowerBound.GuardedLearner.Completion

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open FiniteFrontierExtension FiniteContinuationReachability
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

/-- The visible continuation retains the initial visible history and may
only append actions of the selected live participants. Its union with the
hidden old history preserves exactly the old sequentiality profile. -/
structure Good (cfg : Config P V)
    (A Old Start : History P (signature V).EventType) (live : List P)
    (H : History P (signature V).EventType) : Prop where
  rules : Rules cfg H
  subset : Start.val ⊆ H.val
  oldVisible : ∀ w ∈ H.val, w ∈ Old.val → w ∈ Start.val
  newOnly : ∀ w ∈ H.val, w ∉ Start.val → w.place ∈ live ∧
    ∀ v : V, w.event ≠ .some ⟨.propose,[v]⟩
  sequential : ∀ p, isSequential p (unionHist Old H).val ↔ isSequential p Old.val
  initial : InitialAnchors A emptyHist H
  early : ∀ w ∈ H.val, cfg.seed.member w → ∀ a v : V,
    w.event = .some ⟨.deliverSlow,[a,v]⟩ → w ∈ Old.val

/-- The preceding history is retained as a witness so all guarded proper
actions can be transferred before the final two null layers. -/
def NormalizedGood (cfg : Config P V)
    (A Old Start : History P (signature V).EventType) (live : List P)
    (H : History P (signature V).EventType) : Prop :=
  ∃ G, Good cfg A Old Start live G ∧ (∃ w, w ∈ G.val) ∧
    H = normalized A G live

/-- The finite anchor must include every freely permitted initial tuple. -/
def Anchors (cfg : Config P V) (A : History P (signature V).EventType) : Prop :=
  (∀ w, cfg.seed.member w → w ∈ A.val) ∧
    (∀ p : P, (p,†,PreHistory.empty) ∈ A.val) ∧
    ∀ (p : P) (v : V), (p,.some ⟨.propose,[v]⟩,PreHistory.empty) ∈ A.val

end ModalDistribution.LowerBound.GuardedLearner.Completion
