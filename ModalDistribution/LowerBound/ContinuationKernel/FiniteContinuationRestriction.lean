import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationEnrichment
import ModalDistribution.LowerBound.ContinuationKernel.FiniteSafetyFactorization

/-! # Restricting seed histories and their initial anchors

With the transition graph fixed, removing seed-delivery safety tests weakens
the guard. Causal path projection then changes the anchor graph. Together
these prove that every hereditary subhistory of an accepted seed passes the
same original completion checks with its own smaller initial anchors.
-/

namespace ModalDistribution.LowerBound.FiniteContinuationRestriction

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open ExposureSeedFiniteTest.Executable (worldDecidableEq)
open FiniteContinuationKernel FiniteContinuationGuard FiniteContinuationChecks
open FiniteContinuationRepresentatives FiniteContinuationEnrichment
open scoped PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) := worldDecidableEq

abbrev Hist (P V : Type) := History P (signature V).EventType

theorem restrict_guard (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (A F F' H : Hist P V) (within : F'.val ⊆ F.val) (a v : V)
    (guarded : Guard participants values learners bases table B A F H a v) :
    Guard participants values learners bases table B A F' H a v := by
  apply FiniteSafetyKernel.safety_monotone (nodes participants values A)
    (successors participants values learners bases table B A) (safe := baseSafe participants values bases table B A F)
    (weak := baseSafe participants values bases table B A F') _ guarded
  intro n accepted
  cases found : lookup participants A n.state with
  | none => simp only [baseSafe,found,Bool.false_eq_true] at accepted
  | some R =>
    have safe := (baseSafe_spec T participants allP values allV bases basis table B stable A F found).mp accepted
    apply (baseSafe_spec T participants allP values allV bases basis table B stable A F' found).mpr
    intro d hd c u label
    dsimp only
    intro valid edge
    exact safe d (within d hd) c u label valid edge

theorem restrict_checks_same_anchors (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (A F F' : Hist P V) (within : F'.val ⊆ F.val)
    (checks : Checks T table B participants values learners bases A F) :
    Checks T table B participants values learners bases A F' := by
  constructor
  · intro H represented live listed nonempty d hd a v label b learner C valid sequential visible edge quorum
    exact restrict_guard T participants allP values allV learners bases basis table B stable A F F'
      (FiniteFrontierExtension.normalized A H live) within b v
      (checks.cascade H represented live listed nonempty d (within d hd) a v label b learner
        valid sequential visible edge quorum)
  · intro H represented live listed nonempty b learner v valid sequential quorum unique
    exact restrict_guard T participants allP values allV learners bases basis table B stable A F F'
      (FiniteFrontierExtension.normalized A H live) within b v
      (checks.happy H represented live listed nonempty b learner v valid sequential quorum unique)

theorem restrict_checks (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (A F F' : Hist P V) (seedWithin : F.val ⊆ A.val) (within : F'.val ⊆ F.val)
    (initialNull : ∀ p, (p,†,PreHistory.empty) ∈ A.val)
    (checks : Checks T table B participants values learners bases A F) :
    Checks T table B participants values learners bases
      (InitialContinuationAnchors.anchors participants values F') F' := by
  have seed := InitialContinuationAnchors.seed_subset participants values F'
  exact checks_of_retained_slow T participants allP values allV learners bases basis table B stable
    (InitialContinuationAnchors.anchors participants values F') A F' F' seed seed
    (fun w hw => seedWithin w (within w hw)) initialNull
    (fun _ member _ _ _ => member)
    (restrict_checks_same_anchors T participants allP values allV learners bases basis table B stable
      A F F' within checks)

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationRestriction.restrict_checks' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms restrict_checks

end ModalDistribution.LowerBound.FiniteContinuationRestriction
