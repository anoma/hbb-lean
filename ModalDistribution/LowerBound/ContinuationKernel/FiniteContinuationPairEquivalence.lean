import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationPairChecks
import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationRestriction

/-! # Exact pair decomposition for one fixed seed family

The full completion checks are equivalent to checking every pair in a fixed
family of hereditary seed histories covering the proper slow decisions.
Each pair uses its own anchor graph. This is a theorem about one common
family; it does not commute the existential choice of that family with the
universal quantifier over pairs.
-/

namespace ModalDistribution.LowerBound.FiniteContinuationPairChecks

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature)
open HBB4.HeterogeneousRecovery.Concrete (LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open ExposureSeedFiniteTest.Executable (worldDecidableEq)
open FiniteContinuationChecks FiniteContinuationRestriction
open scoped PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) := worldDecidableEq

theorem checks_iff_pairs (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (A F : Hist P V) (seedWithin : F.val ⊆ A.val)
    (initialNull : ∀ p, (p,†,PreHistory.empty) ∈ A.val) (family : List (Hist P V))
    (within : ∀ G ∈ family, G.val ⊆ F.val)
    (covers : ∀ d ∈ F.val, ∀ a v : V, d.event = .some ⟨.deliverSlow,[a,v]⟩ →
      ∃ G ∈ family, d ∈ G.val) :
    Checks T table B participants values learners bases A F ↔
      ∀ G ∈ family, ∀ K ∈ family,
        Checks T table B participants values learners bases
          (InitialContinuationAnchors.anchors participants values (unionHist G K)) (unionHist G K) := by
  constructor
  · intro checks G hg K hk
    apply restrict_checks T participants allP values allV learners bases basis table B stable
      A F (unionHist G K) seedWithin _ initialNull checks
    intro w hw
    exact (mem_unionHist.mp hw).elim (within G hg w) (within K hk w)
  · exact checks_of_pairs T participants allP values allV learners bases basis table B stable
      A F seedWithin family within covers

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationPairChecks.checks_iff_pairs' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checks_iff_pairs

end ModalDistribution.LowerBound.FiniteContinuationPairChecks
