import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationStartup
import ModalDistribution.LowerBound.ContinuationKernel.SeedCausalEnvironment

/-! # Continuation guards for initially unrelated learners

If a learner is not self-correlated at the empty history, no admitted
exposure history relates it to any learner. Its continuation guard therefore
accepts every represented admitted history, independently of the seed.
The original environment and budget function are unchanged.
-/

namespace ModalDistribution.LowerBound.FiniteContinuationInactive

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment
  (Table QuorumBasis fromTable table_exposure environmentCheck_spec)
open HonestExposureProvenance (EmptyRelated emptyRelated_of_edge)
open FiniteContinuationGuard FiniteContinuationKernel FiniteContinuationRepresentatives
open FiniteContinuationReachability FiniteFrontierExtension ExposureSeedSafety
open scoped PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

abbrev Hist (P V : Type) := History P (signature V).EventType

theorem self_at_empty_of_edge
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (stable : LocalEnvStable T (fromTable table) B)
    {M : Model (signature V) P} (valid : Environment B T (fromTable table) 0 M)
    {p : P} {a b : V} (edge : fromTable table p M.history.val a b) :
    EmptyRelated (fromTable table) a a := by
  have semantic : Correlated M (symbols 0).correlationSymb (finalWorld M p) a b := by
    change corrOf (symbols 0).toBase M p M.history.val a b
    rwa [valid.2.2]
  have reverse := valid.1.1.correlationSymm (PreHistory.happensBeforeEq_refl _) semantic
  have self := valid.1.1.correlationTrans (PreHistory.happensBeforeEq_refl _) semantic reverse
  apply emptyRelated_of_edge (table_exposure table) stable participants allP valid (p := p)
  change corrOf (symbols 0).toBase M p M.history.val a a at self
  rwa [valid.2.2] at self

theorem safe_of_inactive
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (stable : LocalEnvStable T (fromTable table) B)
    (F H : Hist P V) {a v : V} (inactive : ¬ EmptyRelated (fromTable table) a a) :
    Safe F H T (fromTable table) B a v := by
  intro d hd b u _
  dsimp only
  intro valid edges
  let p : P := Classical.ofNonempty
  have edge := edges p
  change corrOf (symbols 0).toBase _ p _ a b at edge
  rw [PaddedEcho.run_corr] at edge
  exact (inactive (self_at_empty_of_edge T table B participants allP stable valid edge)).elim

theorem right_self_at_empty_of_edge
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (stable : LocalEnvStable T (fromTable table) B)
    {M : Model (signature V) P} (valid : Environment B T (fromTable table) 0 M)
    {p : P} {a b : V} (edge : fromTable table p M.history.val a b) :
    EmptyRelated (fromTable table) b b := by
  have semantic : Correlated M (symbols 0).correlationSymb (finalWorld M p) a b := by
    change corrOf (symbols 0).toBase M p M.history.val a b
    rwa [valid.2.2]
  have reverse := valid.1.1.correlationSymm (PreHistory.happensBeforeEq_refl _) semantic
  apply self_at_empty_of_edge T table B participants allP stable valid (p := p)
  change corrOf (symbols 0).toBase M p M.history.val b a at reverse
  rwa [valid.2.2] at reverse

theorem guard_of_inactive
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (A F H : Hist P V) (initial : InitialAnchors A emptyHist H)
    (valid : Environment B T (fromTable table) 0 (PaddedEcho.run T (fromTable table) ∅ H))
    (a v : V) (inactive : ¬ EmptyRelated (fromTable table) a a) :
    Guard participants values learners bases table B A F H a v := by
  let X : Set (Node V) := fun n => ∃ R, lookup participants A n.state = some R ∧
    Environment B T (fromTable table) 0 (PaddedEcho.run T (fromTable table) ∅ R) ∧ n.learner = a
  have ofHistory {N : Hist P V} {u : V}
      (initialN : InitialAnchors A emptyHist N)
      (validN : Environment B T (fromTable table) 0 (PaddedEcho.run T (fromTable table) ∅ N)) :
      X (atHistory participants A N a u) := by
    obtain ⟨R,found⟩ := lookup_complete participants allP A N initialN
    have same := lookup_same_state participants allP A N found
    exact ⟨R,found,(FiniteContinuationSemantics.environment_iff (table_exposure table)
      stable same.summary).mp validN,rfl⟩
  have subset : ∀ n ∈ X, n ∈ nodes participants values A := by
    rintro n ⟨R,found,_⟩
    obtain ⟨represented,key⟩ := lookup_sound participants A found
    rw [← atHistory_eq participants A R n key]
    exact node_mem participants values A R represented (allV _) (allV _)
  have postfixed : FiniteSafetyKernel.Postfixed
      (baseSafe participants values bases table B A F)
      (successors participants values learners bases table B A) X := by
    rintro n ⟨R,found,validR,learner⟩
    have represented := (lookup_sound participants A found).1
    have initialR := reps_initial participants A represented
    constructor
    · apply (baseSafe_spec T participants allP values allV bases basis table B stable A F found).mpr
      rw [learner]
      exact safe_of_inactive T table B participants allP stable F R inactive
    · intro target edge
      simp only [successors,found] at edge
      rcases List.mem_append.mp edge with extension | normalization
      · obtain ⟨N,step,checked,rfl⟩ :=
          (extensionNext_spec participants values bases table B A R _ _ target).mp extension
        have initialN := initialR.trans (step_initialAnchors
          (FiniteContinuationTransitions.next_sound participants A R N step).1)
        have validN := (environmentCheck_spec T participants allP values allV bases basis table B stable
          (PaddedEcho.run T (fromTable table) ∅ N) rfl (PaddedEcho.run_corr ..)).mp checked
        have hs := ofHistory initialN validN (u := n.value)
        simp only [learner] at hs ⊢
        exact hs
      · obtain ⟨nonempty,live,_,kind⟩ :=
          (normalizationNext_spec participants learners bases table A R _ _ target).mp normalization
        have initialN := normalized_initial initialR nonempty live
        have validN : Environment B T (fromTable table) 0
            (PaddedEcho.run T (fromTable table) ∅ (normalized A R live)) :=
          ExposureProfileEnvironment.environment_of_sequential_mono (table_exposure table) stable validR
            rfl (PaddedEcho.run_corr ..)
            (fun p seq => (SeedCausalProjection.normalized_sequential A R live p).mpr seq)
        rcases kind with rfl | ⟨b,_,checked,rfl⟩
        · have hs := ofHistory initialN validN (u := n.value)
          simp only [learner] at hs ⊢
          exact hs
        · have correlated := (crossCheck_spec T participants allP bases basis table R live _ b).mp checked
          have self := self_at_empty_of_edge T table B participants allP stable validR
            (correlated.2.1 (Classical.ofNonempty : P))
          rw [learner] at self
          exact (inactive self).elim
  apply decide_eq_true
  exact FiniteSafetyKernel.greatest (nodes participants values A)
    (baseSafe participants values bases table B A F)
    (successors participants values learners bases table B A) X subset postfixed
    (atHistory participants A H a v) (ofHistory initial valid)

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationInactive.guard_of_inactive' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guard_of_inactive

end ModalDistribution.LowerBound.FiniteContinuationInactive
