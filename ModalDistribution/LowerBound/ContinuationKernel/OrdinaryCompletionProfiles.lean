import ModalDistribution.LowerBound.ContinuationKernel.ExposureSeedExtension

/-! # Ordinary completion preserves the full sequentiality profile

The original ordinary completion contract allows new actions only by chosen
live participants, and fairness makes each of them sequential. All other
authors have exactly their old tuples. Thus the final sequentiality profile,
and every exposure-based final correlation row, are unchanged. This fact
does not apply to the separate hiding contract's free proposal additions.
-/

namespace ModalDistribution.LowerBound.OrdinaryCompletionProfiles

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open scoped PreHistory

variable {P E : Type}

theorem sequential_iff {H J : History P E} {Live : Set P}
    (sub : H.val ⊆ J.val)
    (newOnly : ∀ w ∈ J.val, w ∉ H.val → w.place ∈ Live)
    (liveSequential : ∀ p ∈ Live, isSequential p J.val) (p : P) :
    isSequential p H.val ↔ isSequential p J.val := by
  constructor
  · intro old
    by_cases live : p ∈ Live
    · exact liveSequential p live
    · apply isSequential_of_events_in (H' := H.val) _ old
      intro w hw author
      apply Classical.byContradiction
      intro fresh
      exact live (author ▸ newOnly w hw fresh)
  · exact isSequential_of_events_in (fun w hw _ => sub w hw)

variable {S : Signature} [Nonempty P] {σ : ThyHBB4.ProtocolSignature S}

/-- Strengthen the existing ordinary completion theorem without changing its
protocol class, chosen live set, or no-new-proposal condition. -/
theorem fair_completion
    (Proto : Protocol S P σ) {M : Model S P}
    (execution : M ∈ Proto.executions) (environment : Proto.env M)
    (Live : Set P) (liveSequential : ∀ p ∈ Live, isSequential p M.history.val) :
    ∃ N ∈ Proto.executions, Proto.fair N ∧ Proto.env N ∧
      N.learner = M.learner ∧ corrOf σ N = corrOf σ M ∧
      (∀ p h, IsLive σ N p h ↔ p ∈ Live) ∧
      M.history.val ⊆ N.history.val ∧
      (∀ w ∈ N.history.val, w ∉ M.history.val →
        w.place ∈ Live ∧ ∀ v : S.Value, w.event ≠ .some ⟨σ.proposeSymb,[v]⟩) ∧
      (∀ p, isSequential p M.history.val ↔ isSequential p N.history.val) := by
  obtain ⟨N,run,fair,valid,topology,correlation,marks,sub,newOnly⟩ :=
    Proto.fair_completion M execution environment Live liveSequential
  refine ⟨N,run,fair,valid,topology,correlation,marks,sub,newOnly,?_⟩
  exact sequential_iff sub (fun w hw fresh => (newOnly w hw fresh).1)
    (fun p live => Proto.fair_sequential N fair p ((marks p N.history.val).mpr live))

variable {V : Type}

omit [Nonempty P] in
theorem final_correlation_eq
    {κ : Correlation (signature V) P} (exposure : ExposureBased κ)
    {H J : History P (signature V).EventType} {Live : Set P}
    (sub : H.val ⊆ J.val)
    (newOnly : ∀ w ∈ J.val, w ∉ H.val → w.place ∈ Live)
    (liveSequential : ∀ p ∈ Live, isSequential p J.val) (observer : P) :
    κ observer H.val = κ observer J.val :=
  exposure observer _ _ (sequential_iff sub newOnly liveSequential)

/-- info: 'ModalDistribution.LowerBound.OrdinaryCompletionProfiles.fair_completion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fair_completion

end ModalDistribution.LowerBound.OrdinaryCompletionProfiles
