import ModalDistribution.LowerBound.Recovery.SimpleRecoveryFast
import ModalDistribution.LowerBound.Recovery.SimpleRecoveryCorrectness

/-! # Fast-path guarantees of the simplified recovery protocol

The guarantees that the fast path has in `ThyHBB4C`, for learners of type `L`
and values of type `X`.
-/

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Simple

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open scoped Formula PreHistory

variable {P L X : Type} [Nonempty P] {r : Nat}

structure FastGuarantees (Proto : Protocol (Sig L X) P (symbols r).toBase) : Prop where
  backward : ∀ M ∈ Proto.executions, ∀ (w : World P (Sig L X).EventType),
    w.time ⪯ M.history.val → ∀ a v,
    (⟪w⟫ ⊨[M] (symbols r).deliverFast a v) → (⟪w⟫ ⊨[M] (symbols r).seqEchoes v)
  agreement : ∀ M ∈ Proto.executions, Proto.env M → ∀ a b v u,
    (∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b) →
    (⊨[M] (symbols r).seqQuorum a) →
    Occurs M ((symbols r).deliverFast a v) → Occurs M ((symbols r).deliver b u) → v = u
  cascade : ∀ M ∈ Proto.executions, Proto.env M → Proto.fair M →
    ∀ (a : Val L X) (b : L) (v : X),
    (∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a (.inl b)) →
    (⊨[M] (symbols r).seqQuorum a) →
    (∃ Q ∈ (M.learner (.inl b)).quorums, ∀ q ∈ Q, Concrete.Progress.Live r M q) →
    Occurs M ((symbols r).deliverFast a (.inr v)) →
    ∀ p, Concrete.Progress.Live r M p → OccursAt M p ((symbols r).deliverSlow (.inl b) (.inr v))
  forward : ∀ M, Proto.fair M → ∀ p, Concrete.Progress.Live r M p →
    ∀ t ∈ M.history.val, t.place = p → ∀ (a : L) (v : X),
    (⟪t⟫ ⊨[M] (symbols r).seqEchoes (.inr v)) →
    OccursAt M p ((symbols r).deliverFast (.inl a) (.inr v))
  happy : ∀ M ∈ Proto.executions, Proto.fair M → (∀ p, Concrete.Progress.Live r M p) →
    UniqueOccurrence M (symbols r).propose → ∀ (a : L) (v : X),
    Occurs M ((symbols r).propose (.inr v)) →
    ∀ p, OccursAt M p ((symbols r).deliverFast (.inl a) (.inr v))

namespace Run

theorem protocol_fastGuarantees (B : L → Nat) (T : Topology (Sig L X) P)
    (κ : Correlation (Sig L X) P) (r : Nat)
    (bound : ∀ a, rk B a ≤ r)
    (hstable : ExecutionStable B T κ r) (htick : Local.Hiding.TickInvariant κ)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List L) (cover : ∀ a : L, a ∈ learners) :
    FastGuarantees
      (protocolOfExecutionStable B T κ r hstable htick participants allP learners cover) := by
  constructor
  · intro N hb w hw a v hv
    obtain ⟨label,actual⟩ := ofEvent_iff.mp hv
    obtain ⟨l,x,rfl,rfl⟩ := fast_inv (hb w actual) label
    apply (seqEchoes_iff hw _).mpr
    intro q hq
    exact own_iff.mp ((permitted_of_matches (hb w actual) (a := .fast l x) label) q hq)
  · intro N hb he a b v u hc hsafe hv hu
    exact Simple.agreementFast hb he.1 hc hsafe hv hu
  · intro N hb he hf a b v hc hsafe hQ hv p hp
    exact Simple.livenessTwoFast hb he.1 (Fair.saturated hf) bound hc hsafe hQ hv hp
  · intro N hf p hp t ht htp a v hE
    exact Simple.fast_forward (Fair.saturated hf) hp ht htp hE
  · intro N hb hf hAll hU a v hV p
    exact Simple.livenessFast hb (Fair.saturated hf) hAll hU hV p

end Run
end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Simple
