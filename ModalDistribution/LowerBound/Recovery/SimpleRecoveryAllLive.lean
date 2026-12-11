import ModalDistribution.LowerBound.Recovery.SimpleRecoveryRecovery

/-! # Fast and slow deliveries in the same exact-depth fair execution -/

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Simple.Run

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HeterogeneousRecovery.Concrete (rankCeiling LocalEnvStable)
open scoped Formula PreHistory

variable {P L X : Type} [Nonempty P]

/-- Take the full quorum in the slow witness. All participants are live there,
so each participant also performs a fast delivery for every learner. The
measured slow delivery keeps exactly its depth. -/
theorem allLive_both (T : Topology (Sig L X) P) (κ : Correlation (Sig L X) P)
    (B : L → Nat) (participants : List P) (allP : ∀ p, p ∈ participants)
    (ls : List L) (allL : ∀ a : L, a ∈ ls)
    (inv : FrozenRecovery.Concrete.DeliveryInvariant.Invariant κ) (stable : LocalEnvStable T κ (vB B))
    (tick : Local.Hiding.TickInvariant κ) (seed : ∃ M, Environment (vB B) T κ 0 M)
    (a : L) (v : X) (p q : P) (hne : p ≠ q) :
    let r := rankCeiling B ls
    let proto := protocolOfExecutionStable B T κ r (executionStable_of_deliveryInvariant B inv stable)
      tick participants allP ls allL
    ∃ M ∈ proto.executions, proto.env M ∧ proto.fair M ∧
      (∀ z, Concrete.Progress.Live r M z) ∧
      (∀ (b : L) z, OccursAt M z ((symbols r).deliverFast (.inl b) (.inr v))) ∧
      (∃ s ∈ M.history.val, s.event = .some ⟨.propose,[.inr v]⟩ ∧
        ∀ w ∈ M.history.val, ∀ u, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols r).deliverSlow (.inl a) (.inr v)) ∧
        d.place = q ∧ HonestCone d ∧ AfterProposal (symbols r).toBase d ∧
        worldDepth d = max 1 (B a)+3 := by
  let r := rankCeiling B ls
  have es : ExecutionStable B T κ r := executionStable_of_deliveryInvariant B inv stable
  obtain ⟨Q,hQ⟩ := (T (.inl a)).nonempty
  have allQ : Set.univ ∈ (T (.inl a)).quorums := (T (.inl a)).upwardClosed hQ (fun _ _ => trivial)
  obtain ⟨M,hM,he,hf,_,_,hL,happy,⟨s,hs,hE,hunique⟩,d,hd,hev,hdq,_,honest,after,depth⟩ :=
    goodCase T κ B participants allP ls allL es tick seed a v Set.univ allQ p q trivial trivial hne
  have allLive (z : P) : Concrete.Progress.Live r M z := (hL z _).mpr trivial
  have props : Occurs M ((symbols r).propose (.inr v)) := ⟨s,hs,ofEvent_iff.mpr ⟨hE,hs⟩⟩
  have hg := protocol_fastGuarantees B T κ r (local_bound B ls allL) es tick participants allP ls allL
  exact ⟨M,hM,he,hf,allLive,fun b z => hg.happy M hM hf allLive happy.2.1 b v props z,
    ⟨s,hs,hE,hunique⟩,d,hd,hev,hdq,honest,after,depth.trans (goodCase_depth B a)⟩

end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Simple.Run
