import ModalDistribution.LowerBound.Recovery.HeterogeneousPooledRecovery

/-! # Fast and slow events in the same exact-depth fair execution -/

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled.Run

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HeterogeneousRecovery.Concrete (rankCeiling LocalEnvStable)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

/-- Take the full quorum in the slow witness. All participants are live there,
so each participant also performs a genuine fast delivery for every protected
learner. The measured external slow event keeps exactly its original depth. -/
theorem allLive_both (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (participants : List P) (allP : ∀ p, p ∈ participants) (ls : List V)
    (inv : FrozenRecovery.Concrete.DeliveryInvariant.Invariant κ) (stable : LocalEnvStable T κ B)
    (tick : Local.Hiding.TickInvariant κ) (seed : ∃ M, Environment B T κ 0 M)
    (a v : V) (ha : a ∈ ls) (p q : P) (hne : p ≠ q) :
    let code := budgetPoolCode B ls
    let r := rankCeiling B ls
    let proto := protocolOfExecutionStable code T κ r (executionStable_of_deliveryInvariant code inv stable)
      tick participants allP ls (fun _ h => h)
    ∃ M ∈ proto.executions, proto.env M ∧ proto.fair M ∧
      (∀ z, Concrete.Progress.Live r M z) ∧
      (∀ b ∈ ls, ∀ z, OccursAt M z ((symbols r).deliverFast b v)) ∧
      (∃ s ∈ M.history.val, s.event = .some ⟨.propose,[v]⟩ ∧
        ∀ w ∈ M.history.val, ∀ u, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols r).deliverSlow a v) ∧
        d.place = q ∧ HonestCone d ∧ AfterProposal (symbols r).toBase d ∧
        worldDepth d = max 1 (B a)+3 := by
  let code := budgetPoolCode B ls
  let r := rankCeiling B ls
  have es : ExecutionStable code T κ r := executionStable_of_deliveryInvariant code inv stable
  obtain ⟨Q,hQ⟩ := (T a).nonempty
  have allQ : Set.univ ∈ (T a).quorums := (T a).upwardClosed hQ (fun _ _ => trivial)
  obtain ⟨M,hM,he,hf,_,_,hL,happy,⟨s,hs,hE,hunique⟩,d,hd,hev,hdq,_,honest,after,depth⟩ :=
    goodCase T κ B participants allP ls es tick seed a ha v Set.univ allQ p q trivial trivial hne
  have allLive (z : P) : Concrete.Progress.Live r M z := (hL z _).mpr trivial
  have props : Occurs M ((symbols r).propose v) := ⟨s,hs,ofEvent_iff.mpr ⟨hE,hs⟩⟩
  have hg := protocol_fastGuarantees code T κ r (local_bound B ls) es tick participants allP ls (fun _ h => h)
  exact ⟨M,hM,he,hf,allLive,fun b hb z => hg.happy M hM hf allLive happy.2.1 b hb v props z,
    ⟨s,hs,hE,hunique⟩,d,hd,hev,hdq,honest,after,depth.trans (goodCase_depth B a)⟩

end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Pooled.Run
