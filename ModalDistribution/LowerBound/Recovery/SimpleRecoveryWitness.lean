import ModalDistribution.LowerBound.Recovery.SimpleRecoveryCompletion
import ModalDistribution.LowerBound.Recovery.FrozenRecoveryEnvironment

/-! # The depth witness of the simplified recovery protocol

For every learner `a`, value `v` and quorum of `a` with two members there is
a fair run in which exactly the quorum is live, the only proposal is of `v`,
and a quorum member delivers `v` for `a` at depth `max 1 (B a) + 3`.
-/

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Simple.Witness

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append append_mem append_subset)
open FrozenRecovery.Concrete (GoodCase)
open FrozenRecovery.Concrete.Witness (history rounds delivery proposal sequential proposal_only geometry)
open FrozenRecovery.Concrete (Matches)
open scoped Formula PreHistory

variable {P L X : Type} [Nonempty P]
variable (ps : List P) (p q : P) (a : L) (v : X) (r : Nat) (B : L → Nat)
variable {Q : Set P} {T : Topology (Sig L X) P} {κ : Correlation (Sig L X) P}

omit [Nonempty P] in
private theorem rawCert (hps : ∀ b, b ∈ ps ↔ b ∈ Q) (hQ : Q ∈ (T (.inl a)).quorums)
    (k j : Nat) (q : P) (hj : 0 < j) (hjk : j < k) (E : (Sig L X).EventType)
    (hE : QuorumRounds.label (Sum.inl a : Val L X) (Sum.inr v) j = .some E) :
    Cert T (view κ q (QuorumRounds.time ps p (Sum.inl a : Val L X) (Sum.inr v) k)) (.inl a) E := by
  refine ⟨Q,hQ,fun b hb => ⟨QuorumRounds.event ps p (Sum.inl a : Val L X) (Sum.inr v) j b,rfl,?_,hE⟩⟩
  refine ⟨Layers.event_mem _ _ hjk ?_,?_⟩
  · change b ∈ QuorumRounds.actors ps p j
    rw [QuorumRounds.actors,ite_eq_right (by omega)]
    exact (hps b).mpr hb
  · change QuorumRounds.label (Sum.inl a : Val L X) (Sum.inr v) j ≠ †
    rw [hE]
    intro h; cases h

omit [Nonempty P] in
private theorem ordinary (bound : rk B a ≤ r) (hps : ∀ b, b ∈ ps ↔ b ∈ Q)
    (hQ : Q ∈ (T (.inl a)).quorums)
    {w : World P (Sig L X).EventType} (hw : w ∈ (rounds ps p (Sum.inl a : Val L X) (Sum.inr v) (rk B a)).val) :
    Allowed T κ B r w := by
  obtain ⟨k,hk,b,_,rfl⟩ := (Layers.mem_time _ _ _ _).mp hw
  have noSeal (c : L) : ¬ Own (view κ b (QuorumRounds.time ps p (Sum.inl a : Val L X) (Sum.inr v) k)) b
      ((Action.seal c : Action L X r).atom) := by
    rintro ⟨u,hu,_,he⟩
    obtain ⟨j,_,d,_,rfl⟩ := (Layers.mem_time _ _ _ _).mp hu.1
    change QuorumRounds.label (Sum.inl a : Val L X) (Sum.inr v) j = .some ⟨.vote _,[.inl c]⟩ at he
    match j with
    | 0 | 1 | n+2 => simp [QuorumRounds.label] at he
  match k with
  | 0 => exact Or.inr (Or.inl ⟨.inr v,rfl⟩)
  | 1 =>
    refine Or.inr (Or.inr ⟨.echo v,rfl,?_,?_⟩)
    · exact ⟨proposal ps p (Sum.inl a : Val L X) (Sum.inr v),
        ⟨Layers.event_mem _ _ (by omega) (by simp [QuorumRounds.actors]),
        by intro h; cases h⟩,rfl⟩
    · rintro u ⟨t,ht,_,he⟩
      obtain ⟨j,_,d,_,rfl⟩ := (Layers.mem_time _ _ _ _).mp ht.1
      exact Sum.inr.inj (QuorumRounds.label_echo (Sum.inl a : Val L X) (Sum.inr v) he).2.symm
  | n+2 =>
    have hn : n < r+2 := by omega
    refine Or.inr (Or.inr ⟨.vote a v ⟨n,hn⟩,rfl,?_,?_,?_⟩)
    · cases n with
      | zero => exact Or.inl (rawCert ps p a v hps hQ 2 1 b (by omega) (by omega) _ rfl)
      | succ n => exact rawCert ps p a v hps hQ (n+1+2) (n+2) b (by omega) (by omega) _ rfl
    · rintro l u ⟨t,ht,_,he⟩ _ hne
      obtain ⟨j,_,d,_,rfl⟩ := (Layers.mem_time _ _ _ _).mp ht.1
      exact (hne (Sum.inr.inj (QuorumRounds.label_vote (Sum.inl a : Val L X) (Sum.inr v) he).2.2)).elim
    · intro c _ hseal
      exact (noSeal c hseal).elim

omit [Nonempty P] in
theorem allowed (bound : rk B a ≤ r) (hps : ∀ b, b ∈ ps ↔ b ∈ Q) (hQ : Q ∈ (T (.inl a)).quorums)
    {w : World P (Sig L X).EventType} (hw : w ∈ (history ps p q (Sum.inl a : Val L X) (Sum.inr v) (rk B a)).val) :
    Allowed T κ B r w := by
  rcases mem_append.mp hw with rfl | ho
  · refine Or.inr (Or.inr ⟨.deliver a v,rfl,Or.inl ⟨.direct,Q,hQ,?_⟩⟩)
    intro b hb
    let s := QuorumRounds.event ps p (Sum.inl a : Val L X) (Sum.inr v) (rk B a+2) b
    have hmem : s ∈ (rounds ps p (Sum.inl a : Val L X) (Sum.inr v) (rk B a)).val := Layers.event_mem _ _ (by omega) (by
      change b ∈ QuorumRounds.actors ps p (rk B a+2)
      rw [QuorumRounds.actors,ite_eq_right (by omega)]
      exact (hps b).mpr hb)
    refine ⟨s,rfl,⟨hmem,by intro h; cases h⟩,rfl,?_⟩
    obtain ⟨U,hU,meet⟩ := rawCert (κ := κ) ps p a v hps hQ (rk B a+2) 1 b (by omega) (by omega)
      ⟨.echo,[.inr v]⟩ rfl
    exact ⟨U,hU,fun d hd => by
      obtain ⟨e,hep,he,matchE⟩ := meet d hd
      exact ⟨e,hep,he.1,matchE⟩⟩
  · exact ordinary ps p a v r B bound hps hQ ho

/-- A quorum-only visible cone deciding at the learner's own rank. Only
the learner, and no proposed value, needs membership in the finite pool. -/
theorem goodCase_of_executionStable
    (stable : Run.ExecutionStable B T κ r) (tick : Local.Hiding.TickInvariant κ)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List L) (cover : ∀ k : L, k ∈ learners)
    (seed : ∃ M, Run.Environment (vB B) T κ r M)
    (bound : rk B a ≤ r)
    (hps : ∀ b, b ∈ ps ↔ b ∈ Q) (hQ : Q ∈ (T (.inl a)).quorums)
    (hp : p ∈ Q) (hq : q ∈ Q) (hne : p ≠ q) :
    GoodCase (r := rk B a) (Run.protocolOfExecutionStable B T κ r stable tick participants allP learners cover)
      T κ Q q (Sum.inl a : Val L X) (Sum.inr v) := by
  let Proto := Run.protocolOfExecutionStable B T κ r stable tick participants allP learners cover
  let n := rk B a
  let H := history ps p q (Sum.inl a : Val L X) (Sum.inr v) n
  let M := Local.Hiding.model T κ ∅ H
  have hk : corrOf (symbols r).toBase M = κ := Local.Hiding.model_correlation T κ r _ _
  have hb : Executions B r M := by
    intro w hw
    rw [hk]
    exact allowed ps p q a v r B bound hps hQ hw
  obtain ⟨seed,hs⟩ := seed
  have hr : Executions B r (PaddedEcho.run T κ ∅ H) := by
    intro w hw
    rw [show corrOf (symbols r).toBase (PaddedEcho.run T κ ∅ H) = κ from PaddedEcho.run_corr ..]
    exact allowed ps p q a v r B bound hps hQ hw
  have he : Proto.env M :=
    ⟨stable seed hs ∅ H hr (fun b _ => sequential ps p q (Sum.inl a : Val L X) (Sum.inr v) n b),
      rfl,hk⟩
  exact FrozenRecovery.Concrete.Witness.fair_exact_of_prefix ps p q (Sum.inl a : Val L X)
    (Sum.inr v) n Proto hb he hps hQ hp hq hne

end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Simple.Witness
