import ModalDistribution.LowerBound.HeterogeneousRecoveryCompletion
import ModalDistribution.LowerBound.HeterogeneousRecoveryLiveness
import ModalDistribution.LowerBound.FrozenRecoveryEnvironment

/-! # Fair witnesses at each learner's own budget, in the same protocol -/

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Concrete

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append append_mem append_subset)
open FrozenRecovery.Concrete (Action Present Matches view Own Cert GoodCase finiteCode)
open FrozenRecovery.Concrete.Witness (history rounds delivery proposal sequential proposal_only geometry)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]
variable (ps : List P) (p q : P) (a v : V) (r : Nat) (code : Code V)
variable {Q : Set P} {T : Topology (signature V) P} {κ : Correlation (signature V) P}

omit [Nonempty P] in
private theorem rawCert (hps : ∀ b, b ∈ ps ↔ b ∈ Q) (hQ : Q ∈ (T a).quorums)
    (k j : Nat) (q : P) (hj : 0 < j) (hjk : j < k) (E : (signature V).EventType)
    (hE : QuorumRounds.label a v j = .some E) :
    Cert T (view κ q (QuorumRounds.time ps p a v k)) a E := by
  refine ⟨Q,hQ,fun b hb => ⟨QuorumRounds.event ps p a v j b,rfl,?_,hE⟩⟩
  refine ⟨Layers.event_mem _ _ hjk ?_,?_⟩
  · change b ∈ QuorumRounds.actors ps p j
    rw [QuorumRounds.actors,if_neg (by omega)]
    exact (hps b).mpr hb
  · change QuorumRounds.label a v j ≠ †
    rw [hE]
    intro h; cases h

omit [Nonempty P] in
private theorem ordinary (bound : code.rank a ≤ r) (hps : ∀ b, b ∈ ps ↔ b ∈ Q) (hQ : Q ∈ (T a).quorums)
    {w : World P (signature V).EventType} (hw : w ∈ (rounds ps p a v (code.rank a)).val) :
    Allowed code T κ r w := by
  obtain ⟨k,hk,b,_,rfl⟩ := (Layers.mem_time _ _ _ _).mp hw
  have noSeal (C : Set V) : ¬ Own (view κ b (QuorumRounds.time ps p a v k)) b
      ((Action.seal C : Action V r).atom code) := by
    rintro ⟨u,hu,_,he⟩
    obtain ⟨j,_,d,_,rfl⟩ := (Layers.mem_time _ _ _ _).mp hu.1
    change QuorumRounds.label a v j = .some ⟨.vote _,[]⟩ at he
    match j with
    | 0 | 1 | n+2 => simp [QuorumRounds.label] at he
  match k with
  | 0 => exact Or.inr (Or.inl ⟨v,rfl⟩)
  | 1 =>
    refine Or.inr (Or.inr ⟨.echo v,rfl,?_,?_⟩)
    · exact ⟨proposal ps p a v,⟨Layers.event_mem _ _ (by omega) (by simp [QuorumRounds.actors]),
        by intro h; cases h⟩,rfl⟩
    · rintro u ⟨t,ht,_,he⟩
      obtain ⟨j,_,d,_,rfl⟩ := (Layers.mem_time _ _ _ _).mp ht.1
      exact (QuorumRounds.label_echo a v he).2.symm
  | n+2 =>
    have hn : n < r+2 := by omega
    refine Or.inr (Or.inr ⟨.vote a v ⟨n,hn⟩,rfl,?_,?_,?_⟩)
    · cases n with
      | zero => exact Or.inl (rawCert ps p a v hps hQ 2 1 b (by omega) (by omega) _ rfl)
      | succ n => exact rawCert ps p a v hps hQ (n+1+2) (n+2) b (by omega) (by omega) _ rfl
    · rintro l u ⟨t,ht,_,he⟩ _ hne
      obtain ⟨j,_,d,_,rfl⟩ := (Layers.mem_time _ _ _ _).mp ht.1
      exact (hne (QuorumRounds.label_vote a v he).2.2).elim
    · intro C _ hseal
      exact (noSeal C hseal).elim

omit [Nonempty P] in
theorem allowed (bound : code.rank a ≤ r) (hps : ∀ b, b ∈ ps ↔ b ∈ Q) (hQ : Q ∈ (T a).quorums)
    {w : World P (signature V).EventType} (hw : w ∈ (history ps p q a v (code.rank a)).val) :
    Allowed code T κ r w := by
  rcases mem_append.mp hw with rfl | ho
  · refine Or.inr (Or.inr ⟨.deliver a v,rfl,Or.inl ⟨.direct,Q,hQ,?_⟩⟩)
    intro b hb
    let s := QuorumRounds.event ps p a v (code.rank a+2) b
    have hmem : s ∈ (rounds ps p a v (code.rank a)).val := Layers.event_mem _ _ (by omega) (by
      change b ∈ QuorumRounds.actors ps p (code.rank a+2)
      rw [QuorumRounds.actors,if_neg (by omega)]
      exact (hps b).mpr hb)
    refine ⟨s,rfl,⟨hmem,by intro h; cases h⟩,rfl,?_⟩
    obtain ⟨U,hU,meet⟩ := rawCert (κ := κ) ps p a v hps hQ (code.rank a+2) 1 b (by omega) (by omega)
      ⟨.echo,[v]⟩ rfl
    exact ⟨U,hU,fun d hd => by
      obtain ⟨e,hep,he,matchE⟩ := meet d hd
      exact ⟨e,hep,he.1,matchE⟩⟩
  · exact ordinary ps p a v r code bound hps hQ ho


/-- The chosen action ceiling controls only the finite rank alphabet. The witness
for a learner uses precisely that learner's direct decision rank. -/
theorem goodCase_of_executionStable
    (stable : ExecutionStable code T κ r) (tick : Local.Hiding.TickInvariant κ)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (seed : ∃ M, Environment code.budget T κ r M)
    (bound : code.rank a ≤ r) (hps : ∀ b, b ∈ ps ↔ b ∈ Q) (hQ : Q ∈ (T a).quorums)
    (hp : p ∈ Q) (hq : q ∈ Q) (hne : p ≠ q) :
    GoodCase (r := code.rank a) (protocolOfExecutionStable code T κ r stable tick participants allP values allV)
      T κ Q q a v := by
  let Proto := protocolOfExecutionStable code T κ r stable tick participants allP values allV
  let n := code.rank a
  let H := history ps p q a v n
  let M₀ := PaddedEcho.run T κ ∅ H
  have hk : corrOf (symbols r).toBase M₀ = κ := PaddedEcho.run_corr ..
  have hex : Executions code r M₀ := by
    intro w hw
    rw [hk]
    exact allowed ps p q a v r code bound hps hQ hw
  obtain ⟨seed,hs⟩ := seed
  have he : Proto.env M₀ := ⟨stable seed hs ∅ H hex (fun b _ => sequential ps p q a v n b),rfl,hk⟩
  obtain ⟨M,hM,hfair,henv,hT,hκ,hLive,hsub,hnew⟩ := Proto.fair_completion M₀ hex he Q
    (fun b _ => sequential ps p q a v n b)
  have hd₀ : delivery ps p q a v n ∈ H.val := append_mem _ _ _
  have hd := hsub _ hd₀
  have hs₀ : proposal ps p a v ∈ H.val := append_subset _ _ _ _
    (Layers.event_mem _ _ (by omega) (by simp [QuorumRounds.actors]))
  have hs := hsub _ hs₀
  have unique {w : World P (signature V).EventType} (hw : w ∈ M.history.val)
      {u : V} (he : w.event = .some ⟨.propose,[u]⟩) : w = proposal ps p a v ∧ u = v := by
    by_cases old : w ∈ H.val
    · exact proposal_only ps p q a v n old he
    · exact ((hnew w hw old).2 u he).elim
  have happy : PaddedEcho.HappyCase M a v := by
    refine ⟨⟨Q,?_,fun b hb => (hLive _ _).mpr hb⟩,
      ⟨v,⟨_,hs,ofEvent_iff.mpr ⟨rfl,hs⟩⟩,?_⟩,?_⟩
    · rwa [hT]
    · rintro u ⟨w,hw,he⟩
      exact (unique hw (ofEvent_iff.mp he).1).2
    · let e := QuorumRounds.event ps p a v 1 p
      have he₀ : e ∈ H.val := append_subset _ _ _ _
        (Layers.event_mem _ _ (by omega) (by
          simpa [QuorumRounds.actors] using (hps p).mpr hp))
      exact ⟨e,hsub e he₀,(hLive _ _).mpr hp,proposal ps p a v,
        Layers.event_mem _ _ (by omega) (by simp [QuorumRounds.actors]),ofEvent_iff.mpr ⟨rfl,hs⟩⟩
  obtain ⟨only,hon,after,depth⟩ := geometry ps p q a v n hps hp hq hne
  exact ⟨M,hM,henv,hfair,hT,hκ.trans hk,hLive,happy,⟨proposal ps p a v,hs,rfl,
    fun _ hw _ he => (unique hw he).1⟩,delivery ps p q a v n,hd,ofEvent_iff.mpr ⟨rfl,hd⟩,
    rfl,only,hon,after,by omega⟩

end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Concrete
