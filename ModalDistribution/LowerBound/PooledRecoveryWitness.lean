import ModalDistribution.LowerBound.PooledRecoveryCompletion
import ModalDistribution.LowerBound.FrozenRecoveryWitness
import ModalDistribution.LowerBound.FrozenRecoveryEnvironment

/-! # Exact slow-delivery witnesses with an arbitrary value type -/

namespace ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled.Witness

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append)
open Concrete.Witness (rounds history proposal)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] (ps : List P) (p q : P) (a v : V) (r : Nat)
variable {Q : Set P} {T : Topology (signature V) P} {κ : Correlation (signature V) P}
variable (code : Code V)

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
private theorem ordinary (ha : a ∈ code.targets) (hps : ∀ b, b ∈ ps ↔ b ∈ Q) (hQ : Q ∈ (T a).quorums)
    {w : World P (signature V).EventType} (hw : w ∈ (rounds ps p a v r).val) :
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
    refine Or.inr (Or.inr ⟨.echo v,rfl,trivial,?_,?_⟩)
    · exact ⟨proposal ps p a v,⟨Layers.event_mem _ _ (by omega) (by simp [QuorumRounds.actors]),
        by intro h; cases h⟩,rfl⟩
    · rintro u ⟨t,ht,_,he⟩
      obtain ⟨j,_,d,_,rfl⟩ := (Layers.mem_time _ _ _ _).mp ht.1
      exact (QuorumRounds.label_echo a v he).2.symm
  | n+2 =>
    have hn : n < r+2 := by omega
    refine Or.inr (Or.inr ⟨.vote a v ⟨n,hn⟩,rfl,ha,?_,?_,?_⟩)
    · cases n with
      | zero => exact Or.inl (rawCert ps p a v hps hQ 2 1 b (by omega) (by omega) _ rfl)
      | succ n => exact rawCert ps p a v hps hQ (n+1+2) (n+2) b (by omega) (by omega) _ rfl
    · rintro l u ⟨t,ht,_,he⟩ _ hne
      obtain ⟨j,_,d,_,rfl⟩ := (Layers.mem_time _ _ _ _).mp ht.1
      exact (hne (QuorumRounds.label_vote a v he).2.2).elim
    · intro C _ hseal
      exact (noSeal C hseal).elim

omit [Nonempty P] in
theorem allowed (ha : a ∈ code.targets) (hps : ∀ b, b ∈ ps ↔ b ∈ Q) (hQ : Q ∈ (T a).quorums)
    {w : World P (signature V).EventType} (hw : w ∈ (history ps p q a v r).val) :
    Allowed code T κ r w := by
  rcases mem_append.mp hw with rfl | ho
  · refine Or.inr (Or.inr ⟨.deliver a v,rfl,ha,Or.inl ⟨.direct,Q,hQ,?_⟩⟩)
    intro b hb
    let s := QuorumRounds.event ps p a v (r+2) b
    have hmem : s ∈ (rounds ps p a v r).val := Layers.event_mem _ _ (by omega) (by
      change b ∈ QuorumRounds.actors ps p (r+2)
      rw [QuorumRounds.actors,if_neg (by omega)]
      exact (hps b).mpr hb)
    refine ⟨s,rfl,⟨hmem,by intro h; cases h⟩,rfl,?_⟩
    obtain ⟨U,hU,meet⟩ := rawCert (κ := κ) ps p a v hps hQ (r+2) 1 b (by omega) (by omega)
      ⟨.echo,[v]⟩ rfl
    exact ⟨U,hU,fun d hd => by
      obtain ⟨e,hep,he,matchE⟩ := meet d hd
      exact ⟨e,hep,he.1,matchE⟩⟩
  · exact ordinary ps p a v r code ha hps hQ ho

theorem fair_exact (Proto : Protocol (signature V) P (symbols r).toBase)
    (includeExec : ∀ M : Model (signature V) P, Run.Executions code r M → M ∈ Proto.executions)
    (honestEnv : ∀ M : Model (signature V) P, M.learner = T → corrOf (symbols r).toBase M = κ →
      Run.Executions code r M → (∀ b, isSequential b M.history.val) → Proto.env M)
    (ha : a ∈ code.targets) (hps : ∀ b, b ∈ ps ↔ b ∈ Q) (hQ : Q ∈ (T a).quorums)
    (hp : p ∈ Q) (hq : q ∈ Q) (hne : p ≠ q) :
    Concrete.GoodCase (r := r) Proto T κ Q q a v := by
  let M := Local.Hiding.model T κ ∅ (history ps p q a v r)
  have hk : corrOf (symbols r).toBase M = κ := Local.Hiding.model_correlation T κ r _ _
  have ex : Run.Executions code r M := by
    intro w hw
    rw [hk]
    exact allowed ps p q a v r code ha hps hQ hw
  exact Concrete.Witness.fair_exact_of_prefix ps p q a v r Proto (includeExec M ex)
    (honestEnv M rfl hk ex (Concrete.Witness.sequential ps p q a v r)) hps hQ hp hq hne

end ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled.Witness
