import ModalDistribution.LowerBound.Recovery.FrozenRecoveryActions
import ModalDistribution.LowerBound.Recovery.FrozenRecoveryProtocol
import ModalDistribution.LowerBound.FiniteHistories.QuorumRounds
import ModalDistribution.LowerBound.HBB4Analysis.LocalHiding

/-! # Exact quorum-only single-proposal witnesses for frozen-row recovery -/

namespace ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete.Witness

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append append_mem append_subset append_sequential_iff)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]
variable (ps : List P) (p q : P) (a v : V) (r : Nat)

def rounds : History P (signature V).EventType := QuorumRounds.history ps p a v (r+3)
def delivery : World P (signature V).EventType :=
  (q,.some ⟨.deliverSlow,[a,v]⟩,(rounds ps p a v r).val)
def history : History P (signature V).EventType :=
  append (rounds ps p a v r) q (.some ⟨.deliverSlow,[a,v]⟩)
def proposal : World P (signature V).EventType := QuorumRounds.event ps p a v 0 p

variable {Q : Set P} {T : Topology (signature V) P} {κ : Correlation (signature V) P}

omit [Nonempty P] in
theorem sequential (b : P) : isSequential b (history ps p q a v r).val :=
  append_sequential_iff.mpr (Layers.sequential _ _ (r+3) b)

omit [Nonempty P] in
theorem proposal_only {w : World P (signature V).EventType}
    (hw : w ∈ (history ps p q a v r).val) {u : V} (he : w.event = .some ⟨.propose,[u]⟩) :
    w = proposal ps p a v ∧ u = v := by
  rcases mem_append.mp hw with rfl | hw
  · cases he
  · obtain ⟨k,_,d,hd,rfl⟩ := (Layers.mem_time _ _ _ _).mp hw
    match k with
    | 0 =>
      have hdp : d = p := by simpa [QuorumRounds.actors] using hd
      refine ⟨hdp ▸ rfl, ?_⟩
      have hs := congrArg Signature.Event.args (MaybeEvent.some.inj he) |>.symm
      simp at hs; exact hs
    | 1 | k+2 => simp [Layers.event,QuorumRounds.label] at he

omit [Nonempty P] in
theorem geometry (hps : ∀ b, b ∈ ps ↔ b ∈ Q) (hp : p ∈ Q) (hq : q ∈ Q) (hne : p ≠ q) :
    UsesOnly Q (delivery ps p q a v r) ∧ HonestCone (delivery ps p q a v r) ∧
      AfterProposal (symbols r).toBase (delivery ps p q a v r) ∧
      worldDepth (delivery ps p q a v r) = r+4 := by
  have actor (k : Nat) : p ∈ QuorumRounds.actors ps p k := by
    by_cases hk : k = 0
    · simp [QuorumRounds.actors,hk]
    · simpa [QuorumRounds.actors,hk] using (hps p).mpr hp
  refine ⟨⟨hq,?_⟩,?_,?_,Layers.height_time _ _ (fun k => ⟨p,actor k⟩) (r+3)⟩
  · intro w hw
    obtain ⟨k,_,d,hd,rfl⟩ := (Layers.mem_time _ _ _ _).mp hw
    by_cases hk : k = 0
    · subst k
      have hdp : d = p := by simpa [QuorumRounds.actors] using hd
      exact hdp ▸ hp
    · exact (hps d).mp (by simpa [QuorumRounds.actors,hk] using hd)
  · intro b
    apply isSequential_of_events_in (H' := (history ps p q a v r).val) ?_ (sequential ps p q a v r b)
    intro w hw _
    rcases mem_cone.mp hw with rfl | hw
    · exact append_mem _ _ _
    · exact append_subset _ _ _ _ hw
  · intro w hw hwq
    refine ⟨proposal ps p a v,?_,v,rfl⟩
    rcases mem_cone.mp hw with rfl | hw
    · exact Layers.event_mem _ _ (by omega) (actor 0)
    · obtain ⟨k,_,d,hd,rfl⟩ := (Layers.mem_time _ _ _ _).mp hw
      have hpos : 0 < k := by
        cases k with
        | zero =>
          have hdp : d = p := by simpa [QuorumRounds.actors] using hd
          exact (hne (hdp.symm.trans hwq)).elim
        | succ k => omega
      exact Layers.event_mem _ _ hpos (actor 0)

/-- For each quorum with a distinct proposer and deliverer, any realization of
these local actions admitting the fully sequential witness prefix has a fair
single-proposal execution attaining depth `(r + 1) + 3` with precisely that
quorum live. The hypothesis on the environment is only about fully sequential
histories on the specified topology and correlation. -/
theorem fair_exact_of_prefix (Proto : Protocol (signature V) P (symbols r).toBase)
    (includePrefix : Local.Hiding.model T κ ∅ (history ps p q a v r) ∈ Proto.executions)
    (admitPrefix : Proto.env (Local.Hiding.model T κ ∅ (history ps p q a v r)))
    (hps : ∀ b, b ∈ ps ↔ b ∈ Q) (hQ : Q ∈ (T a).quorums)
    (hp : p ∈ Q) (hq : q ∈ Q) (hne : p ≠ q) :
    ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ M.learner = T ∧
      corrOf (symbols r).toBase M = κ ∧ (∀ b h, IsLive (symbols r).toBase M b h ↔ b ∈ Q) ∧
      PaddedEcho.HappyCase M a v ∧
      (∃ s ∈ M.history.val, s.event = .some ⟨.propose,[v]⟩ ∧
        ∀ w ∈ M.history.val, ∀ u, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols r).deliverSlow a v) ∧ d.place = q ∧
        UsesOnly Q d ∧ HonestCone d ∧ AfterProposal (symbols r).toBase d ∧
        worldDepth d = (r+1)+3 := by
  let H := history ps p q a v r
  let M₀ := HBB4.Local.Hiding.model T κ ∅ H
  have hk : corrOf (symbols r).toBase M₀ = κ := HBB4.Local.Hiding.model_correlation T κ r _ _
  have hN := includePrefix
  have he := admitPrefix
  obtain ⟨M,hM,hfair,henv,hT,hκ,hLive,hsub,hnew⟩ := Proto.fair_completion M₀ hN he Q
    (fun b _ => sequential ps p q a v r b)
  have hd₀ : delivery ps p q a v r ∈ H.val := append_mem _ _ _
  have hd := hsub _ hd₀
  have hs₀ : proposal ps p a v ∈ H.val := append_subset _ _ _ _
    (Layers.event_mem _ _ (by omega) (by simp [QuorumRounds.actors]))
  have hs := hsub _ hs₀
  have unique {w : World P (signature V).EventType} (hw : w ∈ M.history.val)
      {u : V} (he : w.event = .some ⟨.propose,[u]⟩) : w = proposal ps p a v ∧ u = v := by
    by_cases old : w ∈ H.val
    · exact proposal_only ps p q a v r old he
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
  obtain ⟨only,hon,after,depth⟩ := geometry ps p q a v r hps hp hq hne
  exact ⟨M,hM,henv,hfair,hT,hκ.trans hk,hLive,happy,⟨proposal ps p a v,hs,rfl,
    fun _ hw _ he => (unique hw he).1⟩,delivery ps p q a v r,hd,ofEvent_iff.mpr ⟨rfl,hd⟩,
    rfl,only,hon,after,by omega⟩

end ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete.Witness

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Concrete

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (mem_append)
open FrozenRecovery.Concrete (Action view Own Cert)
open FrozenRecovery.Concrete.Witness (history rounds proposal)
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

end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Concrete

namespace ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete.Witness

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds (signature symbols)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]
variable (ps : List P) (p q : P) (a v : V) (r : Nat)
variable {Q : Set P} {T : Topology (signature V) P} {κ : Correlation (signature V) P}
variable (code : Code V)

theorem fair_exact_of_executions (Proto : Protocol (signature V) P (symbols r).toBase)
    (includeExec : ∀ M : Model (signature V) P, Executions code r M → M ∈ Proto.executions)
    (honestEnv : ∀ M : Model (signature V) P, M.learner = T → corrOf (symbols r).toBase M = κ →
      Executions code r M → (∀ b, isSequential b M.history.val) → Proto.env M)
    (hps : ∀ b, b ∈ ps ↔ b ∈ Q) (hQ : Q ∈ (T a).quorums)
    (hp : p ∈ Q) (hq : q ∈ Q) (hne : p ≠ q) :
    ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ M.learner = T ∧
      corrOf (symbols r).toBase M = κ ∧ (∀ b h, IsLive (symbols r).toBase M b h ↔ b ∈ Q) ∧
      PaddedEcho.HappyCase M a v ∧
      (∃ s ∈ M.history.val, s.event = .some ⟨.propose,[v]⟩ ∧
        ∀ w ∈ M.history.val, ∀ u, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols r).deliverSlow a v) ∧ d.place = q ∧
        UsesOnly Q d ∧ HonestCone d ∧ AfterProposal (symbols r).toBase d ∧
        worldDepth d = (r+1)+3 := by
  let H := history ps p q a v r
  let M₀ := HBB4.Local.Hiding.model T κ ∅ H
  have hk : corrOf (symbols r).toBase M₀ = κ := HBB4.Local.Hiding.model_correlation T κ r _ _
  have hex : Executions code r M₀ := by
    intro w hw
    rw [hk]
    exact HeterogeneousRecovery.Concrete.allowed ps p q a v r (code.uniform r) (Nat.le_refl r) hps hQ hw
  have hN := includeExec M₀ hex
  have he := honestEnv M₀ rfl hk hex (sequential ps p q a v r)
  exact fair_exact_of_prefix ps p q a v r Proto hN he hps hQ hp hq hne

theorem fair_exact (Proto : Protocol (signature V) P (symbols r).toBase)
    (includeExec : ∀ M : Model (signature V) P, Executions code r M → M ∈ Proto.executions)
    (honestEnv : ∀ M : Model (signature V) P, M.learner = T → corrOf (symbols r).toBase M = κ →
      (∀ b, isSequential b M.history.val) → Proto.env M)
    (hps : ∀ b, b ∈ ps ↔ b ∈ Q) (hQ : Q ∈ (T a).quorums)
    (hp : p ∈ Q) (hq : q ∈ Q) (hne : p ≠ q) :
    ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ M.learner = T ∧
      corrOf (symbols r).toBase M = κ ∧ (∀ b h, IsLive (symbols r).toBase M b h ↔ b ∈ Q) ∧
      PaddedEcho.HappyCase M a v ∧
      (∃ s ∈ M.history.val, s.event = .some ⟨.propose,[v]⟩ ∧
        ∀ w ∈ M.history.val, ∀ u, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols r).deliverSlow a v) ∧ d.place = q ∧
        UsesOnly Q d ∧ HonestCone d ∧ AfterProposal (symbols r).toBase d ∧
        worldDepth d = (r+1)+3 :=
  fair_exact_of_executions ps p q a v r code Proto includeExec
    (fun M hT hk _ hseq => honestEnv M hT hk hseq) hps hQ hp hq hne

/-- info: 'ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete.Witness.fair_exact'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fair_exact

end ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete.Witness
