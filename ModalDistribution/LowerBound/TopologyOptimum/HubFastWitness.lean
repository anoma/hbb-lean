import ModalDistribution.LowerBound.TopologyOptimum.HubFastProtocol
import ModalDistribution.LowerBound.TopologyOptimum.TopologyDepthSynthesis

/-! # Depth-two witnesses for fast-enabled compulsory-hub broadcast

The same protocol admits the depth-two slow witness for every protected
learner, arbitrary application value, quorum and designated deliverer. Proper
quorums cannot meet the fast guard; with everybody live, the completed witness
has actual fast deliveries as well.
-/

namespace ModalDistribution.LowerBound.HubFast

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append append_subset append_mem append_sequential_iff)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

def GoodExecution (Proto : Protocol (signature V) P (base V)) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (Q : Set P) (p q : P) (l v : V) : Prop :=
  ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ M.learner = T ∧ corrOf (base V) M = κ ∧
    (∀ k h, IsLive (base V) M k h ↔ k ∈ Q) ∧ PaddedEcho.HappyCase M l v ∧
    (∃ s ∈ M.history.val, s.place = p ∧ s.event = .some ⟨.propose,[v]⟩ ∧
      ∀ t ∈ M.history.val, ∀ u, t.event = .some ⟨.propose,[u]⟩ → t = s) ∧
    (∀ t ∈ M.history.val, t.place ∈ Q) ∧
    ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (base V).deliver l v) ∧ d.place = q ∧ UsesOnly Q d ∧
      HonestCone d ∧ AfterProposal (base V) d ∧ worldDepth d = 2

theorem good_two (T : Topology (signature V) P) (κ : Correlation (signature V) P) (hub : P)
    (ps : List P) (allP : ∀ p, p ∈ ps) (ls : List V)
    (l v : V) (hl : l ∈ ls) (Q : Set P) (hQ : Q ∈ (T l).quorums)
    (p q : P) (hp : p ∈ Q) (hq : q ∈ Q) (hpq : p ≠ q) (role : p = hub ∨ q = hub) :
    GoodExecution (protocol T κ hub ps allP ls) T κ Q p q l v := by
  let S := singleHist p (.some (⟨.propose,[v]⟩ : Event V))
  let s : World P (Event V) := (p,.some ⟨.propose,[v]⟩,.mk [])
  let H := append S q (.some ⟨.deliverSlow,[l,v]⟩)
  let d : World P (Event V) := (q,.some ⟨.deliverSlow,[l,v]⟩,S.val)
  have hs : s ∈ S.val := mem_singleHist.mpr rfl
  have hd : d ∈ H.val := append_mem _ _ _
  have seq (k : P) : isSequential k H.val := by
    apply append_sequential_iff.mpr
    intro x y hx hy _ _
    exact Or.inr (Or.inr ((mem_singleHist.mp hx).trans (mem_singleHist.mp hy).symm))
  have hr : Rules hub ls H := by
    intro t ht E hE
    rcases mem_append.mp ht with rfl | ht
    · refine Or.inr ⟨.slow l v,rfl,hl,?_⟩
      rcases role with h | h
      · exact Or.inr ⟨fun hh => hpq (h.trans hh.symm),s,hs,h,Or.inl ⟨rfl,fun u hu => nomatch hu⟩⟩
      · refine Or.inl ⟨h,⟨s,hs,rfl⟩,?_⟩
        rintro u ⟨t₀,ht₀,htok⟩
        obtain rfl : t₀ = s := mem_singleHist.mp ht₀
        exact (hpq (htok.1.trans h.symm)).elim
    · obtain rfl : t = s := mem_singleHist.mp ht
      exact Or.inl ⟨v,rfl⟩
  let M₀ := PaddedEcho.run T κ ∅ H
  let Proto := protocol T κ hub ps allP ls
  have he : Proto.env M₀ := ⟨rfl,PaddedEcho.run_corr _ _ _ _,seq hub⟩
  obtain ⟨M,hM,hf,heM,hT,hκ,hL,hsub,hnew⟩ :=
    Proto.fair_completion M₀ hr he Q (fun k _ => seq k)
  have hsM := hsub s (append_subset _ _ _ s hs)
  have hdM := hsub d hd
  have uniq {w : World P (Event V)} (hw : w ∈ M.history.val) {u : V}
      (hu : w.event = .some ⟨.propose,[u]⟩) : w = s ∧ u = v := by
    by_cases old : w ∈ H.val
    · rcases mem_append.mp old with rfl | h
      · cases hu
      · obtain rfl : w = s := mem_singleHist.mp h
        exact ⟨rfl,by have hs := (congrArg Signature.Event.args (MaybeEvent.some.inj hu)).symm; simp at hs; exact hs⟩
    · exact ((hnew w hw old).2 u hu).elim
  have inQ : ∀ t ∈ H.val, t.place ∈ Q := by
    intro t ht
    rcases mem_append.mp ht with rfl | ht
    · exact hq
    · exact (mem_singleHist.mp ht) ▸ hp
  refine ⟨M,hM,heM,hf,hT,hκ.trans he.2.1,hL,?_,⟨s,hsM,rfl,rfl,
    fun w hw u hu => (uniq hw hu).1⟩,?_,d,hdM,ofEvent_iff.mpr ⟨rfl,hdM⟩,rfl,
    ⟨hq,fun t ht => (mem_singleHist.mp ht) ▸ hp⟩,?_,?_,rfl⟩
  · refine ⟨⟨Q,hT ▸ hQ,fun k hk => (hL k _).mpr hk⟩,
      ⟨v,⟨s,hsM,ofEvent_iff.mpr ⟨rfl,hsM⟩⟩,?_⟩,d,hdM,(hL q _).mpr hq,
      s,hs,ofEvent_iff.mpr ⟨rfl,hsM⟩⟩
    rintro u ⟨w,hw,hu⟩
    exact (uniq hw (ofEvent_iff.mp hu).1).2
  · intro t ht
    by_cases hold : t ∈ H.val
    · exact inQ t hold
    · exact (hnew t ht hold).1
  · intro k
    apply isSequential_of_events_in (H' := H.val) _ (seq k)
    intro t ht _
    rcases mem_cone.mp ht with rfl | ht
    · exact hd
    · exact H.time_subset hd t ht
  · intro t ht htp
    rcases mem_cone.mp ht with rfl | ht
    · exact ⟨s,hs,v,rfl⟩
    · obtain rfl : t = s := mem_singleHist.mp ht
      exact (hpq htp).elim

theorem quorum_two (T : Topology (signature V) P) (κ : Correlation (signature V) P) (hub : P)
    (every : ∀ l Q, Q ∈ (T l).quorums → hub ∈ Q)
    (ps : List P) (allP : ∀ p, p ∈ ps) (ls : List V)
    (l v : V) (hl : l ∈ ls) (Q : Set P) (hQ : Q ∈ (T l).quorums)
    (q k : P) (hq : q ∈ Q) (hk : k ∈ Q) (hne : k ≠ q) :
    ∃ p ∈ Q, p ≠ q ∧ GoodExecution (protocol T κ hub ps allP ls) T κ Q p q l v := by
  by_cases h : q = hub
  · exact ⟨k,hk,hne,good_two T κ hub ps allP ls l v hl Q hQ k q hk hq hne (Or.inr h)⟩
  · exact ⟨hub,every l Q hQ,Ne.symm h,good_two T κ hub ps allP ls l v hl Q hQ hub q
      (every l Q hQ) hq (Ne.symm h) (Or.inl rfl)⟩

theorem within_two (T : Topology (signature V) P) (κ : Correlation (signature V) P) (hub : P)
    (every : ∀ l Q, Q ∈ (T l).quorums → hub ∈ Q)
    (ps : List P) (allP : ∀ p, p ∈ ps) (ls : List V)
    (x : TopologyDepth.Synthesis.Target T) (hx : x.learner ∈ ls) :
    ∃ M ∈ (protocol T κ hub ps allP ls).executions,
      (protocol T κ hub ps allP ls).env M ∧ (protocol T κ hub ps allP ls).fair M ∧
      TopologyDepth.Synthesis.Within 2 x M := by
  obtain ⟨k,hk,hne⟩ := x.other
  obtain ⟨p,hp,hpq,M,hr,he,hf,_,_,live,happy,⟨s,hs,_,hS,only⟩,_,
      d,hd,hD,hq,honly,hhon,ha,hdepth⟩ :=
    quorum_two T κ hub every ps allP ls x.learner x.value hx x.quorum x.quorum_ok
      x.deliverer k x.member hk hne
  exact ⟨M,hr,he,hf,live,happy,⟨s,hs,hS,only⟩,d,hd,hD,hq,honly,hhon,ha,Nat.le_of_eq hdepth⟩

theorem no_fast_on_proper_quorum {M : Model (signature V) P} {Q : Set P}
    (authors : ∀ t ∈ M.history.val, t.place ∈ Q) {r : P} (hr : r ∉ Q)
    {w : World P (Event V)} (hw : w.time ⪯ M.history.val) (v : V) :
    ¬ (⟪w⟫ ⊨[M] (symbols 0).seqEchoes v) := by
  intro h
  have none : ∀ t ∈ w.time, t.place ≠ r := by
    intro t ht heq
    exact hr (heq ▸ authors t (HBB4.past_mem hw ht))
  have seq : isSequential r w.time := by
    intro s t hs _ hsp _
    exact (none s hs hsp).elim
  obtain ⟨t,ht,htp,_⟩ := (HBB4.seqEchoes_iff hw v).mp h r seq
  exact none t ht htp

theorem combined (T : Topology (signature V) P) (κ : Correlation (signature V) P) (hub : P)
    (every : ∀ l Q, Q ∈ (T l).quorums → hub ∈ Q)
    (ps : List P) (allP : ∀ p, p ∈ ps) (ls : List V) :
    let Proto := protocol T κ hub ps allP ls
    HBB4.Local.CorrectOn Proto (fun l => l ∈ ls) ∧
    Proto.HidingCompletion ∧
    HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (r := 0) Proto (fun l => l ∈ ls) ∧
    (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (base V).liveSymb) ∧
    ∀ x : TopologyDepth.Synthesis.Target T, x.learner ∈ ls →
      ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ TopologyDepth.Synthesis.Within 2 x M :=
  ⟨correct T κ hub every ps allP ls,hidingCompletion T κ hub ps allP ls,
    fastGuarantees T κ hub every ps allP ls,fun _ hf => hf.1,
    within_two T κ hub every ps allP ls⟩

end ModalDistribution.LowerBound.HubFast
