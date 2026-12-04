import ModalDistribution.LowerBound.Clocks.ClockHBB4Completion
import ModalDistribution.LowerBound.FiniteHistories.QuorumRounds

/-! # Original HBB4 attains the matching hiding clock threshold -/
namespace ModalDistribution.LowerBound.HBB4.Clock
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open scoped Formula PreHistory
open HidingClockExclusion.Finite (Sig T Q κ)

 theorem completion (B : Nat) (hB : 1 ≤ B) : Completion (symbols B) T (κ (B+4)) := by
  intro M hb he hT hκ Live hlive
  obtain ⟨M',hb',hf',he',hT',hκ',hlive',hsub,hnew⟩ := Construction.hiding_extension B hB
    PaddedEcho.Clock.participants PaddedEcho.Clock.participants_all PaddedEcho.Clock.values PaddedEcho.Clock.values_all
    M hb he hT hκ Live Set.univ hlive (by intros; trivial) (by intros; trivial)
  exact ⟨M',hb',hf',he',hT',hκ',hlive',hsub,
    fun w hw hn => ⟨(hnew w hw hn).1,(hnew w hw hn).2.1⟩⟩

noncomputable def protocol (B : Nat) (hB : 1 ≤ B) : Protocol Sig (Fin 4) (symbols B).toBase :=
  hbb4Protocol (symbols B) (Stable.Construction.distinct_symbols B) T (κ (B+4)) (completion B hB)

 theorem correct (B : Nat) (hB : 1 ≤ B) : (protocol B hB).Correct :=
  hbb4Protocol_correct (symbols B) (Stable.Construction.distinct_symbols B) T (κ (B+4)) (completion B hB)

 theorem hiding_completion (B : Nat) (hB : 1 ≤ B) : (protocol B hB).HidingCompletion := by
  intro M hb he Live Vis hlive hdown hvis
  obtain ⟨M',hb',hf',he',hT',hκ',hlive',hsub,hnew⟩ := Construction.hiding_extension B hB
    PaddedEcho.Clock.participants PaddedEcho.Clock.participants_all PaddedEcho.Clock.values PaddedEcho.Clock.values_all
    M hb he.1 he.2.1 he.2.2 Live Vis hlive hdown hvis
  exact ⟨M',hb',hf',⟨he',hT'.trans he.2.1,hκ'.trans he.2.2⟩,
    hT',hκ',hlive',hsub,fun w hw hn => ⟨(hnew w hw hn).1,(hnew w hw hn).2.2⟩⟩

namespace Witness
open Stable.Construction (append mem_append append_mem append_subset append_sequential_iff)

abbrev voters : List (Fin 4) := [0,1]

def rounds (B : Nat) (v : Fin 2) : History (Fin 4) Sig.EventType :=
  QuorumRounds.history voters (0 : Fin 4) (0 : Fin 2) v (B+3)

def history (B : Nat) (v : Fin 2) : History (Fin 4) Sig.EventType :=
  append (rounds B v) (1 : Fin 4) (.some ⟨.deliverSlow,[(0 : Fin 2),v]⟩)

def delivery (B : Nat) (v : Fin 2) : World (Fin 4) Sig.EventType :=
  ((1 : Fin 4),.some ⟨.deliverSlow,[(0 : Fin 2),v]⟩,(rounds B v).val)

def proposal (v : Fin 2) : World (Fin 4) Sig.EventType :=
  QuorumRounds.event voters (0 : Fin 4) (0 : Fin 2) v 0 (0 : Fin 4)

 theorem voters_Q (p : Fin 4) : p ∈ voters ↔ p ∈ Q := by
  change p ∈ [(0 : Fin 4),1] ↔ p = 0 ∨ p = 1
  simp

 theorem quorum : Q ∈ (T (0 : Fin 2)).quorums :=
  (PaddedEcho.Clock.principal 0 Q).mpr (fun _ h => h)

 theorem certificate (B : Nat) (v : Fin 2) :
    HasCert T (0 : Fin 2) (delivery B v) ⟨.vote B,[(0 : Fin 2),v]⟩ := by
  refine ⟨Q,quorum,fun p hp => ?_⟩
  exact ⟨QuorumRounds.event voters (0 : Fin 4) (0 : Fin 2) v (B+2) p,
    Layers.event_mem _ _ (by omega) (by
      change p ∈ QuorumRounds.actors voters 0 (B+2)
      rw [QuorumRounds.actors,if_neg (by omega)]
      exact (voters_Q p).mpr hp),rfl,rfl⟩

 theorem sequential (B : Nat) (v : Fin 2) (p : Fin 4) :
    isSequential (Event := Sig.EventType) p (history B v).val :=
  append_sequential_iff.mpr (Layers.sequential _ _ (B+3) p)

 theorem backward (B : Nat) (v : Fin 2) :
    BackwardRules (Construction.model B ∅ (history B v)) (symbols B) := by
  have hb : BackwardRules (Construction.model B ∅ (rounds B v)) (symbols B) :=
    QuorumRounds.backward voters (0 : Fin 4) (0 : Fin 2) v voters_Q quorum B _ rfl rfl
  apply Stable.Construction.backward_of_local
  intro w hw
  rw [show corrOf (symbols B).toBase (Construction.model B ∅ (history B v)) = κ (B+4)
    from Construction.model_correlation B _ _]
  rcases mem_append.mp hw with rfl | hw
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro u hE; cases hE
    · intro l u hE; cases hE
    · intro l u n hE; cases hE
    · intro l u hE
      have hu : (0 : Fin 2) = l ∧ v = u := by
        have hs := congrArg Signature.Event.args (MaybeEvent.some.inj hE)
        simp at hs
        exact hs
      obtain ⟨rfl,rfl⟩ := hu
      exact certificate B v
    · intro l u hE; cases hE
    · intro u z hE; cases hE
    · intro l b u z n hE; cases hE
  · have hlocal := Stable.Construction.local_of_backward hb hw
    rw [Construction.model_correlation] at hlocal
    exact hlocal

 theorem depth (B : Nat) (v : Fin 2) : worldDepth (delivery B v) = B+4 := by
  change PreHistory.height (QuorumRounds.time voters (0 : Fin 4) (0 : Fin 2) v (B+3)) = B+4
  apply Layers.height_time
  intro k
  refine ⟨(0 : Fin 4),?_⟩
  change (0 : Fin 4) ∈ QuorumRounds.actors voters 0 k
  by_cases hk : k = 0
  · simp [QuorumRounds.actors,hk]
  · simp [QuorumRounds.actors,hk,voters]

 theorem only (B : Nat) (v : Fin 2) : UsesOnly Q (delivery B v) := by
  refine ⟨Or.inr rfl,?_⟩
  intro t ht
  obtain ⟨k,_,p,hp,rfl⟩ := (Layers.mem_time _ _ _ _).mp ht
  change p ∈ Q
  by_cases hk : k = 0
  · subst k
    have hp0 : p = (0 : Fin 4) := by simpa [QuorumRounds.actors] using hp
    replace hp := hp0
    subst p
    exact Or.inl rfl
  · exact (voters_Q p).mp (by simpa only [QuorumRounds.actors,if_neg hk] using hp)

 theorem after (B : Nat) (v : Fin 2) : AfterProposal (symbols B).toBase (delivery B v) := by
  intro t ht htp
  refine ⟨proposal v,?_,v,rfl⟩
  rcases mem_cone.mp ht with rfl | ht
  · exact Layers.event_mem _ _ (by omega) (by simp [QuorumRounds.actors])
  · obtain ⟨k,_,p,hp,rfl⟩ := (Layers.mem_time _ _ _ _).mp ht
    have hk : 0 < k := by
      by_cases hk : k = 0
      · subst k
        have hp0 : p = 0 := by simpa [QuorumRounds.actors] using hp
        have hp1 : p = (1 : Fin 4) := htp
        have h01 : (0 : Fin 4) = 1 := hp0.symm.trans hp1
        exact (by decide : (0 : Fin 4) ≠ 1) h01 |>.elim
      · omega
    exact Layers.event_mem _ _ hk (by simp [QuorumRounds.actors])

 theorem proposals (B : Nat) (v : Fin 2) {t : World (Fin 4) Sig.EventType}
    (ht : t ∈ (history B v).val) {u : Fin 2}
    (he : t.event = .some ⟨.propose,[u]⟩) : u = v := by
  rcases mem_append.mp ht with rfl | ht
  · cases he
  · obtain ⟨k,_,p,_,rfl⟩ := (Layers.mem_time _ _ _ _).mp ht
    match k with
    | 0 =>
      have hs := congrArg Signature.Event.args (MaybeEvent.some.inj he) |>.symm
      simp at hs; exact hs
    | 1 | k+2 => simp [Layers.event,QuorumRounds.label] at he

end Witness

 theorem fair_exact (B : Nat) (hB : 1 ≤ B) (v : Fin 2) :
    ∃ M ∈ (protocol B hB).executions, (protocol B hB).env M ∧ (protocol B hB).fair M ∧
      PaddedEcho.HappyCase M (0 : Fin 2) v ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols B).deliverSlow (0 : Fin 2) v) ∧
        UsesOnly Q d ∧ HonestCone d ∧ AfterProposal (symbols B).toBase d ∧ worldDepth d = B+4 := by
  let H := Witness.history B v
  let M₀ := Construction.model B ∅ H
  let Proto := protocol B hB
  have hb : M₀ ∈ Proto.executions := Witness.backward B v
  have henv : Proto.env M₀ := by
    refine ⟨Clock.environment hB hb rfl (Construction.model_correlation B _ _) ?_,rfl,
      Construction.model_correlation B _ _⟩
    exact ⟨(0 : Fin 4),Or.inl rfl,Witness.sequential B v 0⟩
  obtain ⟨M,hM,hfair,he,hT,hκ,hlive,hsub,hnew⟩ := Proto.fair_completion M₀ hb henv Q
    (fun p _ => Witness.sequential B v p)
  let d := Witness.delivery B v
  have hd₀ : d ∈ H.val := Stable.Construction.append_mem _ _ _
  have hd := hsub d hd₀
  have hsH : Witness.proposal v ∈ H.val := Stable.Construction.append_subset _ _ _ _
    (Layers.event_mem _ _ (by omega) (by simp [QuorumRounds.actors]))
  have hsM := hsub _ hsH
  have hHappy : PaddedEcho.HappyCase M (0 : Fin 2) v := by
    refine ⟨⟨Q,?_,fun p hp => (hlive p _).mpr hp⟩,⟨v,⟨Witness.proposal v,hsM,
      ofEvent_iff.mpr ⟨rfl,hsM⟩⟩,?_⟩,?_⟩
    · rw [hT]
      exact Witness.quorum
    · intro u hu
      obtain ⟨t,ht,hte⟩ := hu
      have ht₀ : t ∈ H.val := by
        apply Classical.byContradiction
        intro hn
        exact (hnew t ht hn).2 u (ofEvent_iff.mp hte).1
      exact Witness.proposals B v ht₀ (ofEvent_iff.mp hte).1
    · let e := QuorumRounds.event Witness.voters (0 : Fin 4) (0 : Fin 2) v 1 (0 : Fin 4)
      have he₀ : e ∈ H.val := Stable.Construction.append_subset _ _ _ _
        (Layers.event_mem _ _ (by omega) (by simp [QuorumRounds.actors,Witness.voters]))
      have heM := hsub e he₀
      exact ⟨e,heM,(hlive 0 _).mpr (Or.inl rfl),⟨Witness.proposal v,
        Layers.event_mem _ _ (by omega) (by simp [QuorumRounds.actors]),ofEvent_iff.mpr ⟨rfl,hsM⟩⟩⟩
  refine ⟨M,hM,he,hfair,hHappy,d,hd,ofEvent_iff.mpr ⟨rfl,hd⟩,
    Witness.only B v,?_,Witness.after B v,Witness.depth B v⟩
  intro p
  apply isSequential_of_events_in (H' := H.val) ?_ (Witness.sequential B v p)
  intro t ht _
  rcases mem_cone.mp ht with rfl | ht
  · exact hd₀
  · exact H.time_subset hd₀ t ht

/-- info: 'ModalDistribution.LowerBound.HBB4.Clock.completion'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms completion

/-- info: 'ModalDistribution.LowerBound.HBB4.Clock.correct'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correct

/-- info: 'ModalDistribution.LowerBound.HBB4.Clock.hiding_completion'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hiding_completion

/-- info: 'ModalDistribution.LowerBound.HBB4.Clock.fair_exact'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fair_exact

end ModalDistribution.LowerBound.HBB4.Clock
