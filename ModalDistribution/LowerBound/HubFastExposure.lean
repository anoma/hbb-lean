import ModalDistribution.LowerBound.HubFastStar
import ModalDistribution.LowerBound.TopologyDepthExposure

/-! # The fast-enabled hub protocol on the positive-exposure star

Diagonal pairs remain correlated; off-diagonal pairs remain correlated exactly
while participant 1 is sequential. The original standard budget-one environment
equals the hub protocol's environment. An explicit good execution realizes one
row change while retaining an honest depth-two slow delivery through {0,2}.
-/

namespace ModalDistribution.LowerBound.HubFast.Exposure

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append)
open HBB4.FrozenRecovery.Concrete (Environment)
open scoped Formula PreHistory

abbrev Participant := TopologyDepth.Star.Participant
abbrev Value := TopologyDepth.Star.Value
abbrev T := TopologyDepth.Star.T
abbrev κ := TopologyDepth.Star.Exposure.κ
abbrev right := TopologyDepth.Star.right
abbrev ps := TopologyDepth.Star.ps
abbrev H := History Participant (Event Value)
abbrev W := World Participant (Event Value)

abbrev broadcast (ls : List Value) := protocol T κ 0 ps TopologyDepth.Star.allP ls

theorem environment_eq (ls : List Value) : (broadcast ls).env = Environment T κ 0 :=
  TopologyDepth.Star.Exposure.environment_eq

theorem combined (ls : List Value) :
    HBB4.Local.CorrectOn (broadcast ls) (fun l => l ∈ ls) ∧
    (broadcast ls).HidingCompletion ∧
    HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (r := 0) (broadcast ls) (fun l => l ∈ ls) ∧
    (broadcast ls).env = Environment T κ 0 ∧
    (∀ M, (broadcast ls).fair M → M ⊨ᵀ ThyLive (base Value).liveSymb) ∧
    ∀ x : TopologyDepth.Synthesis.Target T, x.learner ∈ ls →
      ∃ M ∈ (broadcast ls).executions, Environment T κ 0 M ∧
        (broadcast ls).fair M ∧ TopologyDepth.Synthesis.Within 2 x M := by
  obtain ⟨hc,hh,hf,hn,hgood⟩ := HubFast.combined T κ 0 (fun _ _ h => h.1) ps TopologyDepth.Star.allP ls
  refine ⟨hc,hh,hf,environment_eq ls,hn,?_⟩
  intro x hx
  obtain ⟨M,hm,he,hfair,hx⟩ := hgood x hx
  exact ⟨M,hm,environment_eq ls ▸ he,hfair,hx⟩

theorem exact_change (ls : List Value) (a v : Value) (ha : a ∈ ls) :
    ∃ M ∈ (broadcast ls).executions, Environment T κ 0 M ∧ (broadcast ls).fair M ∧
    (∀ p h, IsLive (base Value) M p h ↔ p ∈ right) ∧ PaddedEcho.HappyCase M a v ∧
    (∃ s ∈ M.history.val, s.event = .some ⟨.propose,[v]⟩ ∧
      ∀ t ∈ M.history.val, ∀ u, t.event = .some ⟨.propose,[u]⟩ → t = s) ∧
    (∀ b : Value, ThyHBB4.maxDepth M (Correlated M (base Value).correlationSymb) b = 1) ∧
    ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (base Value).deliver a v) ∧ d.place = 2 ∧
      UsesOnly right d ∧ HonestCone d ∧ AfterProposal (base Value) d ∧ worldDepth d = 2 := by
  let A := singleHist (0 : Participant) (.some (⟨.propose,[v]⟩ : Event Value))
  let s : W := (0,.some ⟨.propose,[v]⟩,.mk [])
  let d : W := (2,.some ⟨.deliverSlow,[a,v]⟩,A.val)
  let b₀ : W := (1,†,.mk [])
  let b₁ : W := (1,†,A.val)
  let K := unionHist (append A 2 d.event) (unionHist (singleHist 1 †) (append A 1 †))
  have mem (t : W) : t ∈ K.val ↔ t = d ∨ t = s ∨ t = b₀ ∨ t = b₁ := by
    simp only [K,A,mem_unionHist,mem_append,mem_singleHist]
    change (t = d ∨ t = s) ∨ t = b₀ ∨ t = b₁ ∨ t = s ↔ _
    constructor
    · rintro ((h | h) | h | h | h) <;> simp [h]
    · rintro (h | h | h | h) <;> simp [h]
  have hsA : s ∈ A.val := mem_singleHist.mpr rfl
  have hr : Rules 0 ls K := by
    intro t ht E hE
    rcases (mem t).mp ht with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨.slow a v,rfl,ha,Or.inr
        ⟨by change (2 : Participant) ≠ 0; decide,s,hsA,rfl,Or.inl ⟨rfl,fun _ h => nomatch h⟩⟩⟩
    · exact Or.inl ⟨v,rfl⟩
    · cases hE
    · cases hE
  have seq (p : Participant) (hp : p ∈ right) : isSequential p K.val := by
    have ex : p ≠ 1 := by rcases hp with h | h <;> rw [h] <;> decide
    intro t u ht hu htp hup
    rcases (mem t).mp ht with rfl | rfl | rfl | rfl <;>
      rcases (mem u).mp hu with rfl | rfl | rfl | rfl <;>
      first | exact Or.inr (Or.inr rfl) | exact (ex htp.symm).elim | exact (ex hup.symm).elim |
        exact (by decide : (0 : Participant) ≠ 2) (htp.trans hup.symm) |>.elim |
        exact (by decide : (2 : Participant) ≠ 0) (htp.trans hup.symm) |>.elim
  let N := PaddedEcho.run T κ ∅ K
  have e : (broadcast ls).env N := ⟨rfl,PaddedEcho.run_corr ..,seq 0 (Or.inl rfl)⟩
  obtain ⟨M,hM,hf,he,ht,hk,live,sub,new⟩ := (broadcast ls).fair_completion N hr e right seq
  have hs := sub s ((mem s).mpr (Or.inr (Or.inl rfl)))
  have hd := sub d ((mem d).mpr (Or.inl rfl))
  have uniq {t : W} (ht : t ∈ M.history.val) {u : Value} (hE : t.event = .some ⟨.propose,[u]⟩) :
      t = s ∧ u = v := by
    by_cases hold : t ∈ K.val
    · rcases (mem t).mp hold with rfl | rfl | rfl | rfl
      · cases hE
      · exact ⟨rfl,by have hs := (congrArg Signature.Event.args (MaybeEvent.some.inj hE)).symm; simp at hs; exact hs⟩
      · cases hE
      · cases hE
    · exact ((new t ht hold).2 u hE).elim
  have fork : ¬ isSequential 1 M.history.val := by
    intro sq
    rcases sq b₀ b₁ (sub _ ((mem _).mpr (Or.inr (Or.inr (Or.inl rfl)))))
      (sub _ ((mem _).mpr (Or.inr (Or.inr (Or.inr rfl))))) rfl rfl with h | h | h
    · have bad : (1 : Participant) = 0 := congrArg World.place (mem_singleHist.mp h)
      contradiction
    · exact List.not_mem_nil h
    · exact (by decide : (0 : Nat) ≠ 1) (congrArg (fun w : W => w.time.toList.length) h)
  refine ⟨M,hM,environment_eq ls ▸ he,hf,live,?_,
    ⟨s,hs,rfl,fun t ht u hE => (uniq ht hE).1⟩,?_,
    d,hd,ofEvent_iff.mpr ⟨rfl,hd⟩,rfl,⟨Or.inr rfl,fun t ht =>
      (mem_singleHist.mp ht) ▸ (show (0 : Participant) ∈ right from Or.inl rfl)⟩,?_,?_,rfl⟩
  · refine ⟨⟨right,?_,fun _ hp => (live _ _).mpr hp⟩,
      ⟨v,⟨s,hs,ofEvent_iff.mpr ⟨rfl,hs⟩⟩,?_⟩,d,hd,(live _ _).mpr (Or.inr rfl),
      s,hsA,ofEvent_iff.mpr ⟨rfl,hs⟩⟩
    · rw [ht]; exact ⟨Or.inl rfl,Or.inr (Or.inr rfl)⟩
    · rintro u ⟨t,ht,hE⟩; exact (uniq ht (ofEvent_iff.mp hE).1).2
  · intro b
    let c : Value := if b = 0 then 1 else 0
    have bc : b ≠ c := by by_cases h : b = 0 <;> simp [c,h]
    have initial := ThyHBB4.endingDepthChain_zero (R := Correlated M (base Value).correlationSymb)
      (a := b) (M.time_le_of_mem hs)
    have chain := ThyHBB4.endingDepthChain_append (w := finalWorld M 0) initial hs
      (PreHistory.happensBeforeEq_refl _) (by
        intro t h eq
        rcases h with h | rfl
        · exact List.not_mem_nil h
        · have hpos := TopologyDepth.Star.Exposure.corr he.2.1 s b c |>.mpr
            (Or.inr (fun _ _ hm => (List.not_mem_nil hm).elim))
          exact ((TopologyDepth.Star.Exposure.corr he.2.1 _ b c).mp
            (Eq.mp (congrFun eq c) hpos)).elim bc fork)
    exact Nat.le_antisymm (TopologyDepth.Star.Exposure.bound he.2.1 b) (ThyHBB4.endingDepthChain_le chain)
  · intro p x y hx hy hxp hyp
    have shape {z} (hz : z ∈ cone d) : z = d ∨ z = s := (mem_cone.mp hz).imp id mem_singleHist.mp
    rcases shape hx with rfl | rfl <;> rcases shape hy with rfl | rfl <;>
      first | exact Or.inr (Or.inr rfl) | exact Or.inr (Or.inl hsA) | exact Or.inl hsA
  · intro t ht htp
    rcases mem_cone.mp ht with rfl | ht
    · exact ⟨s,hsA,v,rfl⟩
    · obtain rfl : t = s := mem_singleHist.mp ht
      exact (by decide : (0 : Participant) ≠ 2) htp |>.elim

/-- info: 'ModalDistribution.LowerBound.HubFast.Exposure.exact_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_change

end ModalDistribution.LowerBound.HubFast.Exposure
