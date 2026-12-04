import ModalDistribution.LowerBound.TopologyDepthSynthesis

/-! # Exact depth two with a realized row loss caused by equivocation

The star has minimal quorums {0,1} and {0,2}. Losing sequentiality of
participant 1 removes the off-diagonal correlations but leaves both diagonal
pairs. The delivery by 2 uses only {0,2}; two silent null worlds of 1 make the
global row depth one. -/

namespace ModalDistribution.LowerBound.TopologyDepth.Star.Exposure

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append)
open HBB4.FrozenRecovery.Concrete (Environment)
open scoped Formula PreHistory

abbrev H := History Participant (Event Value)
abbrev W := World Participant (Event Value)
abbrev Mdl := Model (signature Value) Participant

def κ : Correlation (signature Value) Participant := fun _ h a b => a = b ∨ isSequential 1 h

theorem exposure : HBB4.FrozenRecovery.Concrete.EnvironmentTransfer.ExposureBased κ := by
  intro _ h k seq
  funext a b
  exact propext (or_congr Iff.rfl (seq 1))

theorem corr {M : Mdl} (hk : corrOf (σ Value) M = κ) (w : W) (a b : Value) :
    Correlated M (σ Value).correlationSymb w a b ↔ a = b ∨ isSequential 1 w.time := by
  change corrOf (σ Value) M w.place w.time a b ↔ _
  rw [hk]; rfl

theorem coherent {M : Mdl} (hk : corrOf (σ Value) M = κ) : Coherent (σ Value) M := by
  have mono {w : W} (hw : w.time ⪯ M.history.val) {a b : Value}
      (hc : Correlated M (σ Value).correlationSymb w a b) {t} (ht : t ≪ w) :
      Correlated M (σ Value).correlationSymb t a b := by
    apply (corr hk t a b).mpr
    exact ((corr hk w a b).mp hc).imp id
      (fun hs => Params.isSequential_mono (fun _ hx => accessible_trans hw hx ht) hs)
  refine ⟨?_,?_,?_,?_⟩
  · intro w _ a b h
    exact (corr hk w b a).mpr (((corr hk w a b).mp h).imp Eq.symm id)
  · intro w _ a b c h g
    rcases (corr hk w a b).mp h with rfl | s
    · exact g
    · exact (corr hk w a c).mpr (Or.inr s)
  · intro w hw a b h u hu _; exact mono hw h hu
  · intro w hw a b h u hu; exact mono hw h hu

theorem bound {M : Mdl} (hk : corrOf (σ Value) M = κ) : DepthLE (σ Value) M 1 := by
  classical
  intro l
  obtain ⟨ws,_,_,distinct⟩ := ThyHBB4.maxDepth_attained M (Correlated M (σ Value).correlationSymb) l
  apply Classical.byContradiction
  intro hn
  let n := ThyHBB4.maxDepth M (Correlated M (σ Value).correlationSymb) l
  let i : Fin (n+1) := ⟨0,by omega⟩
  let j : Fin (n+1) := ⟨1,by dsimp [n]; omega⟩
  let k : Fin (n+1) := ⟨2,by dsimp [n]; omega⟩
  have eqrow {s t : Fin (n+1)} (h : isSequential 1 (ws s).time ↔ isSequential 1 (ws t).time) :
      ThyHBB4.correlationRow (Correlated M (σ Value).correlationSymb) l (ws s) =
      ThyHBB4.correlationRow (Correlated M (σ Value).correlationSymb) l (ws t) := by
    funext a
    exact propext (((corr hk _ l a).trans (or_congr Iff.rfl h)).trans (corr hk _ l a).symm)
  have two (A B C : Prop) : (A ↔ B) ∨ (A ↔ C) ∨ (B ↔ C) := by
    by_cases ha : A <;> by_cases hb : B <;> by_cases hc : C <;> simp [ha,hb,hc]
  rcases two (isSequential 1 (ws i).time) (isSequential 1 (ws j).time) (isSequential 1 (ws k).time) with h | h | h
  · exact distinct i j (by change 0 < 1; decide) (eqrow h)
  · exact distinct i k (by change 0 < 2; decide) (eqrow h)
  · exact distinct j k (by change 1 < 2; decide) (eqrow h)

theorem environment_eq : (broadcast κ).env = Environment T κ 0 := by
  funext M
  apply propext
  constructor
  · intro he
    have e : EnvOK (σ Value) M := (environment (fun _ _ => Or.inl rfl) he.1 he.2.1).mp he
    exact ⟨HBB4.env_of_budget _ (B := 1) (fun _ => Nat.le_refl _) M e (coherent he.2.1) (bound he.2.1),he.1,he.2.1⟩
  · intro he
    exact (environment (fun _ _ => Or.inl rfl) he.2.1 he.2.2).mpr he.1.1.correlationSeq

theorem stable : HBB4.Local.Hiding.EnvStable T κ 1 := by
  intro M he ht hk Live H _ keep
  let N := HBB4.Local.Hiding.model T κ Live H
  have hn := HBB4.Local.Hiding.model_correlation T κ 1 Live H
  have seq := ((environment (fun _ _ => Or.inl rfl) ht hk).mpr he.1.correlationSeq).2.2
  exact (environment_eq ▸ (show (broadcast κ).env N from ⟨rfl,hn,keep _ seq⟩)).1

theorem exact_change (a v : Value) :
    ∃ M ∈ (broadcast κ).executions, (broadcast κ).env M ∧ (broadcast κ).fair M ∧
    (∀ p h, IsLive (σ Value) M p h ↔ p ∈ right) ∧ PaddedEcho.HappyCase M a v ∧
    (∃ s ∈ M.history.val, s.event = .some ⟨.propose,[v]⟩ ∧
      ∀ t ∈ M.history.val, ∀ u, t.event = .some ⟨.propose,[u]⟩ → t = s) ∧
    (∀ b : Value, ThyHBB4.maxDepth M (Correlated M (σ Value).correlationSymb) b = 1) ∧
    (∀ (w : W), w.time ⪯ M.history.val → ∀ u, ¬ (⟪w⟫ ⊨[M] (symbols 0).seqEchoes u)) ∧
    ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (σ Value).deliver a v) ∧ d.place = 2 ∧
      UsesOnly right d ∧ HonestCone d ∧ AfterProposal (σ Value) d ∧ worldDepth d = 2 := by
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
  have hr : Rules 0 K := by
    intro t ht E hE
    rcases (mem t).mp ht with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨a,v,rfl,Or.inr ⟨by change (2 : Participant) ≠ 0; decide,s,hsA,rfl,Or.inl ⟨rfl,fun _ h => nomatch h⟩⟩⟩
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
  have e : (broadcast κ).env N := ⟨rfl,PaddedEcho.run_corr ..,seq 0 (Or.inl rfl)⟩
  obtain ⟨M,hM,hf,he,ht,hk,live,sub,new⟩ := (broadcast κ).fair_completion N hr e right seq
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
  refine ⟨M,hM,he,hf,live,?_,⟨s,hs,rfl,fun t ht u hE => (uniq ht hE).1⟩,?_,?_,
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
    have initial := ThyHBB4.endingDepthChain_zero (R := Correlated M (σ Value).correlationSymb)
      (a := b) (M.time_le_of_mem hs)
    have chain := ThyHBB4.endingDepthChain_append (w := finalWorld M 0) initial hs
      (PreHistory.happensBeforeEq_refl _) (by
        intro t h eq
        rcases h with h | rfl
        · exact List.not_mem_nil h
        · have hpos := (corr he.2.1 s b c).mpr (Or.inr (fun _ _ hm => (List.not_mem_nil hm).elim))
          exact ((corr he.2.1 _ b c).mp (Eq.mp (congrFun eq c) hpos)).elim bc fork)
    exact Nat.le_antisymm (bound he.2.1 b) (ThyHBB4.endingDepthChain_le chain)
  · intro w hw u h
    have seq0 := Params.isSequential_mono (PreHistory.subset_of_happensBeforeEq
      (fun _ h => History.subset_of_happensBefore h) hw) he.2.2
    obtain ⟨g,hg,_,hE⟩ := (HBB4.seqEchoes_iff hw u).mp h 0 seq0
    rcases hM g (HBB4.past_mem hw hg) _ hE with ⟨_,hf⟩ | ⟨_,_,hf,_⟩ <;> cases hE.symm.trans hf
  · intro p x y hx hy hxp hyp
    have shape {z} (hz : z ∈ cone d) : z = d ∨ z = s := (mem_cone.mp hz).imp id mem_singleHist.mp
    rcases shape hx with rfl | rfl <;> rcases shape hy with rfl | rfl <;>
      first | exact Or.inr (Or.inr rfl) | exact Or.inr (Or.inl hsA) | exact Or.inl hsA
  · intro t ht htp
    rcases mem_cone.mp ht with rfl | ht
    · exact ⟨s,hsA,v,rfl⟩
    · obtain rfl : t = s := mem_singleHist.mp ht
      exact (by decide : (0 : Participant) ≠ 2) htp |>.elim

theorem realizable (n : Nat) (hn : 2 ≤ n) :
    Synthesis.Realizable (Environment T κ 0) (Synthesis.Within (T := T) n) := by
  refine ⟨broadcast κ,Star.correct κ,Star.hidingCompletion κ,environment_eq,fun _ hf => hf.1,?_⟩
  intro x
  obtain ⟨_,_,_,M,hM,he,hf,_,_,hl,hh,⟨s,hs,_,hp,honly⟩,_,d,hd,hD,hq,ho,hon,ha,dep⟩ :=
    at_depth κ x.learner x.value x.quorum x.quorum_ok x.deliverer x.member n hn
  exact ⟨M,hM,he,hf,hl,hh,⟨s,hs,hp,honly⟩,d,hd,hD,hq,ho,hon,ha,Nat.le_of_eq dep⟩

/-- The exact synthesis criterion evaluates to two on a genuinely positive,
exposure-based instance. -/
theorem optimum_two : Synthesis.first (Environment T κ 0) T 4 = some 2 := by
  have fixed (M : Mdl) (he : Environment T κ 0 M) := he.2
  obtain ⟨n,eq,_,yes,minimal⟩ := Synthesis.first_spec T κ (Environment T κ 0) fixed 4
    (realizable 4 (by decide))
  have upper := minimal 2 (realizable 2 (by decide))
  let x : Synthesis.Target T :=
    ⟨(0 : Value),(0 : Value),right,⟨Or.inl rfl,Or.inr (Or.inr rfl)⟩,2,Or.inr rfl,
      ⟨0,Or.inl rfl,by decide⟩⟩
  obtain ⟨_,_,_,_,_,all⟩ := yes
  obtain ⟨_,_,_,_,_,_,_,d,_,_,_,_,_,ha,dep⟩ := all x
  have lower := Nat.le_trans (after_lower ha) dep
  have same : n = 2 := by omega
  rwa [same] at eq

end ModalDistribution.LowerBound.TopologyDepth.Star.Exposure
