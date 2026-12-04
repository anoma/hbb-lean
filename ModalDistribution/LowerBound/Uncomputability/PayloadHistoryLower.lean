import ModalDistribution.LowerBound.Uncomputability.PayloadHistoryClock
import ModalDistribution.LowerBound.TopologyOptimum.TopologyDepthSynthesis

/-! # Protocol-independent bounds for the delivery-invariant clock

Two shallow target cones are joined through hiding completion. Auxiliary
evidence authored by participant three is retained outside both measured cones.
Its extension is justified by the supplied protocol-level padding operation.
The argument requires no fairness or environment test for its two input
executions: their honest cones supply the needed valid intermediate models.
-/

namespace ModalDistribution.LowerBound.PayloadHistoryClock.Lower

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open scoped Formula PreHistory
open InvariantHistoryOptimality (no_trigger_of_no_two cone_pasts_no_trigger principal)

def model (E : Past → Prop) (h : H) (L : Set P) : Mdl := PaddedEcho.run T (κ E) L h

theorem model_corr (E : Past → Prop) (h : H) (L : Set P) :
    corrOf σ (model E h L) = κ E := PaddedEcho.run_corr ..

theorem core_corr {E : Past → Prop} {M : Mdl} (hk : corrOf σ M = κ E)
    (clock : K E M.history.val) (p : P) (a b : V) (ha : Core a) (hb : Core b) :
    Correlated M σ.correlationSymb (finalWorld M p) a b :=
  (corr hk _ a b).mpr (Or.inr ⟨ha,hb,clock⟩)

theorem crossing (E : Past → Prop)
    (mono : ∀ {h k : Past}, h ⊆ k → E h → E k) (Proto : Protocol Sig P σ)
    (correct : Proto.Correct) (hide : Proto.HidingCompletion) (env : Proto.env = standard E)
    {M0 M1 : Mdl} (exec0 : M0 ∈ Proto.executions) (exec1 : M1 ∈ Proto.executions)
    (top0 : M0.learner = T) (top1 : M1.learner = T)
    (corr0 : corrOf σ M0 = κ E) (corr1 : corrOf σ M1 = κ E)
    (C0 C1 : H) (sub0 : C0.val ⊆ M0.history.val) (sub1 : C1.val ⊆ M1.history.val)
    {d0 d1 : W} (mem0 : d0 ∈ C0.val) (mem1 : d1 ∈ C1.val)
    {v0 v1 : V} (del0 : ⟪d0⟫ ⊨[M0] σ.deliver (0 : V) v0)
    (del1 : ⟪d1⟫ ⊨[M1] σ.deliver (1 : V) v1)
    (seq0 : ∀ p, isSequential p C0.val) (seq1 : ∀ p, isSequential p C1.val)
    (only0 : ∀ w ∈ C0.val, w.place = 0 ∨ w.place = 2)
    (only1 : ∀ w ∈ C1.val, w.place = 1 ∨ w.place = 2)
    (before0 : ∀ e ∈ C0.val, e.place = 0 → ∀ u, u ≪ e → u.place ≠ 2)
    (before1 : ∀ e ∈ C1.val, e.place = 1 → ∀ u, u ≪ e → u.place ≠ 2)
    (past0 : ∀ w ∈ C0.val, K E w.time) (past1 : ∀ w ∈ C1.val, K E w.time)
    (Pad : H) (padPlace : ∀ w ∈ Pad.val, w.place = 3)
    (padExtend : ∀ A : H, ∀ L : Set P, model E A L ∈ Proto.executions →
      model E (unionHist A Pad) L ∈ Proto.executions)
    (boost : E Pad.val ∨ (¬ Trigger C0.val ∧ ¬ Trigger C1.val)) : v0 = v1 := by
  have no0 {w : W} (hw : w ∈ C0.val) : w.place ≠ 1 := by
    rcases only0 w hw with h | h <;> rw [h] <;> decide
  have no1 {w : W} (hw : w ∈ C1.val) : w.place ≠ 0 := by
    rcases only1 w hw with h | h <;> rw [h] <;> decide
  have noPad {w : W} (hw : w ∈ Pad.val) :
      w.place ≠ 0 ∧ w.place ≠ 1 ∧ w.place ≠ 2 := by
    rw [padPlace w hw]
    decide
  have noPadTrigger : ¬ Trigger Pad.val :=
    no_trigger_of_no_two Pad.hered (fun _ hw => (noPad hw).2.2)
  have padClock : K E Pad.val := k_of_no_trigger E Pad.hered noPadTrigger
  let X0 := belowHist C0 (0 : P)
  let Y1 := belowHist C1 (1 : P)
  let H0 := unionHist (unionHist C0 Y1) Pad
  let Live : Set P := fun p => p = 0 ∨ p = 1
  let Vis : Set W := fun w => w ∈ X0.val ∨ w ∈ Y1.val ∨ w ∈ Pad.val
  have subY : Y1.val ⊆ C1.val := fun _ hw => (mem_belowHist.mp hw).1
  have noXt : ∀ w ∈ X0.val, w.place ≠ 2 := by
    intro w hw
    rcases (mem_belowHist.mp hw).2 with hp | ⟨e,he,hp,hw⟩
    · rw [hp]; decide
    · exact before0 e he hp w hw
  have noYt : ∀ w ∈ Y1.val, w.place ≠ 2 := by
    intro w hw
    rcases (mem_belowHist.mp hw).2 with hp | ⟨e,he,hp,hw⟩
    · rw [hp]; decide
    · exact before1 e he hp w hw
  have memH (w : W) : w ∈ H0.val ↔ w ∈ C0.val ∨ w ∈ Y1.val ∨ w ∈ Pad.val := by
    simp only [H0,mem_unionHist,or_assoc]
  have xC0 : ∀ w ∈ H0.val, w.place = 0 → w ∈ C0.val := by
    intro w hw hp
    rcases (memH w).mp hw with h | h | h
    · exact h
    · exact (no1 (subY w h) hp).elim
    · exact ((noPad h).1 hp).elim
  have yY1 : ∀ w ∈ H0.val, w.place = 1 → w ∈ Y1.val := by
    intro w hw hp
    rcases (memH w).mp hw with h | h | h
    · exact (no0 h hp).elim
    · exact h
    · exact ((noPad h).2.1 hp).elim
  have tC0 : ∀ w ∈ H0.val, w.place = 2 → w ∈ C0.val := by
    intro w hw hp
    rcases (memH w).mp hw with h | h | h
    · exact h
    · exact (noYt w h hp).elim
    · exact ((noPad h).2.2 hp).elim
  have sx0 : isSequential (0 : P) H0.val := isSequential_of_events_in xC0 (seq0 0)
  have sy0 : isSequential (1 : P) H0.val :=
    isSequential_of_events_in (fun w hw hp => subY w (yY1 w hw hp)) (seq1 1)
  have allowed0 : Allowed H0.val :=
    ⟨sx0,sy0,isSequential_of_events_in tC0 (seq0 2)⟩
  have hx0 : model E H0 Live ∈ Proto.executions := by
    apply padExtend (unionHist C0 Y1) Live
    apply Proto.local_closure
    intro w hw A hA
    rcases mem_unionHist.mp hw with h | h
    · exact ⟨M0,exec0,top0,corr0.trans (model_corr E (unionHist C0 Y1) Live).symm,sub0 w h⟩
    · exact ⟨M1,exec1,top1,corr1.trans (model_corr E (unionHist C0 Y1) Live).symm,sub1 w (subY w h)⟩
  have he0 : Proto.env (model E H0 Live) := env ▸
    environment_of_allowed E rfl (model_corr E H0 Live) allowed0
  have down : ∀ w ∈ H0.val, w ∈ Vis → ∀ u, u ≪ w → u ∈ Vis := by
    intro w _ hv u hu
    rcases hv with h | h | h
    · exact Or.inl (X0.time_subset h u hu)
    · exact Or.inr (Or.inl (Y1.time_subset h u hu))
    · exact Or.inr (Or.inr (Pad.time_subset h u hu))
  have visible : ∀ w ∈ H0.val, w.place ∈ Live → w ∈ Vis := by
    intro w hw hp
    exact hp.elim (fun h => Or.inl (mem_belowHist.mpr ⟨xC0 w hw h,Or.inl h⟩))
      (fun h => Or.inr (Or.inl (yY1 w hw h)))
  have liveSeq : ∀ p ∈ Live, isSequential p H0.val := by
    rintro p (rfl | rfl)
    · exact sx0
    · exact sy0
  obtain ⟨M',exec',fair',env',top',corr',live',sub',new'⟩ :=
    hide _ hx0 he0 Live Vis liveSeq down visible
  have hk' : corrOf σ M' = κ E := corr'.trans (model_corr E H0 Live)
  have ht' : M'.learner = T := top'
  have visNoT {u : W} (hu : u ∈ Vis) : u.place ≠ 2 := by
    rcases hu with h | h | h
    · exact noXt u h
    · exact noYt u h
    · exact (noPad h).2.2
  have newPastNoT {w : W} (hw : w ∈ M'.history.val) (hn : w ∉ H0.val) :
      ∀ u ∈ w.time, u.place ≠ 2 := by
    intro u hu hp
    have um := M'.history.time_subset hw u hu
    by_cases old : u ∈ H0.val
    · exact visNoT ((new' w hw hn).2 u hu old) hp
    · have ul : u.place = 0 ∨ u.place = 1 := (new' u um old).1
      rw [hp] at ul
      rcases ul with h | h <;> cases h
  have newNoTrigger {w : W} (hw : w ∈ M'.history.val) (hn : w ∉ H0.val) :
      ¬ Trigger w.time :=
    no_trigger_of_no_two (M'.history.hered.desc (History.happensBefore_of_mem hw))
      (newPastNoT hw hn)
  have pastAll : ∀ w ∈ M'.history.val, K E w.time := by
    intro w hw
    by_cases old : w ∈ H0.val
    · rcases (memH w).mp old with h | h | h
      · exact past0 w h
      · exact past1 w (subY w h)
      · exact k_desc padClock h
    · exact k_of_no_trigger E (M'.history.hered.desc (History.happensBefore_of_mem hw))
        (newNoTrigger hw old)
  have clock' : K E M'.history.val := by
    rcases boost with evidence | clear
    · exact k_of_evidence E (mono
        (fun w hw => sub' w ((memH w).mpr (Or.inr (Or.inr hw)))) evidence) pastAll
    · apply k_of_no_trigger E M'.history.hered
      rintro ⟨w,hw,hn,u,hu,hp,he⟩
      by_cases old : w ∈ H0.val
      · rcases (memH w).mp old with h | h | h
        · exact clear.1 ⟨w,h,hn,u,hu,hp,he⟩
        · exact clear.2 ⟨w,subY w h,hn,u,hu,hp,he⟩
        · exact noPadTrigger ⟨w,h,hn,u,hu,hp,he⟩
      · exact newPastNoT hw old u hu hp
  have xLive : IsLive σ M' 0 M'.history.val := (live' _ _).mpr (Or.inl rfl)
  have yLive : IsLive σ M' 1 M'.history.val := (live' _ _).mpr (Or.inr rfl)
  have quorum : ∃ Q ∈ (M'.learner (2 : V)).quorums,
      ∀ p ∈ Q, ⟪finalWorld M' p⟫ ⊨[M'] σ.live := by
    refine ⟨Live,?_,fun p hp => (live' p _).mpr hp⟩
    rw [ht']
    intro p hp
    simpa [base,InvariantHistoryOptimality.base,Live] using hp
  have hd0 : d0 ∈ M'.history.val := sub' d0 ((memH d0).mpr (Or.inl mem0))
  obtain ⟨e,he,hex,deliver⟩ := correct.2.2 M' exec' env' fair' (0 : V) (2 : V) v0
    (fun p => core_corr hk' clock' p _ _ (by unfold Core InvariantHistoryOptimality.Core; decide)
      (by unfold Core InvariantHistoryOptimality.Core; decide))
    quorum ⟨d0,hd0,ofEvent_transfer del0 hd0⟩ 0 xLive
  have keepDown : ∀ w ∈ M'.history.val, (w ∈ H0.val → w ∈ Vis) →
      ∀ u ∈ w.time, (u ∈ H0.val → u ∈ Vis) := by
    intro w hw hkeep u hu hOld
    by_cases old : w ∈ H0.val
    · exact down w old (hkeep old) u hu
    · exact (new' w hw old).2 u hu hOld
  let N := filterHist M'.history (fun w => w ∈ H0.val → w ∈ Vis) keepDown
  have memN (w : W) : w ∈ N.val ↔ w ∈ M'.history.val ∧ (w ∈ H0.val → w ∈ Vis) :=
    mem_filterHist
  let F := unionHist N C1
  have memF (w : W) : w ∈ F.val ↔ w ∈ N.val ∨ w ∈ C1.val := mem_unionHist
  have hxF : model E F ∅ ∈ Proto.executions := by
    apply Proto.local_closure
    intro w hw _ _
    rcases (memF w).mp hw with h | h
    · exact ⟨M',exec',ht',hk'.trans (model_corr E F ∅).symm,((memN w).mp h).1⟩
    · exact ⟨M1,exec1,top1,corr1.trans (model_corr E F ∅).symm,sub1 w h⟩
  have sxF : isSequential (0 : P) F.val := by
    apply isSequential_of_events_in (H' := M'.history.val) _
      (Proto.fair_sequential M' fair' 0 xLive)
    intro w hw hp
    exact ((memF w).mp hw).elim (fun h => ((memN w).mp h).1)
      (fun h => (no1 h hp).elim)
  have syF : isSequential (1 : P) F.val := by
    apply isSequential_of_events_in (H' := M'.history.val) _
      (Proto.fair_sequential M' fair' 1 yLive)
    intro w hw hp
    exact ((memF w).mp hw).elim (fun h => ((memN w).mp h).1)
      (fun h => sub' w ((memH w).mpr (Or.inr (Or.inl (mem_belowHist.mpr ⟨h,Or.inl hp⟩)))))
  have tC1 : ∀ w ∈ F.val, w.place = 2 → w ∈ C1.val := by
    intro w hw hp
    rcases (memF w).mp hw with h | h
    · obtain ⟨hm,hkeep⟩ := (memN w).mp h
      by_cases old : w ∈ H0.val
      · exact (visNoT (hkeep old) hp).elim
      · have hl : w.place = 0 ∨ w.place = 1 := (new' w hm old).1
        rw [hp] at hl
        rcases hl with h | h <;> cases h
    · exact h
  have heF : Proto.env (model E F ∅) := env ▸ environment_of_allowed E rfl
    (model_corr E F ∅) ⟨sxF,syF,isSequential_of_events_in tC1 (seq1 2)⟩
  have clockF : K E F.val := by
    rcases boost with evidence | clear
    · apply k_of_evidence E
      · apply mono (h := Pad.val) (k := F.val) _ evidence
        intro w hw
        exact (memF w).mpr (Or.inl ((memN w).mpr
          ⟨sub' w ((memH w).mpr (Or.inr (Or.inr hw))),fun _ => Or.inr (Or.inr hw)⟩))
      · intro w hw
        exact ((memF w).mp hw).elim (fun h => pastAll w ((memN w).mp h).1) (past1 w)
    · apply k_of_no_trigger E F.hered
      rintro ⟨w,hw,hn,u,hu,hp,heu⟩
      rcases (memF w).mp hw with h | h
      · obtain ⟨hm,hkeep⟩ := (memN w).mp h
        by_cases old : w ∈ H0.val
        · have uv := down w old (hkeep old) u hu
          exact visNoT uv hp
        · exact newPastNoT hm old u hu hp
      · exact clear.2 ⟨w,h,hn,u,hu,hp,heu⟩
  have heN : e ∈ N.val := (memN e).mpr
    ⟨he,fun old => Or.inl (mem_belowHist.mpr ⟨xC0 e old hex,Or.inl hex⟩)⟩
  have heFmem : e ∈ F.val := (memF e).mpr (Or.inl heN)
  have hd1F : d1 ∈ F.val := (memF d1).mpr (Or.inr mem1)
  exact correct.1 _ hxF heF (2 : V) (1 : V) v0 v1
    (fun p => core_corr (model_corr E F ∅) clockF p _ _ (by unfold Core InvariantHistoryOptimality.Core; decide)
      (by unfold Core InvariantHistoryOptimality.Core; decide))
    ⟨e,heFmem,ofEvent_transfer deliver heFmem⟩ ⟨d1,hd1F,ofEvent_transfer del1 hd1F⟩

theorem shallow_pair (E : Past → Prop)
    (mono : ∀ {h k : Past}, h ⊆ k → E h → E k) (Proto : Protocol Sig P σ)
    (correct : Proto.Correct) (hide : Proto.HidingCompletion) (env : Proto.env = standard E)
    {M0 M1 : Mdl} (exec0 : M0 ∈ Proto.executions) (exec1 : M1 ∈ Proto.executions)
    (top0 : M0.learner = T) (top1 : M1.learner = T)
    (corr0 : corrOf σ M0 = κ E) (corr1 : corrOf σ M1 = κ E)
    {d0 d1 : W} (mem0 : d0 ∈ M0.history.val) (mem1 : d1 ∈ M1.history.val)
    {v0 v1 : V} (del0 : ⟪d0⟫ ⊨[M0] σ.deliver (0 : V) v0)
    (del1 : ⟪d1⟫ ⊨[M1] σ.deliver (1 : V) v1)
    (place0 : d0.place = 2) (place1 : d1.place = 2)
    (only0 : UsesOnly (fun p => p ∈ base (0 : V)) d0)
    (only1 : UsesOnly (fun p => p ∈ base (1 : V)) d1)
    (honest0 : HonestCone d0) (honest1 : HonestCone d1)
    (after0 : AfterProposal σ d0) (after1 : AfterProposal σ d1)
    (depth0 : worldDepth d0 ≤ 3) (depth1 : worldDepth d1 ≤ 3)
    (Pad : H) (padPlace : ∀ w ∈ Pad.val, w.place = 3)
    (padExtend : ∀ A : H, ∀ L : Set P, model E A L ∈ Proto.executions →
      model E (unionHist A Pad) L ∈ Proto.executions)
    (hit : E Pad.val) : v0 = v1 := by
  let C0 := coneHist M0.history d0 mem0
  let C1 := coneHist M1.history d1 mem1
  have sub (M : Mdl) (d : W) (hd : d ∈ M.history.val) :
      (coneHist M.history d hd).val ⊆ M.history.val := by
    intro w hw
    exact (mem_cone.mp hw).elim (fun e => e ▸ hd) (M.history.time_subset hd w)
  have only (Q : Set P) (d : W) (hd : UsesOnly Q d) : ∀ w ∈ cone d, w.place ∈ Q := by
    intro w hw
    exact (mem_cone.mp hw).elim (fun e => e ▸ hd.1) (hd.2 w)
  have before (M : Mdl) (d : W) (hd : d ∈ M.history.val) (p : P) (hp : p ≠ 2)
      (place : d.place = 2) (after : AfterProposal σ d) (depth : worldDepth d ≤ 3) :
      ∀ e ∈ cone d, e.place = p → ∀ u, u ≪ e → u.place ≠ 2 := by
    intro e he hep u hu hut
    rcases mem_cone.mp he with rfl | he
    · exact hp (hep.symm.trans place)
    · have hud := accessible_trans (H := M.history) (M.time_le_of_mem hd) hu he
      obtain ⟨s,hs,_⟩ := after u (mem_cone.mpr (Or.inr hud)) (hut.trans place.symm)
      have h1 := worldDepth_pos s
      have h2 := worldDepth_lt_of_accessible hs
      have h3 := worldDepth_lt_of_accessible hu
      have h4 := worldDepth_lt_of_accessible he
      omega
  exact crossing E mono Proto correct hide env exec0 exec1 top0 top1 corr0 corr1 C0 C1
    (sub M0 d0 mem0) (sub M1 d1 mem1)
    (mem_cone.mpr (Or.inl rfl)) (mem_cone.mpr (Or.inl rfl)) del0 del1 honest0 honest1
    (fun w hw => by have hs := only _ _ only0 w hw; simp [base,InvariantHistoryOptimality.base] at hs; exact hs)
    (fun w hw => by have hs := only _ _ only1 w hw; simp [base,InvariantHistoryOptimality.base] at hs; exact hs)
    (before M0 d0 mem0 0 (by decide) place0 after0 depth0)
    (before M1 d1 mem1 1 (by decide) place1 after1 depth1)
    (fun w hw => k_of_no_trigger E (C0.hered.desc (History.happensBefore_of_mem hw))
      (cone_pasts_no_trigger mem0 place0 after0 depth0 w hw))
    (fun w hw => k_of_no_trigger E (C1.hered.desc (History.happensBefore_of_mem hw))
      (cone_pasts_no_trigger mem1 place1 after1 depth1 w hw))
    Pad padPlace padExtend (Or.inl hit)

def leftTarget : TopologyDepth.Synthesis.Target T :=
  ⟨0,0,(fun p => p ∈ base (0 : V)),(fun _ h => h),2,by change (2 : P) ∈ base (0 : V); decide,
    ⟨0,by change (0 : P) ∈ base (0 : V); decide,by decide⟩⟩

def rightTarget : TopologyDepth.Synthesis.Target T :=
  ⟨1,1,(fun p => p ∈ base (1 : V)),(fun _ h => h),2,by change (2 : P) ∈ base (1 : V); decide,
    ⟨1,by change (1 : P) ∈ base (1 : V); decide,by decide⟩⟩

theorem lower_four (E : Past → Prop)
    (mono : ∀ {h k : Past}, h ⊆ k → E h → E k)
    (Pad : H) (padPlace : ∀ w ∈ Pad.val, w.place = 3)
    (padExtend : ∀ Proto : Protocol Sig P σ, ∀ A : H, ∀ L : Set P,
      model E A L ∈ Proto.executions → model E (unionHist A Pad) L ∈ Proto.executions)
    (hit : E Pad.val) (n : Nat)
    (real : TopologyDepth.Synthesis.Realizable (standard E) (TopologyDepth.Synthesis.Within (T := T) n)) :
    4 ≤ n := by
  by_cases large : 4 ≤ n
  · exact large
  · obtain ⟨Proto,correct,hide,env,_,all⟩ := real
    obtain ⟨M0,exec0,env0,_,_,_,_,d0,mem0,del0,place0,only0,honest0,after0,depth0⟩ := all leftTarget
    obtain ⟨M1,exec1,env1,_,_,_,_,d1,mem1,del1,place1,only1,honest1,after1,depth1⟩ := all rightTarget
    have he0 : standard E M0 := env ▸ env0
    have he1 : standard E M1 := env ▸ env1
    have same := shallow_pair E mono Proto correct hide env exec0 exec1
      he0.2.1 he1.2.1 he0.2.2 he1.2.2 mem0 mem1 del0 del1 place0 place1 only0 only1
      honest0 honest1 after0 after1 (by omega) (by omega) Pad padPlace (padExtend Proto) hit
    exact ((by decide : (0 : V) ≠ 1) same).elim

/-- info: 'ModalDistribution.LowerBound.PayloadHistoryClock.Lower.lower_four' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lower_four

end ModalDistribution.LowerBound.PayloadHistoryClock.Lower
