import ModalDistribution.LowerBound.TopologyOptimum.TopologyDepthSynthesis

/-! # The repaired crossed-fuse topology has instance optimum four

The permanently correlated learners `a1`, `a2`, and `c` have principal
quorums `{f1,x,t}`, `{f2,y,t}`, and `{x,y}`. Two conflicting good deliveries
for `a1` and `a2`, both authored by `t`, cannot both have depth at most three.
The proof uses hiding completion and local closure, independently of any
particular voting rules or finite search.
-/

namespace ModalDistribution.LowerBound.TopologyDepth.Crossed

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds (signature symbols)
open CrossedFuseStable (P Learner T κ base Allowed)
open CrossedFuseStable.Learner
open CrossedFuseHiding.Participant
open scoped Formula PreHistory

abbrev H := History P (Event Learner)
abbrev W := World P (Event Learner)
abbrev Mdl := Model (signature Learner) P
abbrev Environment := HBB4.FrozenRecovery.Concrete.Environment T κ 0

def model (h : H) (L : Set P) : Mdl := PaddedEcho.run T κ L h

theorem model_corr (h : H) (L : Set P) : corrOf (σ Learner) (model h L) = κ :=
  PaddedEcho.run_corr ..

theorem environment_of_allowed {h : H} (L : Set P) (ha : Allowed h.val) :
    Environment (model h L) := by
  have hk := model_corr h L
  exact ⟨HBB4.env_of_budget _ (B := 1) (fun _ => Nat.le_refl _) _
    (CrossedFuseStable.env_of_allowed rfl hk ha) (CrossedFuseStable.coherent hk)
    (CrossedFuseStable.depth_one hk ha),rfl,hk⟩

theorem correlated_core {M : Mdl} (hk : corrOf (σ Learner) M = κ) (w : W)
    (a b : Learner) (ha : a = c ∨ a = a1 ∨ a = a2) (hb : b = c ∨ b = a1 ∨ b = a2) :
    Correlated M (σ Learner).correlationSymb w a b := by
  change corrOf (σ Learner) M w.place w.time a b
  rw [hk]
  apply Or.inr
  constructor
  · rcases ha with rfl | rfl | rfl <;> trivial
  · rcases hb with rfl | rfl | rfl <;> trivial

/-- The two-history hiding argument. The extra participants `f1` and `f2`
stay on their respective sides; in particular `f2` remains sequential in
both constructed histories. -/
theorem crossing (Proto : Protocol (signature Learner) P (σ Learner))
    (correct : Proto.Correct) (hide : Proto.HidingCompletion) (env : Proto.env = Environment)
    {M0 M1 : Mdl} (exec0 : M0 ∈ Proto.executions) (exec1 : M1 ∈ Proto.executions)
    (env0 : Environment M0) (env1 : Environment M1)
    (C0 C1 : H) (sub0 : C0.val ⊆ M0.history.val) (sub1 : C1.val ⊆ M1.history.val)
    {d0 d1 : W} (mem0 : d0 ∈ C0.val) (mem1 : d1 ∈ C1.val)
    {v0 v1 : Learner} (del0 : ⟪d0⟫ ⊨[M0] (σ Learner).deliver a1 v0)
    (del1 : ⟪d1⟫ ⊨[M1] (σ Learner).deliver a2 v1)
    (seq0 : ∀ p, isSequential p C0.val) (seq1 : ∀ p, isSequential p C1.val)
    (only0 : ∀ w ∈ C0.val, w.place ∈ base a1)
    (only1 : ∀ w ∈ C1.val, w.place ∈ base a2)
    (before0 : ∀ e ∈ C0.val, e.place = x → ∀ u, u ≪ e → u.place ≠ t)
    (before1 : ∀ e ∈ C1.val, e.place = y → ∀ u, u ≪ e → u.place ≠ t) :
    v0 = v1 := by
  have no0 {w : W} (hw : w ∈ C0.val) : w.place ≠ y ∧ w.place ≠ s ∧ w.place ≠ f2 := by
    have h := only0 w hw
    cases hplace : w.place <;> simp_all [base]
  have no1 {w : W} (hw : w ∈ C1.val) : w.place ≠ x ∧ w.place ≠ s ∧ w.place ≠ f1 := by
    have h := only1 w hw
    cases hplace : w.place <;> simp_all [base]
  let X0 := belowHist C0 x
  let Y1 := belowHist C1 y
  let H0 := unionHist C0 Y1
  let Live : Set P := fun p => p = x ∨ p = y
  let Vis : Set W := fun w => w ∈ X0.val ∨ w ∈ Y1.val
  have subY : Y1.val ⊆ C1.val := fun _ hw => (mem_belowHist.mp hw).1
  have noXt : ∀ w ∈ X0.val, w.place ≠ t := by
    intro w hw
    rcases (mem_belowHist.mp hw).2 with hp | ⟨e,he,hp,hw⟩
    · rw [hp]; decide
    · exact before0 e he hp w hw
  have noYt : ∀ w ∈ Y1.val, w.place ≠ t := by
    intro w hw
    rcases (mem_belowHist.mp hw).2 with hp | ⟨e,he,hp,hw⟩
    · rw [hp]; decide
    · exact before1 e he hp w hw
  have memH (w : W) : w ∈ H0.val ↔ w ∈ C0.val ∨ w ∈ Y1.val := mem_unionHist
  have xC0 : ∀ w ∈ H0.val, w.place = x → w ∈ C0.val := by
    intro w hw hp
    exact ((memH w).mp hw).elim id (fun h => ((no1 (subY w h)).1 hp).elim)
  have yY1 : ∀ w ∈ H0.val, w.place = y → w ∈ Y1.val := by
    intro w hw hp
    exact ((memH w).mp hw).elim (fun h => ((no0 h).1 hp).elim) id
  have tC0 : ∀ w ∈ H0.val, w.place = t → w ∈ C0.val := by
    intro w hw hp
    exact ((memH w).mp hw).elim id (fun h => (noYt w h hp).elim)
  have f2C1 : ∀ w ∈ H0.val, w.place = f2 → w ∈ C1.val := by
    intro w hw hp
    exact ((memH w).mp hw).elim (fun h => ((no0 h).2.2 hp).elim) (subY w)
  have noHs : ∀ w ∈ H0.val, w.place ≠ s := by
    intro w hw
    exact ((memH w).mp hw).elim (fun h => (no0 h).2.1) (fun h => (no1 (subY w h)).2.1)
  have sx0 : isSequential x H0.val := isSequential_of_events_in xC0 (seq0 x)
  have sy0 : isSequential y H0.val :=
    isSequential_of_events_in (fun w hw hp => subY w (yY1 w hw hp)) (seq1 y)
  have allowed0 : Allowed H0.val :=
    ⟨sx0,sy0,isSequential_of_events_in tC0 (seq0 t),isSequential_of_absent noHs,
      Or.inr (isSequential_of_events_in f2C1 (seq1 f2))⟩
  have hx0 : model H0 Live ∈ Proto.executions := by
    apply Proto.local_closure
    intro w hw _ _
    rcases (memH w).mp hw with h | h
    · exact ⟨M0,exec0,env0.2.1,env0.2.2.trans (model_corr H0 Live).symm,sub0 w h⟩
    · exact ⟨M1,exec1,env1.2.1,env1.2.2.trans (model_corr H0 Live).symm,sub1 w (subY w h)⟩
  have he0 : Proto.env (model H0 Live) := env ▸ environment_of_allowed Live allowed0
  have down : ∀ w ∈ H0.val, w ∈ Vis → ∀ u, u ≪ w → u ∈ Vis := by
    intro w _ hv u hu
    exact hv.elim (fun h => Or.inl (X0.time_subset h u hu))
      (fun h => Or.inr (Y1.time_subset h u hu))
  have visible : ∀ w ∈ H0.val, w.place ∈ Live → w ∈ Vis := by
    intro w hw hp
    exact hp.elim (fun h => Or.inl (mem_belowHist.mpr ⟨xC0 w hw h,Or.inl h⟩))
      (fun h => Or.inr (yY1 w hw h))
  have liveSeq : ∀ p ∈ Live, isSequential p H0.val := by
    rintro p (rfl | rfl)
    · exact sx0
    · exact sy0
  obtain ⟨M',exec',fair',env',top',corr',live',sub',new'⟩ :=
    hide _ hx0 he0 Live Vis liveSeq down visible
  have hk' : corrOf (σ Learner) M' = κ := corr'.trans (model_corr H0 Live)
  have ht' : M'.learner = T := top'
  have xLive : IsLive (σ Learner) M' x M'.history.val := (live' _ _).mpr (Or.inl rfl)
  have yLive : IsLive (σ Learner) M' y M'.history.val := (live' _ _).mpr (Or.inr rfl)
  have quorum : ∃ Q ∈ (M'.learner c).quorums,
      ∀ p ∈ Q, ⟪finalWorld M' p⟫ ⊨[M'] (σ Learner).live := by
    refine ⟨Live,?_,fun p hp => (live' p _).mpr hp⟩
    rw [ht']
    intro p hp
    simpa [base,Live] using hp
  have hd0 : d0 ∈ M'.history.val := sub' d0 ((memH d0).mpr (Or.inl mem0))
  obtain ⟨e,he,hex,deliver⟩ := correct.2.2 M' exec' env' fair' a1 c v0
    (fun p => correlated_core hk' _ _ _ (Or.inr (Or.inl rfl)) (Or.inl rfl))
    quorum ⟨d0,hd0,ofEvent_transfer del0 hd0⟩ x xLive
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
  have hxF : model F ∅ ∈ Proto.executions := by
    apply Proto.local_closure
    intro w hw _ _
    rcases (memF w).mp hw with h | h
    · exact ⟨M',exec',ht',hk'.trans (model_corr F ∅).symm,((memN w).mp h).1⟩
    · exact ⟨M1,exec1,env1.2.1,env1.2.2.trans (model_corr F ∅).symm,sub1 w h⟩
  have sxF : isSequential x F.val := by
    apply isSequential_of_events_in (H' := M'.history.val) _
      (Proto.fair_sequential M' fair' x xLive)
    intro w hw hp
    exact ((memF w).mp hw).elim (fun h => ((memN w).mp h).1)
      (fun h => ((no1 h).1 hp).elim)
  have syF : isSequential y F.val := by
    apply isSequential_of_events_in (H' := M'.history.val) _
      (Proto.fair_sequential M' fair' y yLive)
    intro w hw hp
    exact ((memF w).mp hw).elim (fun h => ((memN w).mp h).1)
      (fun h => sub' w ((memH w).mpr (Or.inr (mem_belowHist.mpr ⟨h,Or.inl hp⟩))))
  have tC1 : ∀ w ∈ F.val, w.place = t → w ∈ C1.val := by
    intro w hw hp
    rcases (memF w).mp hw with h | h
    · obtain ⟨hm,hkeep⟩ := (memN w).mp h
      by_cases old : w ∈ H0.val
      · exact (hkeep old).elim (fun h => (noXt w h hp).elim) (fun h => (noYt w h hp).elim)
      · have hn : w.place = x ∨ w.place = y := (new' w hm old).1
        rw [hp] at hn
        cases hn <;> contradiction
    · exact h
  have old_of_nonlive {w : W} (hw : w ∈ N.val) (hp : w.place ∉ Live) : w ∈ H0.val := by
    apply Classical.byContradiction
    intro hn
    exact hp (new' w ((memN w).mp hw).1 hn).1
  have f2F : ∀ w ∈ F.val, w.place = f2 → w ∈ C1.val := by
    intro w hw hp
    rcases (memF w).mp hw with h | h
    · exact f2C1 w (old_of_nonlive h (by change ¬ (w.place = x ∨ w.place = y); rw [hp]; decide)) hp
    · exact h
  have noFs : ∀ w ∈ F.val, w.place ≠ s := by
    intro w hw hp
    rcases (memF w).mp hw with h | h
    · exact noHs w (old_of_nonlive h (by change ¬ (w.place = x ∨ w.place = y); rw [hp]; decide)) hp
    · exact (no1 h).2.1 hp
  have allowedF : Allowed F.val :=
    ⟨sxF,syF,isSequential_of_events_in tC1 (seq1 t),isSequential_of_absent noFs,
      Or.inr (isSequential_of_events_in f2F (seq1 f2))⟩
  have heF : Proto.env (model F ∅) := env ▸ environment_of_allowed ∅ allowedF
  have heN : e ∈ N.val := (memN e).mpr
    ⟨he,fun old => Or.inl (mem_belowHist.mpr ⟨xC0 e old hex,Or.inl hex⟩)⟩
  have heFmem : e ∈ F.val := (memF e).mpr (Or.inl heN)
  have hd1F : d1 ∈ F.val := (memF d1).mpr (Or.inr mem1)
  exact correct.1 _ hxF heF c a2 v0 v1
    (fun p => correlated_core (model_corr F ∅) _ _ _ (Or.inl rfl) (Or.inr (Or.inr rfl)))
    ⟨e,heFmem,ofEvent_transfer deliver heFmem⟩ ⟨d1,hd1F,ofEvent_transfer del1 hd1F⟩

/-- The lower bound concerns arbitrary protocols, not a specified vote rank
or order. The two designated deliveries are both authored by `t`. -/
theorem delivery_pair_depth (Proto : Protocol (signature Learner) P (σ Learner))
    (correct : Proto.Correct) (hide : Proto.HidingCompletion) (env : Proto.env = Environment)
    {M0 M1 : Mdl} (exec0 : M0 ∈ Proto.executions) (exec1 : M1 ∈ Proto.executions)
    (env0 : Environment M0) (env1 : Environment M1)
    {d0 d1 : W} (mem0 : d0 ∈ M0.history.val) (mem1 : d1 ∈ M1.history.val)
    {v0 v1 : Learner} (different : v0 ≠ v1)
    (del0 : ⟪d0⟫ ⊨[M0] (σ Learner).deliver a1 v0)
    (del1 : ⟪d1⟫ ⊨[M1] (σ Learner).deliver a2 v1)
    (place0 : d0.place = t) (place1 : d1.place = t)
    (only0 : UsesOnly (fun p => p ∈ base a1) d0)
    (only1 : UsesOnly (fun p => p ∈ base a2) d1)
    (honest0 : HonestCone d0) (honest1 : HonestCone d1)
    (after0 : AfterProposal (σ Learner) d0) (after1 : AfterProposal (σ Learner) d1) :
    4 ≤ worldDepth d0 ∨ 4 ≤ worldDepth d1 := by
  by_cases deep0 : 4 ≤ worldDepth d0
  · exact Or.inl deep0
  by_cases deep1 : 4 ≤ worldDepth d1
  · exact Or.inr deep1
  exfalso
  apply different
  have sub (M : Mdl) (d : W) (hd : d ∈ M.history.val) :
      (coneHist M.history d hd).val ⊆ M.history.val := by
    intro w hw
    exact (mem_cone.mp hw).elim (fun e => e ▸ hd) (M.history.time_subset hd w)
  have only (Q : Set P) (d : W) (hd : UsesOnly Q d) : ∀ w ∈ cone d, w.place ∈ Q := by
    intro w hw
    exact (mem_cone.mp hw).elim (fun e => e ▸ hd.1) (hd.2 w)
  have before (M : Mdl) (d : W) (hd : d ∈ M.history.val) (p : P) (hp : p ≠ t)
      (place : d.place = t) (after : AfterProposal (σ Learner) d) (deep : ¬ 4 ≤ worldDepth d) :
      ∀ e ∈ cone d, e.place = p → ∀ u, u ≪ e → u.place ≠ t := by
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
  exact crossing Proto correct hide env exec0 exec1 env0 env1
    (coneHist M0.history d0 mem0) (coneHist M1.history d1 mem1)
    (sub M0 d0 mem0) (sub M1 d1 mem1)
    (mem_cone.mpr (Or.inl rfl)) (mem_cone.mpr (Or.inl rfl)) del0 del1 honest0 honest1
    (only _ _ only0) (only _ _ only1)
    (before M0 d0 mem0 x (by decide) place0 after0 deep0)
    (before M1 d1 mem1 y (by decide) place1 after1 deep1)

/-- One protocol that serves every target must have worst-target bound at
least four on the repaired crossed-fuse instance. -/
theorem lower (n : Nat) (real : Synthesis.Realizable Environment (Synthesis.Within (T := T) n)) :
    4 ≤ n := by
  let left : Synthesis.Target T :=
    ⟨a1,c,(fun p => p ∈ base a1),(fun _ h => h),t,by change t ∈ base a1; decide,
      ⟨x,by change x ∈ base a1; decide,by decide⟩⟩
  let right : Synthesis.Target T :=
    ⟨a2,a1,(fun p => p ∈ base a2),(fun _ h => h),t,by change t ∈ base a2; decide,
      ⟨y,by change y ∈ base a2; decide,by decide⟩⟩
  obtain ⟨Proto,correct,hide,env,_,all⟩ := real
  obtain ⟨M0,exec0,env0,_,_,_,_,d0,mem0,del0,place0,only0,honest0,after0,depth0⟩ := all left
  obtain ⟨M1,exec1,env1,_,_,_,_,d1,mem1,del1,place1,only1,honest1,after1,depth1⟩ := all right
  have bound := delivery_pair_depth Proto correct hide env exec0 exec1 (env ▸ env0) (env ▸ env1)
    mem0 mem1 (by decide : c ≠ a1) del0 del1 place0 place1 only0 only1 honest0 honest1 after0 after1
  exact bound.elim (fun h => Nat.le_trans h depth0) (fun h => Nat.le_trans h depth1)

/-- The existing frozen-row recovery protocol attains four for every target
of this fixed instance, with the original communication theory. -/
theorem realizable_four : Synthesis.Realizable Environment (Synthesis.Within (T := T) 4) := by
  open HBB4.FrozenRecovery.Concrete in
  obtain ⟨Proto,correct,hide,env,network,good⟩ := exists_protocol T κ 0
    Crossed.stable CrossedFuseStable.tickInvariant Crossed.participants Crossed.allP
    Crossed.values Crossed.allV Crossed.nonempty
  refine ⟨Proto,correct,hide,env,network,?_⟩
  intro target
  obtain ⟨p,hp,hne⟩ := target.other
  obtain ⟨M,exec,henv,fair,_,_,live,happy,unique,d,mem,deliver,place,only,honest,after,depth⟩ :=
    good target.learner target.value target.quorum target.quorum_ok p target.deliverer hp target.member hne
  exact ⟨M,exec,henv,fair,live,happy,unique,d,mem,deliver,place,only,honest,after,Nat.le_of_eq depth⟩

/-- Exact per-instance evaluation, independently of the earlier static-order
counterexample search. -/
theorem optimum_four : Synthesis.first Environment T 4 = some 4 := by
  obtain ⟨n,eq,bound,yes,_⟩ := Synthesis.first_spec T κ Environment (fun _ he => he.2) 4 realizable_four
  have same : n = 4 := Nat.le_antisymm bound (lower n yes)
  rwa [same] at eq

/-- Every candidate depth is classified on this instance. -/
theorem realizable_iff (n : Nat) :
    Synthesis.Realizable Environment (Synthesis.Within (T := T) n) ↔ 4 ≤ n := by
  constructor
  · exact lower n
  · intro hn
    obtain ⟨Proto,correct,hide,env,network,all⟩ := realizable_four
    refine ⟨Proto,correct,hide,env,network,?_⟩
    intro target
    obtain ⟨M,exec,henv,fair,live,happy,unique,d,mem,deliver,place,only,honest,after,depth⟩ := all target
    exact ⟨M,exec,henv,fair,live,happy,unique,d,mem,deliver,place,only,honest,after,
      Nat.le_trans depth hn⟩

/-- info: 'ModalDistribution.LowerBound.TopologyDepth.Crossed.delivery_pair_depth' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms delivery_pair_depth

/-- info: 'ModalDistribution.LowerBound.TopologyDepth.Crossed.optimum_four' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms optimum_four

/-- info: 'ModalDistribution.LowerBound.TopologyDepth.Crossed.realizable_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realizable_iff

end ModalDistribution.LowerBound.TopologyDepth.Crossed
