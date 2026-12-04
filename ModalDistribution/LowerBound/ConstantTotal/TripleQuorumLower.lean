import ModalDistribution.LowerBound.ConstantTotal.DepthTwoClassification
import ModalDistribution.LowerBound.SeedSearch.SeedProtectedOptimum

/-! # A triple-quorum obstruction to depth three

A triple of quorums with empty intersection excludes an all-target depth-three
protocol. The proof retains arbitrary auxiliary events before the proposal.
A minimal quorum-pair intersection permits all but one of its authors to fork;
the remaining author is the designated deliverer, whose events are hidden and
exchanged using the original hiding completion contract.
-/

namespace ModalDistribution.LowerBound.TripleQuorumLower

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open TopologyDepth.Synthesis (Target Within)
open DepthTwoClassification (T Environment standard_of_hits)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

abbrev W (P V : Type) := World P (signature V).EventType
abbrev H (P V : Type) := History P (signature V).EventType
abbrev Base (V : Type) := (symbols (V := V) 0).toBase

/-- The finite quorum condition tested by the depth-three classification. -/
def TripleIntersection (L : Semifilter P) : Prop :=
  ∀ U ∈ L.quorums, ∀ W ∈ L.quorums, ∀ R ∈ L.quorums,
    ∃ p, p ∈ U ∧ p ∈ W ∧ p ∈ R

private theorem filter_length_mono {A : Type} (xs : List A) (small large : A → Prop)
    [DecidablePred small] [DecidablePred large] (included : ∀ x, small x → large x) :
    (xs.filter fun x => decide (small x)).length ≤
      (xs.filter fun x => decide (large x)).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    by_cases hs : small x <;> by_cases hl : large x
    · simpa [hs,hl] using Nat.succ_le_succ ih
    · exact (hl (included x hs)).elim
    · simpa [hs,hl] using Nat.le_trans ih (Nat.le_succ _)
    · simpa [hs,hl] using ih

private theorem filter_length_strict {A : Type} (xs : List A) (small large : A → Prop)
    [DecidablePred small] [DecidablePred large] (included : ∀ x, small x → large x)
    (strict : ∃ x ∈ xs, large x ∧ ¬ small x) :
    (xs.filter fun x => decide (small x)).length <
      (xs.filter fun x => decide (large x)).length := by
  induction xs with
  | nil => obtain ⟨x,impossible,_⟩ := strict; cases impossible
  | cons x xs ih =>
    obtain ⟨y,member,largeY,smallY⟩ := strict
    rcases List.mem_cons.mp member with rfl | member
    · have bound := filter_length_mono xs small large included
      simpa [largeY,smallY] using Nat.lt_succ_of_le bound
    · have lower := ih ⟨y,member,largeY,smallY⟩
      by_cases hs : small x <;> by_cases hl : large x
      · simpa [hs,hl] using Nat.succ_lt_succ lower
      · exact (hl (included x hs)).elim
      · simpa [hs,hl] using Nat.lt_trans lower (Nat.lt_succ_self _)
      · simpa [hs,hl] using lower

omit [Nonempty P] in
/-- A minimal pair intersection has no strictly smaller pair intersection.
Consequently all authors except that intersection minus one chosen point may
be required sequential without strengthening the standard environment. -/
theorem minimal_pair (L : Semifilter P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    {A B : Set P} (ha : A ∈ L.quorums) (hb : B ∈ L.quorums) :
    ∃ U ∈ L.quorums, ∃ Z ∈ L.quorums,
      (∀ p, p ∈ U → p ∈ Z → p ∈ A ∧ p ∈ B) ∧
      ∀ q, q ∈ U → q ∈ Z →
        ∀ X ∈ L.quorums, ∀ Y ∈ L.quorums,
          ∃ p, (p = q ∨ ¬ (p ∈ U ∧ p ∈ Z)) ∧ p ∈ X ∧ p ∈ Y := by
  classical
  let size (X Y : Set P) := (participants.filter fun p => decide (p ∈ X ∧ p ∈ Y)).length
  let possible (k : Nat) := ∃ X ∈ L.quorums, ∃ Y ∈ L.quorums,
    (∀ p, p ∈ X → p ∈ Y → p ∈ A ∧ p ∈ B) ∧ size X Y = k
  have existsSize : ∃ k, possible k := ⟨size A B, A, ha, B, hb, fun _ h₁ h₂ => ⟨h₁,h₂⟩, rfl⟩
  have leastExists : ∀ k, possible k → ∃ j, possible j ∧ ∀ i, possible i → j ≤ i := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro pk
      by_cases smaller : ∃ j, j < k ∧ possible j
      · obtain ⟨j,jk,pj⟩ := smaller
        exact ih j jk pj
      · refine ⟨k,pk,?_⟩
        intro i pi
        apply Classical.byContradiction
        intro less
        exact smaller ⟨i,by omega,pi⟩
  obtain ⟨k,pk,least⟩ := leastExists existsSize.choose existsSize.choose_spec
  obtain ⟨U,hu,Z,hz,subset,sz⟩ := pk
  refine ⟨U,hu,Z,hz,subset,?_⟩
  intro q qu qz X hx Y hy
  apply Classical.byContradiction
  intro missing
  have small : ∀ p, p ∈ X ∧ p ∈ Y → p ∈ U ∧ p ∈ Z := by
    intro p hp
    apply Classical.byContradiction
    intro out
    exact missing ⟨p,Or.inr out,hp.1,hp.2⟩
  have qout : ¬ (q ∈ X ∧ q ∈ Y) := fun h => missing ⟨q,Or.inl rfl,h.1,h.2⟩
  have strict : size X Y < size U Z :=
    filter_length_strict participants (fun p => p ∈ X ∧ p ∈ Y)
      (fun p => p ∈ U ∧ p ∈ Z) small ⟨q,allP q,⟨qu,qz⟩,qout⟩
  have admissible : possible (size X Y) :=
    ⟨X,hx,Y,hy,fun p px py => subset p (small p ⟨px,py⟩).1 (small p ⟨px,py⟩).2,rfl⟩
  have bound := least (size X Y) admissible
  rw [sz] at strict
  omega

omit [Nonempty P] in
theorem minimal_obstruction (L : Semifilter P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    {A B R : Set P} (ha : A ∈ L.quorums) (hb : B ∈ L.quorums)
    (_hr : R ∈ L.quorums) (empty : ∀ p, p ∈ A → p ∈ B → p ∉ R) :
    ∃ U ∈ L.quorums, ∃ Z ∈ L.quorums, ∃ q,
      q ∈ U ∧ q ∈ Z ∧
      (∀ p, p ∈ U → p ∈ Z → p ∉ R) ∧
      ∀ X ∈ L.quorums, ∀ Y ∈ L.quorums,
        ∃ p, (p = q ∨ ¬ (p ∈ U ∧ p ∈ Z)) ∧ p ∈ X ∧ p ∈ Y := by
  obtain ⟨U,hu,Z,hz,subset,hits⟩ := minimal_pair L participants allP ha hb
  obtain ⟨q,qu,qz⟩ := L.pairwiseInter hu hz
  exact ⟨U,hu,Z,hz,q,qu,qz,
    fun p pu pz => empty p (subset p pu pz).1 (subset p pu pz).2,hits q qu qz⟩

/-- At depth at most three, no event of another author can observe the
specified deliverer's event. This permits arbitrary initial auxiliary events. -/
theorem other_author_down {M : Model (signature V) P} {d : W P V}
    (member : d ∈ M.history.val) (after : AfterProposal (Base V) d)
    (depth : worldDepth d ≤ 3) {w : W P V} (wc : w ∈ cone d)
    (other : w.place ≠ d.place) {z : W P V} (zw : z ≪ w) : z.place ≠ d.place := by
  intro same
  have wd : w ≪ d := (mem_cone.mp wc).resolve_left (fun eq => other (eq ▸ rfl))
  have zd : z ≪ d := accessible_trans (H := M.history) (M.time_le_of_mem member) zw wd
  obtain ⟨s,sz,_⟩ := after z (mem_cone.mpr (Or.inr zd)) same
  have one := worldDepth_pos s
  have two := worldDepth_lt_of_accessible sz
  have three := worldDepth_lt_of_accessible zw
  have four := worldDepth_lt_of_accessible wd
  omega

/-- Hiding exchange on a minimal quorum-pair intersection. -/
theorem exchange
    (L : Semifilter P) (Proto : Protocol (signature V) P (Base V))
    {learners : Set V} (correct : HBB4.Local.CorrectOn Proto learners)
    (hide : Proto.HidingCompletion) (environment : Proto.env = Environment (V := V) L)
    {U Z R : Set P} (quorumR : R ∈ L.quorums) {q0 q1 : P}
    (_q0u : q0 ∈ U) (_q0z : q0 ∈ Z) (q1u : q1 ∈ U) (q1z : q1 ∈ Z)
    (q0NotR : q0 ∉ R)
    (meet : ∀ p, p ∈ U → p ∈ Z → p ∈ R → p = q1)
    (hits0 : ∀ X ∈ L.quorums, ∀ Y ∈ L.quorums,
      ∃ p, (p = q0 ∨ ¬ (p ∈ U ∧ p ∈ Z)) ∧ p ∈ X ∧ p ∈ Y)
    (hits1 : ∀ X ∈ L.quorums, ∀ Y ∈ L.quorums,
      ∃ p, (p = q1 ∨ ¬ (p ∈ U ∧ p ∈ Z)) ∧ p ∈ X ∧ p ∈ Y)
    {a v u : V} (goodLearner : a ∈ learners)
    {M0 M1 : Model (signature V) P}
    (exec0 : M0 ∈ Proto.executions) (exec1 : M1 ∈ Proto.executions)
    (top0 : M0.learner = T L) (top1 : M1.learner = T L)
    (corr0 : corrOf (Base V) M0 = κTop) (corr1 : corrOf (Base V) M1 = κTop)
    {d0 d1 : W P V} (mem0 : d0 ∈ M0.history.val) (mem1 : d1 ∈ M1.history.val)
    (del0 : ⟪d0⟫ ⊨[M0] (Base V).deliver a v)
    (del1 : ⟪d1⟫ ⊨[M1] (Base V).deliver a u)
    (place0 : d0.place = q0) (place1 : d1.place = q1)
    (only0 : UsesOnly U d0) (only1 : UsesOnly Z d1)
    (honest0 : HonestCone d0) (honest1 : HonestCone d1)
    (after0 : AfterProposal (Base V) d0) (after1 : AfterProposal (Base V) d1)
    (depth0 : worldDepth d0 ≤ 3) (depth1 : worldDepth d1 ≤ 3) : v = u := by
  classical
  let C0 := coneHist M0.history d0 mem0
  let C1 := coneHist M1.history d1 mem1
  have sub0 : ∀ w ∈ C0.val, w ∈ M0.history.val := by
    intro w hw
    exact (mem_cone.mp hw).elim (fun eq => eq ▸ mem0) (M0.history.time_subset mem0 w)
  have sub1 : ∀ w ∈ C1.val, w ∈ M1.history.val := by
    intro w hw
    exact (mem_cone.mp hw).elim (fun eq => eq ▸ mem1) (M1.history.time_subset mem1 w)
  have inU : ∀ w ∈ C0.val, w.place ∈ U := by
    intro w hw
    exact (mem_cone.mp hw).elim (fun eq => eq ▸ only0.1) (only0.2 w)
  have inZ : ∀ w ∈ C1.val, w.place ∈ Z := by
    intro w hw
    exact (mem_cone.mp hw).elim (fun eq => eq ▸ only1.1) (only1.2 w)
  have down0 : ∀ w ∈ C0.val, w.place ≠ q0 → ∀ z, z ≪ w → z.place ≠ q0 := by
    intro w hw hn z hz
    simpa only [place0] using other_author_down mem0 after0 depth0 hw (place0 ▸ hn) hz
  have down1 : ∀ w ∈ C1.val, w.place ≠ q1 → ∀ z, z ≪ w → z.place ≠ q1 := by
    intro w hw hn z hz
    simpa only [place1] using other_author_down mem1 after1 depth1 hw (place1 ▸ hn) hz
  let X0 := filterHist C0 (fun w => w.place ≠ q0) down0
  let X1 := filterHist C1 (fun w => w.place ≠ q1) down1
  let K := unionHist C0 X1
  let Vis : Set (W P V) := fun w => w ∈ X0.val ∨ w ∈ X1.val
  let S0 : Set P := fun p => p = q1 ∨ ¬ (p ∈ U ∧ p ∈ Z)
  let S1 : Set P := fun p => p = q0 ∨ ¬ (p ∈ U ∧ p ∈ Z)
  let run (H : H P V) := PaddedEcho.run (T L) κTop ∅ H
  have runCorr (H : H P V) : corrOf (Base V) (run H) = κTop := PaddedEcho.run_corr ..
  have liveS : ∀ p ∈ R, p ∈ S0 := by
    intro p pr
    by_cases both : p ∈ U ∧ p ∈ Z
    · exact Or.inl (meet p both.1 both.2 pr)
    · exact Or.inr both
  have seqK : ∀ p ∈ S0, isSequential p K.val := by
    intro p ps
    by_cases pu : p ∈ U
    · apply isSequential_of_events_in (H' := C0.val) _ (honest0 p)
      intro w hw wp
      rcases mem_unionHist.mp hw with old | extra
      · exact old
      · obtain ⟨wc,wn⟩ := mem_filterHist.mp extra
        have pz : p ∈ Z := wp ▸ inZ w wc
        have equal : p = q1 := ps.resolve_right (fun h => h ⟨pu,pz⟩)
        exact (wn (wp.trans equal)).elim
    · apply isSequential_of_events_in (H' := C1.val) _ (honest1 p)
      intro w hw wp
      rcases mem_unionHist.mp hw with old | extra
      · exact (pu (wp ▸ inU w old)).elim
      · exact (mem_filterHist.mp extra).1
  have execK : run K ∈ Proto.executions := by
    apply Proto.local_closure
    intro w hw _ _
    rcases mem_unionHist.mp hw with old | extra
    · exact ⟨M0,exec0,top0,corr0.trans (runCorr K).symm,sub0 w old⟩
    · exact ⟨M1,exec1,top1,corr1.trans (runCorr K).symm,
        sub1 w (mem_filterHist.mp extra).1⟩
  have envK : Proto.env (run K) := environment ▸
    standard_of_hits hits1 rfl (runCorr K) seqK
  have visibleDown : ∀ w ∈ K.val, w ∈ Vis → ∀ z, z ≪ w → z ∈ Vis := by
    intro w _ hw z hz
    exact hw.elim (fun h => Or.inl (X0.time_subset h z hz))
      (fun h => Or.inr (X1.time_subset h z hz))
  have liveVisible : ∀ w ∈ K.val, w.place ∈ R → w ∈ Vis := by
    intro w hw wr
    rcases mem_unionHist.mp hw with old | extra
    · exact Or.inl (mem_filterHist.mpr ⟨old,fun eq => q0NotR (eq ▸ wr)⟩)
    · exact Or.inr extra
  obtain ⟨N,execN,fairN,envN,topN,corrN,liveN,subN,newN⟩ :=
    hide (run K) execK envK R Vis (fun p hp => seqK p (liveS p hp)) visibleDown liveVisible
  have topN' : N.learner = T L := topN
  have corrN' : corrOf (Base V) N = κTop := corrN.trans (runCorr K)
  have d0K : d0 ∈ K.val := mem_unionHist.mpr (Or.inl (mem_cone.mpr (Or.inl rfl)))
  obtain ⟨r,rr⟩ := Semifilter.quorum_nonempty quorumR
  obtain ⟨e,eN,er,ev⟩ := correct.2.2 N execN envN fairN a a v goodLearner
    (fun p => correlated_of_top corrN' _ a a)
    ⟨R,show R ∈ (N.learner a).quorums by rw [topN']; exact quorumR,
      fun p hp => (liveN p _).mpr hp⟩
    ⟨d0,subN d0 d0K,ofEvent_transfer del0 (subN d0 d0K)⟩ r ((liveN r _).mpr rr)
  have retainedDown : ∀ w ∈ N.history.val, (w ∈ K.val → w ∈ Vis) →
      ∀ z, z ≪ w → (z ∈ K.val → z ∈ Vis) := by
    intro w hw keep z hz zk
    by_cases old : w ∈ K.val
    · exact visibleDown w old (keep old) z hz
    · exact (newN w hw old).2 z hz zk
  let E := filterHist N.history (fun w => w ∈ K.val → w ∈ Vis) retainedDown
  let F := unionHist E C1
  have execF : run F ∈ Proto.executions := by
    apply Proto.local_closure
    intro w hw _ _
    rcases mem_unionHist.mp hw with kept | graft
    · exact ⟨N,execN,topN',corrN'.trans (runCorr F).symm,(mem_filterHist.mp kept).1⟩
    · exact ⟨M1,exec1,top1,corr1.trans (runCorr F).symm,sub1 w graft⟩
  have outside : ∀ p ∉ R, ∀ w ∈ E.val, w.place = p → w ∈ Vis := by
    intro p pn w hw wp
    obtain ⟨wn,keep⟩ := mem_filterHist.mp hw
    by_cases old : w ∈ K.val
    · exact keep old
    · exact (pn (wp ▸ (newN w wn old).1)).elim
  have seqF : ∀ p ∈ S1, isSequential p F.val := by
    intro p ps
    by_cases pr : p ∈ R
    · apply isSequential_of_events_in (H' := N.history.val) _
        (Proto.fair_sequential N fairN p ((liveN p _).mpr pr))
      intro w hw wp
      rcases mem_unionHist.mp hw with kept | graft
      · exact (mem_filterHist.mp kept).1
      · have neq : w.place ≠ q1 := by
          intro eq
          have peq : p = q1 := wp.symm.trans eq
          have pu : p ∈ U := peq ▸ q1u
          have pz : p ∈ Z := peq ▸ q1z
          have pq : p = q0 := ps.resolve_right (fun h => h ⟨pu,pz⟩)
          exact q0NotR (pq ▸ pr)
        exact subN w (mem_unionHist.mpr (Or.inr (mem_filterHist.mpr ⟨graft,neq⟩)))
    · by_cases pu : p ∈ U
      · by_cases eq : p = q0
        · apply isSequential_of_events_in (H' := C1.val) _ (honest1 p)
          intro w hw wp
          rcases mem_unionHist.mp hw with kept | graft
          · rcases outside p pr w kept wp with left | right
            · exact ((mem_filterHist.mp left).2 (wp.trans eq)).elim
            · exact (mem_filterHist.mp right).1
          · exact graft
        · have pz : p ∉ Z := fun hz => (ps.resolve_left eq) ⟨pu,hz⟩
          apply isSequential_of_events_in (H' := C0.val) _ (honest0 p)
          intro w hw wp
          rcases mem_unionHist.mp hw with kept | graft
          · rcases outside p pr w kept wp with left | right
            · exact (mem_filterHist.mp left).1
            · exact (pz (wp ▸ inZ w (mem_filterHist.mp right).1)).elim
          · exact (pz (wp ▸ inZ w graft)).elim
      · apply isSequential_of_events_in (H' := C1.val) _ (honest1 p)
        intro w hw wp
        rcases mem_unionHist.mp hw with kept | graft
        · rcases outside p pr w kept wp with left | right
          · exact (pu (wp ▸ inU w (mem_filterHist.mp left).1)).elim
          · exact (mem_filterHist.mp right).1
        · exact graft
  have envF : Proto.env (run F) := environment ▸
    standard_of_hits hits0 rfl (runCorr F) seqF
  have eE : e ∈ E.val := mem_filterHist.mpr
    ⟨eN,fun ek => liveVisible e ek (er ▸ rr)⟩
  have eF : e ∈ F.val := mem_unionHist.mpr (Or.inl eE)
  have d1F : d1 ∈ F.val := mem_unionHist.mpr (Or.inr (mem_cone.mpr (Or.inl rfl)))
  exact correct.1 (run F) execF envF a a v u
    (fun p => correlated_of_top (runCorr F) _ a a)
    ⟨e,eF,ofEvent_transfer ev eF⟩ ⟨d1,d1F,ofEvent_transfer del1 d1F⟩

/-- Every all-target depth-three protocol on a finite uniform constant-total
instance satisfies triple quorum intersection, even with only one goodLearner
learner and arbitrarily many payload values. -/
theorem triple_of_cap_three (L : Semifilter P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) {a v u : V} (goodLearner : a ∈ learners) (different : v ≠ u)
    (realized : SeedProtectedOptimum.RealizableOn (T L) (Environment (V := V) L) learners 3) :
    TripleIntersection L := by
  classical
  intro A ha B hb R hr
  apply Classical.byContradiction
  intro empty
  have none : ∀ p, p ∈ A → p ∈ B → p ∉ R :=
    fun p pa pb pr => empty ⟨p,pa,pb,pr⟩
  obtain ⟨U,hu,Z,hz,q,qu,qz,disjoint,hits⟩ :=
    minimal_obstruction L participants allP ha hb hr none
  have otherU : ∃ p ∈ U, p ≠ q := by
    obtain ⟨p,pu,pr⟩ := L.pairwiseInter hu hr
    exact ⟨p,pu,fun eq => disjoint q qu qz (eq ▸ pr)⟩
  have otherZ : ∃ p ∈ Z, p ≠ q := by
    obtain ⟨p,pz,pr⟩ := L.pairwiseInter hz hr
    exact ⟨p,pz,fun eq => disjoint q qu qz (eq ▸ pr)⟩
  let t0 : Target (T (V := V) L) := ⟨a,v,U,hu,q,qu,otherU⟩
  let t1 : Target (T (V := V) L) := ⟨a,u,Z,hz,q,qz,otherZ⟩
  obtain ⟨Proto,correct,hide,env,_,targets⟩ := realized
  obtain ⟨M0,exec0,env0,_,_,_,_,d0,mem0,del0,place0,only0,honest0,after0,depth0⟩ :=
    targets t0 goodLearner
  obtain ⟨M1,exec1,env1,_,_,_,_,d1,mem1,del1,place1,only1,honest1,after1,depth1⟩ :=
    targets t1 goodLearner
  have standard0 : Environment L M0 := env ▸ env0
  have standard1 : Environment L M1 := env ▸ env1
  exact different (exchange L Proto correct hide env hr qu qz qu qz (disjoint q qu qz)
    (fun p pu pz pr => (disjoint p pu pz pr).elim) hits hits goodLearner
    exec0 exec1 standard0.2.1 standard1.2.1 standard0.2.2 standard1.2.2
    mem0 mem1 del0 del1 place0 place1 only0 only1 honest0 honest1 after0 after1 depth0 depth1)

/-- Every three quorums have two distinct common participants. -/
def DoubleTripleIntersection (L : Semifilter P) : Prop :=
  ∀ U ∈ L.quorums, ∀ Z ∈ L.quorums, ∀ R ∈ L.quorums,
    ∃ p q, p ≠ q ∧ (p ∈ U ∧ p ∈ Z ∧ p ∈ R) ∧ (q ∈ U ∧ q ∈ Z ∧ q ∈ R)

/-- Complete necessary depth-three boundary: a forced compulsory hub, or
at least two distinct authors in every triple quorum intersection. -/
theorem cap_three_boundary (L : Semifilter P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) {a v u : V} (goodLearner : a ∈ learners) (different : v ≠ u)
    (realized : SeedProtectedOptimum.RealizableOn (T L) (Environment (V := V) L) learners 3) :
    DepthTwoClassification.Hub L ∨ DoubleTripleIntersection L := by
  classical
  by_cases hub : DepthTwoClassification.Hub L
  · exact Or.inl hub
  apply Or.inr
  have triple := triple_of_cap_three L participants allP learners goodLearner different realized
  intro A ha B hb R hr
  apply Classical.byContradiction
  intro missing
  obtain ⟨U,hu,Z,hz,subset,hits⟩ := minimal_pair L participants allP ha hb
  obtain ⟨q1,q1u,q1z,q1r⟩ := triple U hu Z hz R hr
  have meet : ∀ p, p ∈ U → p ∈ Z → p ∈ R → p = q1 := by
    intro p pu pz pr
    apply Classical.byContradiction
    intro ne
    exact missing ⟨p,q1,ne,⟨(subset p pu pz).1,(subset p pu pz).2,pr⟩,
      ⟨(subset q1 q1u q1z).1,(subset q1 q1u q1z).2,q1r⟩⟩
  have another : ∃ q0, q0 ∈ U ∧ q0 ∈ Z ∧ q0 ≠ q1 := by
    apply Classical.byContradiction
    intro none
    apply hub
    have only : ∀ p, p ∈ U → p ∈ Z → p = q1 := by
      intro p pu pz
      apply Classical.byContradiction
      intro ne
      exact none ⟨p,pu,pz,ne⟩
    refine ⟨q1,?_,U,hu,Z,hz,only⟩
    intro C hc
    obtain ⟨p,pu,pz,pc⟩ := triple U hu Z hz C hc
    exact only p pu pz ▸ pc
  obtain ⟨q0,q0u,q0z,ne⟩ := another
  have q0NotR : q0 ∉ R := fun h => ne (meet q0 q0u q0z h)
  let t0 : Target (T (V := V) L) := ⟨a,v,U,hu,q0,q0u,q1,q1u,Ne.symm ne⟩
  let t1 : Target (T (V := V) L) := ⟨a,u,Z,hz,q1,q1z,q0,q0z,ne⟩
  obtain ⟨Proto,correct,hide,env,_,targets⟩ := realized
  obtain ⟨M0,exec0,env0,_,_,_,_,d0,mem0,del0,place0,only0,honest0,after0,depth0⟩ :=
    targets t0 goodLearner
  obtain ⟨M1,exec1,env1,_,_,_,_,d1,mem1,del1,place1,only1,honest1,after1,depth1⟩ :=
    targets t1 goodLearner
  have standard0 : Environment L M0 := env ▸ env0
  have standard1 : Environment L M1 := env ▸ env1
  exact different (exchange L Proto correct hide env hr q0u q0z q1u q1z q0NotR meet
    (hits q0 q0u q0z) (hits q1 q1u q1z) goodLearner
    exec0 exec1 standard0.2.1 standard1.2.1 standard0.2.2 standard1.2.2
    mem0 mem1 del0 del1 place0 place1 only0 only1 honest0 honest1 after0 after1 depth0 depth1)

/-- info: 'ModalDistribution.LowerBound.TripleQuorumLower.cap_three_boundary' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cap_three_boundary

end ModalDistribution.LowerBound.TripleQuorumLower
