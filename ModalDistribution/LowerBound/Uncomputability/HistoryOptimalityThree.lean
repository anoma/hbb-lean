import ModalDistribution.LowerBound.TopologyOptimum.PrincipalTopologyOptimum
import ModalDistribution.LowerBound.Uncomputability.HistoryOptimalityReduction

/-! # Exact three-versus-five values in the history-sensitive reduction

When the bounded computation never succeeds, echo certificates serve every
eligible target at depth three. Every instance in the family has optimum at
least three, witnessed by an outside-base designated deliverer. Thus the
history-sensitive family has exact optimum three on non-success and five on
success. This is not a finite exposure-table construction.
-/
namespace ModalDistribution.LowerBound.TopologyDepth.EchoThree

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds (signature)
open HBB4.Stable.Construction (append mem_append append_subset append_mem append_sequential_iff)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

/-- A proposal, parallel echoes by the target quorum, and the specified
delivery give a depth-three prefix on any quorum. -/
theorem attains (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (Proto : Protocol (signature V) P (σ V))
    (includePrefix : ∀ M : Model (signature V) P, M.learner = T → corrOf (σ V) M = κ →
      PaddedEcho.Rules T 0 M.history → M ∈ Proto.executions)
    (admitPrefix : ∀ M : Model (signature V) P, M.learner = T → corrOf (σ V) M = κ →
      (∀ p, isSequential p M.history.val) → Proto.env M)
    (ps₀ : List P) (allP : ∀ p, p ∈ ps₀) (target : Synthesis.Target T) :
    ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Synthesis.Within 3 target M := by
  classical
  obtain ⟨p,hp,hne⟩ := target.other
  let ps := ps₀.filter (fun q => decide (q ∈ target.quorum))
  have list (q : P) : q ∈ ps ↔ q ∈ target.quorum := by simp [ps,allP]
  let a := target.learner
  let v := target.value
  let q := target.deliverer
  let S := QuorumRounds.history ps p a v 2
  let K := append S q (.some ⟨.deliverSlow,[a,v]⟩)
  let d : World P (Event V) := (q,.some ⟨.deliverSlow,[a,v]⟩,S.val)
  let prop := QuorumRounds.event ps p a v 0 p
  have actor (k : Nat) : p ∈ QuorumRounds.actors ps p k := by
    by_cases zero : k = 0
    · simp [QuorumRounds.actors,zero]
    · simpa [QuorumRounds.actors,zero] using (list p).mpr hp
  have propS : prop ∈ S.val := Layers.event_mem _ _ (by decide) (actor 0)
  have dK : d ∈ K.val := append_mem _ _ _
  have seq (z : P) : isSequential z K.val :=
    append_sequential_iff.mpr (Layers.sequential _ _ 2 z)
  have permitted : PaddedEcho.Rules T 0 K := by
    intro w hw E hE
    rcases mem_append.mp hw with rfl | hw
    · right; right
      refine ⟨a,v,rfl,⟨target.quorum,target.quorum_ok,?_⟩,Nat.zero_le _⟩
      intro z hz
      refine ⟨QuorumRounds.event ps p a v 1 z,Layers.event_mem _ _ (by decide) ?_,rfl,rfl⟩
      simpa [QuorumRounds.actors] using (list z).mpr hz
    · obtain ⟨k,hk,z,hz,rfl⟩ := (Layers.mem_time _ _ _ _).mp hw
      have shape : k = 0 ∨ k = 1 := by omega
      rcases shape with rfl | rfl
      · exact Or.inl ⟨v,rfl⟩
      · right; left
        refine ⟨v,rfl,⟨prop,Layers.event_mem _ _ (by decide) (actor 0),rfl⟩,?_⟩
        intro w hw _ u hE
        obtain ⟨j,hj,z,hz,rfl⟩ := (Layers.mem_time _ _ _ _).mp hw
        have zero : j = 0 := by omega
        subst j
        cases hE
  let M0 := PaddedEcho.run T κ ∅ K
  have corr : corrOf (σ V) M0 = κ := PaddedEcho.run_corr ..
  obtain ⟨M,exec,fair,env,top,_,live,sub,new⟩ :=
    Proto.fair_completion M0 (includePrefix M0 rfl corr permitted) (admitPrefix M0 rfl corr seq)
      target.quorum (fun z _ => seq z)
  have propM : prop ∈ M.history.val := sub prop (append_subset _ _ _ prop propS)
  have dM : d ∈ M.history.val := sub d dK
  have unique {w : World P (Event V)} (hw : w ∈ M.history.val) {u : V}
      (hE : w.event = .some ⟨.propose,[u]⟩) : w = prop ∧ u = v := by
    by_cases old : w ∈ K.val
    · rcases mem_append.mp old with rfl | hw
      · cases hE
      · obtain ⟨k,hk,z,hz,rfl⟩ := (Layers.mem_time _ _ _ _).mp hw
        have shape : k = 0 ∨ k = 1 := by omega
        rcases shape with rfl | rfl
        · have same : z = p := by simpa [QuorumRounds.actors] using hz
          subst z
          exact ⟨rfl,by
            have hs := (congrArg Signature.Event.args (MaybeEvent.some.inj hE)).symm
            simp at hs; exact hs⟩
        · cases hE
    · exact ((new w hw old).2 u hE).elim
  refine ⟨M,exec,env,fair,live,?_,⟨prop,propM,rfl,fun w hw u hE => (unique hw hE).1⟩,
    d,dM,ofEvent_iff.mpr ⟨rfl,dM⟩,rfl,?_,?_,?_,?_⟩
  · refine ⟨⟨target.quorum,top ▸ target.quorum_ok,fun z hz => (live z _).mpr hz⟩,
      ⟨v,⟨prop,propM,ofEvent_iff.mpr ⟨rfl,propM⟩⟩,?_⟩,
      d,dM,(live q _).mpr target.member,prop,propS,ofEvent_iff.mpr ⟨rfl,propM⟩⟩
    rintro u ⟨w,hw,hE⟩
    exact (unique hw (ofEvent_iff.mp hE).1).2
  · refine ⟨target.member,?_⟩
    intro w hw
    obtain ⟨k,_,z,hz,rfl⟩ := (Layers.mem_time _ _ _ _).mp hw
    by_cases zero : k = 0
    · subst k
      have same : z = p := by simpa [QuorumRounds.actors] using hz
      exact same ▸ hp
    · exact (list z).mp (by simpa [QuorumRounds.actors,zero] using hz)
  · intro z
    apply isSequential_of_events_in (H' := K.val) _ (seq z)
    intro w hw _
    exact (mem_cone.mp hw).elim (fun eq => eq ▸ dK) (K.time_subset dK w)
  · intro w hw hq
    refine ⟨prop,?_,v,rfl⟩
    rcases mem_cone.mp hw with rfl | hw
    · exact propS
    · obtain ⟨k,_,z,hz,rfl⟩ := (Layers.mem_time _ _ _ _).mp hw
      have positive : 0 < k := by
        cases k with
        | zero =>
          have same : z = p := by simpa [QuorumRounds.actors] using hz
          exact (hne (same.symm.trans hq)).elim
        | succ k => omega
      exact Layers.event_mem _ _ positive (actor 0)
  · exact Nat.le_of_eq (Layers.height_time _ _ (fun k => ⟨p,actor k⟩) 2)

end ModalDistribution.LowerBound.TopologyDepth.EchoThree

namespace ModalDistribution.LowerBound.HistoryOptimalityObstruction.Finite.Three

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds (symbols)
open TopologyDepth.Synthesis
open HBB4.Stable.Construction (append mem_append append_subset append_mem append_sequential_iff)
open scoped Formula PreHistory

abbrev H := History P Sig.EventType
abbrev W := World P Sig.EventType
abbrev Mdl := Model Sig P

theorem main_member (R : Nat → Prop) {M : Mdl} (ht : M.learner = T)
    (hk : corrOf σ M = κ R) (he : EnvOK σ M) : ∃ q ∈ Q, isSequential q M.history.val := by
  exact main_witness R (HBB4.env_of_budget _ (B := 1) (fun _ => Nat.le_refl _) M he
    (coherent R hk) (depth_one R hk)) ht hk

theorem envOK_of_none (R : Nat → Prop) (none : ∀ n, ¬ R n) {M : Mdl}
    (ht : M.learner = T) (hk : corrOf σ M = κ R)
    (main : ∃ q ∈ Q, isSequential q M.history.val) : EnvOK σ M := by
  intro w hw a b hab
  apply (sat_diamond_pair_iff M w a b Formula.seq).mpr
  intro U hU V hV
  rw [ht] at hU hV
  have corr : κ R w.place w.time a b := by
    change corrOf σ M w.place w.time a b at hab
    rwa [hk] at hab
  rcases corr with ⟨rfl,rfl⟩ | ⟨rfl,rfl,hK⟩
  · obtain ⟨q,hq,hs⟩ := main
    exact ⟨q,⟨(principal 0 U).mp hU hq,(principal 0 V).mp hV hq⟩,isSequential_of_possible hw hs⟩
  · have hs : isSequential (2 : P) w.time := by
      rcases ((K_iff R σ 5 (0 : Fin 2) (2 : P) (3 : P) w.time).mp hK).1 with hs | ⟨_,_,hev⟩
      · exact hs
      · obtain ⟨_,_,n,_,hn⟩ := hev
        exact (none n hn).elim
    exact ⟨(2 : P),⟨(principal 1 U).mp hU rfl,(principal 1 V).mp hV rfl⟩,hs⟩

theorem envOK_of_two (R : Nat → Prop) {M : Mdl} (ht : M.learner = T)
    (hk : corrOf σ M = κ R) (main : ∃ q ∈ Q, isSequential q M.history.val)
    (two : isSequential (2 : P) M.history.val) : EnvOK σ M := by
  intro w hw a b hab
  apply (sat_diamond_pair_iff M w a b Formula.seq).mpr
  intro U hU V hV
  rw [ht] at hU hV
  have corr : κ R w.place w.time a b := by
    change corrOf σ M w.place w.time a b at hab
    rwa [hk] at hab
  rcases corr with ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩
  · obtain ⟨q,hq,hs⟩ := main
    exact ⟨q,⟨(principal 0 U).mp hU hq,(principal 0 V).mp hV hq⟩,isSequential_of_possible hw hs⟩
  · exact ⟨(2 : P),⟨(principal 1 U).mp hU rfl,(principal 1 V).mp hV rfl⟩,
      isSequential_of_possible hw two⟩

theorem standard_of_two (R : Nat → Prop) {M : Mdl} (ht : M.learner = T)
    (hk : corrOf σ M = κ R) (main : ∃ q ∈ Q, isSequential q M.history.val)
    (two : isSequential (2 : P) M.history.val) : standard R M :=
  ⟨HBB4.env_of_budget _ (B := 1) (fun _ => Nat.le_refl _) M (envOK_of_two R ht hk main two)
    (coherent R hk) (depth_one R hk),ht,hk⟩

theorem echoStable (R : Nat → Prop) (none : ∀ n, ¬ R n) :
    PaddedEcho.EnvironmentStable T (κ R) 0 := by
  intro M ht hk he H _ same Live
  obtain ⟨q,hq,hs⟩ := main_member R ht hk he
  exact envOK_of_none R none rfl (PaddedEcho.run_corr ..) ⟨q,hq,(same q).mpr hs⟩

abbrev participants : List P := List.finRange 5
abbrev values : List (Fin 2) := List.finRange 2
theorem allP (p : P) : p ∈ participants := List.mem_ofFn.mpr ⟨p,rfl⟩
theorem allV (v : Fin 2) : v ∈ values := List.mem_ofFn.mpr ⟨v,rfl⟩

noncomputable def protocol (R : Nat → Prop) (none : ∀ n, ¬ R n) : Protocol Sig P σ :=
  PaddedEcho.protocol T (κ R) 0 (echoStable R none) participants allP values allV

theorem environment_eq (R : Nat → Prop) (none : ∀ n, ¬ R n) :
    (protocol R none).env = standard R := by
  funext M
  apply propext
  constructor
  · rintro ⟨ht,hk,he⟩
    exact ⟨HBB4.env_of_budget _ (B := 1) (fun _ => Nat.le_refl _) M he
      (coherent R hk) (depth_one R hk),ht,hk⟩
  · intro he
    exact ⟨he.2.1,he.2.2,he.1.1.correlationSeq⟩

theorem correct (R : Nat → Prop) (none : ∀ n, ¬ R n) : (protocol R none).Correct := by
  apply PaddedEcho.correct T (κ R) 0 (echoStable R none) participants allP values allV base principal
  intro M _ _ hk _ a b hc
  have corr : κ R 0 M.history.val a b := by
    have h := hc 0
    change corrOf PaddedEcho.symbols M 0 M.history.val a b at h
    rwa [hk] at h
  exact corr.elim (fun h => h.1.trans h.2.symm) (fun h => h.1.trans h.2.1.symm)

theorem hiding_completion (R : Nat → Prop) (none : ∀ n, ¬ R n) :
    (protocol R none).HidingCompletion :=
  PaddedEcho.hiding_completion T (κ R) 0 (echoStable R none) participants allP values allV

/-- On non-success the same local echo rules serve all values, learners,
quorums and designated deliverers at depth three. -/
theorem upper_three (R : Nat → Prop) (none : ∀ n, ¬ R n) :
    Realizable (standard R) (Within (T := T) 3) := by
  refine ⟨protocol R none,correct R none,hiding_completion R none,environment_eq R none,
    fun _ hf => hf.1,?_⟩
  apply TopologyDepth.EchoThree.attains T (κ R) (protocol R none) _ _ participants allP
  · intro M ht _ hr
    change PaddedEcho.Rules M.learner 0 M.history
    rw [ht]
    exact hr
  · intro M ht hk seq
    exact ⟨ht,hk,envOK_of_none R none ht hk ⟨0,Or.inl rfl,seq 0⟩⟩

def outsideQuorum : Set P := fun p => p = 0 ∨ p = 1 ∨ p = 4

def outsideTarget : Target T where
  learner := 0
  value := 0
  quorum := outsideQuorum
  quorum_ok := (principal 0 outsideQuorum).mpr (fun p hp =>
    hp.elim Or.inl (fun h => Or.inr (Or.inl h)))
  deliverer := 4
  member := Or.inr (Or.inr rfl)
  other := ⟨0,Or.inl rfl,by decide⟩

/-- The outside-deliverer obstruction applies uniformly, including when the
history-sensitive gate has a successful computation. -/
theorem outside_lower (R : Nat → Prop) (Proto : Protocol Sig P σ)
    (hc : Proto.Correct) (hEnv : Proto.env = standard R)
    {M : Mdl} (exec : M ∈ Proto.executions) (env : standard R M)
    {v u : Fin 2} (different : v ≠ u)
    (unique : ∃ s ∈ M.history.val, s.event = .some ⟨.propose,[v]⟩ ∧
      ∀ w ∈ M.history.val, ∀ z, w.event = .some ⟨.propose,[z]⟩ → w = s)
    {d : W} (mem : d ∈ M.history.val) (deliver : ⟪d⟫ ⊨[M] σ.deliver (0 : Fin 2) v)
    (place : d.place = 4) (honly : UsesOnly outsideQuorum d) (honest : HonestCone d) :
    3 ≤ worldDepth d := by
  apply Classical.byContradiction
  intro shallow
  obtain ⟨s,hs,hsv,only⟩ := unique
  let C := coneHist M.history d mem
  have subC : C.val ⊆ M.history.val := by
    intro w hw
    exact (mem_cone.mp hw).elim (fun h => h ▸ mem) (M.history.time_subset mem w)
  have noC2 : ∀ w ∈ C.val, w.place ≠ (2 : P) := by
    intro w hw htwo
    have hq := (mem_cone.mp hw).elim (fun eq => eq ▸ honly.1) (honly.2 w)
    change w.place = 0 ∨ w.place = 1 ∨ w.place = 4 at hq
    rw [htwo] at hq
    rcases hq with hq | hq | hq <;> contradiction
  have initial {w : W} (hw : w ∈ C.val) (hne : w ≠ d) : ∀ z, ¬ z ≪ w := by
    intro z hz
    have before := (mem_cone.mp hw).resolve_left hne
    have h1 := worldDepth_pos z
    have h2 := worldDepth_lt_of_accessible hz
    have h3 := worldDepth_lt_of_accessible before
    omega
  let Pr : W → Prop := fun w => w ≠ d ∧ ∀ z, w.event ≠ .some ⟨.propose,[z]⟩
  have down : ∀ w ∈ C.val, Pr w → ∀ z, z ≪ w → Pr z := by
    intro w hw hp z hz
    exact (initial hw hp.1 z hz).elim
  let A := filterHist C Pr down
  have subA : A.val ⊆ M.history.val := fun w hw => subC w (mem_filterHist.mp hw).1
  have seqA (p : P) : isSequential p A.val :=
    isSequential_of_events_in (fun _ hw _ => (mem_filterHist.mp hw).1) (honest p)
  obtain ⟨r,hr,hrs⟩ : ∃ r ∈ Q, r ≠ s.place := by
    by_cases h : s.place = 0
    · exact ⟨1,Or.inr rfl,by rw [h]; decide⟩
    · exact ⟨0,Or.inl rfl,Ne.symm h⟩
  have rC : ∀ w ∈ C.val, w.place = r → w ∈ A.val := by
    intro w hw hp
    apply mem_filterHist.mpr
    refine ⟨hw,?_,?_⟩
    · intro eq
      have bad : r = (4 : P) := hp.symm.trans (eq ▸ place)
      rcases hr with hr | hr <;> rw [hr] at bad <;> contradiction
    · intro z hE
      exact hrs (hp.symm.trans (congrArg World.place (only w (subC w hw) z hE)))
  let run (K : H) := PaddedEcho.run T (κ R) ∅ K
  have corrK (K : H) : corrOf σ (run K) = κ R := PaddedEcho.run_corr ..
  have execA : run A ∈ Proto.executions := by
    apply Proto.local_closure
    intro w hw _ _
    exact ⟨M,exec,env.2.1,env.2.2.trans (corrK A).symm,subA w hw⟩
  let prop : W := (0,.some ⟨.propose,[u]⟩,A.val)
  let B := append A 0 (.some ⟨.propose,[u]⟩)
  have memProp : prop ∈ B.val := append_mem _ _ _
  have execB : run B ∈ Proto.executions := by
    apply Proto.propose_free (run A) (run B) execA rfl rfl prop u rfl
    intro w
    exact mem_append.trans Or.comm
  let obs : W := (r,†,B.val)
  let K := append B r †
  have obsK : obs ∈ K.val := append_mem _ _ _
  have execK : run K ∈ Proto.executions := by
    apply Proto.local_closure
    intro w hw E hE
    rcases mem_append.mp hw with rfl | hw
    · cases hE
    · exact ⟨run B,execB,rfl,rfl,hw⟩
  have seqK (p : P) : isSequential p K.val :=
    append_sequential_iff.mpr (append_sequential_iff.mpr (seqA p))
  have noK2 : ∀ w ∈ K.val, w.place ≠ (2 : P) := by
    intro w hw htwo
    rcases mem_append.mp hw with rfl | hw
    · have bad : r = (2 : P) := htwo
      rcases hr with hr | hr <;> rw [hr] at bad <;> contradiction
    · rcases mem_append.mp hw with rfl | hw
      · exact (by decide : (0 : P) ≠ 2) htwo
      · exact noC2 w (mem_filterHist.mp hw).1 htwo
  have envK : Proto.env (run K) := hEnv ▸ standard_of_two R rfl (corrK K)
    ⟨r,hr,seqK r⟩ (seqK 2)
  obtain ⟨N,execN,fairN,envN,topN,corrN,liveN,subN,newN⟩ :=
    Proto.fair_completion (run K) execK envK Q (fun p _ => seqK p)
  have hrLive : IsLive σ N r N.history.val := (liveN _ _).mpr hr
  have hkN : corrOf σ N = κ R := corrN.trans (corrK K)
  have propN : prop ∈ N.history.val := subN prop (append_subset _ _ _ prop memProp)
  have obsN : obs ∈ N.history.val := subN obs obsK
  have uniqueN {w : W} (hw : w ∈ N.history.val) {z : Fin 2}
      (hE : w.event = .some ⟨.propose,[z]⟩) : z = u := by
    by_cases old : w ∈ K.val
    · rcases mem_append.mp old with rfl | hw
      · cases hE
      · rcases mem_append.mp hw with rfl | hw
        · have hs := (congrArg Signature.Event.args (MaybeEvent.some.inj hE)).symm
          simp at hs
          exact hs
        · exact ((mem_filterHist.mp hw).2.2 z hE).elim
    · exact ((newN w hw old).2 z hE).elim
  have quorumN : Q ∈ (N.learner (0 : Fin 2)).quorums := by
    rw [topN]
    exact (principal 0 Q).mpr (fun _ h => h)
  obtain ⟨e,he,hep,hE⟩ := hc.2.1 N execN envN fairN (0 : Fin 2) u
    ⟨Q,quorumN,fun p hp => (liveN p _).mpr hp⟩
    ⟨u,⟨prop,propN,ofEvent_iff.mpr ⟨rfl,propN⟩⟩,
      fun z ⟨w,hw,hwE⟩ => uniqueN hw (ofEvent_iff.mp hwE).1⟩
    ⟨obs,obsN,(liveN r _).mpr hr,prop,memProp,ofEvent_iff.mpr ⟨rfl,propN⟩⟩ r hrLive
  have noN2 : ∀ w ∈ N.history.val, w.place ≠ (2 : P) := by
    intro w hw htwo
    by_cases old : w ∈ K.val
    · exact noK2 w old htwo
    · have hq := (newN w hw old).1
      change w.place = 0 ∨ w.place = 1 at hq
      rw [htwo] at hq
      rcases hq with hq | hq <;> contradiction
  let F := unionHist N.history C
  have execF : run F ∈ Proto.executions := by
    apply Proto.local_closure
    intro w hw _ _
    rcases mem_unionHist.mp hw with hw | hw
    · exact ⟨N,execN,topN,hkN.trans (corrK F).symm,hw⟩
    · exact ⟨M,exec,env.2.1,env.2.2.trans (corrK F).symm,subC w hw⟩
  have seqF : isSequential r F.val := by
    apply isSequential_of_events_in (H' := N.history.val) _ (Proto.fair_sequential N fairN r hrLive)
    intro w hw hp
    exact (mem_unionHist.mp hw).elim id (fun hc => subN w
      (append_subset _ _ _ w (append_subset _ _ _ w (rC w hc hp))))
  have twoF : isSequential (2 : P) F.val :=
    isSequential_of_absent (fun w hw => (mem_unionHist.mp hw).elim (noN2 w) (noC2 w))
  have envF : Proto.env (run F) := hEnv ▸ standard_of_two R rfl (corrK F) ⟨r,hr,seqF⟩ twoF
  have hdF : d ∈ F.val := mem_unionHist.mpr (Or.inr (mem_cone.mpr (Or.inl rfl)))
  have heF : e ∈ F.val := mem_unionHist.mpr (Or.inl he)
  have corrF (p : P) : Correlated (run F) σ.correlationSymb (finalWorld (run F) p)
      (0 : Fin 2) (0 : Fin 2) := by
    change corrOf σ (run F) p F.val (0 : Fin 2) (0 : Fin 2)
    rw [corrK]
    exact Or.inl ⟨rfl,rfl⟩
  exact different (hc.1 _ execF envF (0 : Fin 2) (0 : Fin 2) v u corrF
    ⟨d,hdF,ofEvent_transfer deliver hdF⟩ ⟨e,heF,ofEvent_transfer hE heF⟩)

theorem lower_three (R : Nat → Prop) (n : Nat)
    (real : Realizable (standard R) (Within (T := T) n)) : 3 ≤ n := by
  obtain ⟨Proto,correct,_,env,_,all⟩ := real
  obtain ⟨M,exec,henv,_,_,_,unique,d,mem,deliver,place,only,honest,_,depth⟩ := all outsideTarget
  exact Nat.le_trans (outside_lower R Proto correct env exec (env ▸ henv)
    (u := (1 : Fin 2)) (by decide : (0 : Fin 2) ≠ 1) unique mem deliver place only honest) depth

theorem optimum_three (R : Nat → Prop) (none : ∀ n, ¬ R n) :
    first (standard R) T 5 = some 3 := by
  obtain ⟨n,eq,_,yes,minimal⟩ := optimum R
  have same : n = 3 := Nat.le_antisymm (minimal 3 (upper_three R none)) (lower_three R n yes)
  rwa [same] at eq

theorem optimum_three_iff (R : Nat → Prop) :
    first (standard R) T 5 = some 3 ↔ ∀ n, ¬ R n := by
  constructor
  · intro eq n hit
    have five := (optimum_five_iff R).mpr ⟨n,hit⟩
    have bad : (3 : Nat) = 5 := Option.some.inj (eq.symm.trans five)
    omega
  · exact optimum_three R

/-- The only two optimum values of this reduction family are three and five. -/
theorem optimum_three_or_five (R : Nat → Prop) :
    first (standard R) T 5 = some 3 ∨ first (standard R) T 5 = some 5 := by
  classical
  by_cases hit : ∃ n, R n
  · exact Or.inr ((optimum_five_iff R).mpr hit)
  · exact Or.inl (optimum_three R (fun n hn => hit ⟨n,hn⟩))

/-- The precise set of feasible delivery caps for every predicate in the
history-sensitive family. -/
theorem realizable_iff (R : Nat → Prop) (n : Nat) :
    Realizable (standard R) (Within (T := T) n) ↔
      3 ≤ n ∧ ((∃ k, R k) → 5 ≤ n) := by
  constructor
  · intro yes
    exact ⟨lower_three R n yes,fun hit => cap_lower R hit n yes⟩
  · rintro ⟨lower,large⟩
    classical
    have bounded : ∃ k, k ≤ n ∧ Realizable (standard R) (Within (T := T) k) := by
      by_cases hit : ∃ k, R k
      · exact ⟨5,large hit,upper_five R⟩
      · exact ⟨3,lower,upper_three R (fun k hk => hit ⟨k,hk⟩)⟩
    obtain ⟨k,bound,Proto,correct,hide,env,network,all⟩ := bounded
    refine ⟨Proto,correct,hide,env,network,?_⟩
    intro target
    obtain ⟨M,exec,henv,fair,live,happy,unique,d,mem,deliver,place,only,honest,after,depth⟩ := all target
    exact ⟨M,exec,henv,fair,live,happy,unique,d,mem,deliver,place,only,honest,after,
      Nat.le_trans depth bound⟩

/-- info: 'ModalDistribution.LowerBound.HistoryOptimalityObstruction.Finite.Three.optimum_three_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms optimum_three_iff

/-- info: 'ModalDistribution.LowerBound.HistoryOptimalityObstruction.Finite.Three.realizable_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realizable_iff

end ModalDistribution.LowerBound.HistoryOptimalityObstruction.Finite.Three
