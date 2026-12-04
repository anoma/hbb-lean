import ModalDistribution.LowerBound.TopologyOptimum.TopologyDepthZero

/-! # An exposure-based zero-budget instance with optimum three

There are three participants. Every learner has principal quorum `{0,1}`,
and all learners are always correlated. Echo certificates attain depth three
for every target. A delivery by participant `2` cannot have depth two: remove
its unique proposal, fairly complete with another proposed value and `{0,1}`
live, then graft the original delivery back. One principal-quorum participant
other than the original proposer remains sequential in the graft.
-/
namespace ModalDistribution.LowerBound.TopologyDepth.Principal

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append append_subset append_mem append_sequential_iff)
open scoped Formula PreHistory

abbrev P := Fin 3
abbrev V := Fin 2
abbrev H := History P (Event V)
abbrev W := World P (Event V)
abbrev Mdl := Model (signature V) P

def base : Set P := fun p => p = 0 ∨ p = 1

def T : Topology (signature V) P := fun _ =>
  HidingClockExclusion.principal base ⟨0,Or.inl rfl⟩

abbrev Environment := Synthesis.Zero.Environment T κTop

theorem envOK_of_seq {M : Mdl} (ht : M.learner = T) {p : P}
    (hp : p ∈ base) (hs : isSequential p M.history.val) : EnvOK (σ V) M := by
  intro w hw a b _
  apply (sat_diamond_pair_iff M w a b Formula.seq).mpr
  intro Q hQ R hR
  rw [ht] at hQ hR
  exact ⟨p,⟨hQ p hp,hR p hp⟩,isSequential_of_possible hw hs⟩

theorem sequential_member {M : Mdl} (ht : M.learner = T) (hk : corrOf (σ V) M = κTop)
    (he : EnvOK (σ V) M) : ∃ p ∈ base, isSequential p M.history.val := by
  have hQ : base ∈ (M.learner (0 : V)).quorums := by rw [ht]; exact fun _ h => h
  obtain ⟨p,hp,hs⟩ := (sat_diamond_pair_iff M (finalWorld M 0) (0 : V) (0 : V) Formula.seq).mp
    (he (PreHistory.happensBeforeEq_refl _) (correlated_of_top hk _ _ _)) base hQ base hQ
  exact ⟨p,hp.1,hs⟩

theorem standard_of_seq {M : Mdl} (ht : M.learner = T) (hk : corrOf (σ V) M = κTop)
    {p : P} (hp : p ∈ base) (hs : isSequential p M.history.val) : Environment M :=
  ⟨HBB4.Local.ThreeAcceptors.env_of_envOK (envOK_of_seq ht hp hs) hk,ht,hk⟩

theorem stable : PaddedEcho.EnvironmentStable T κTop 0 := by
  intro M ht hk he H _ same Live
  obtain ⟨p,hp,hs⟩ := sequential_member ht hk he
  exact envOK_of_seq rfl hp ((same p).mpr hs)

abbrev participants : List P := List.finRange 3
abbrev values : List V := List.finRange 2
theorem allP (p : P) : p ∈ participants := List.mem_ofFn.mpr ⟨p,rfl⟩
theorem allV (v : V) : v ∈ values := List.mem_ofFn.mpr ⟨v,rfl⟩

/-- The complete local echo protocol, including finite hiding completion. -/
def protocol : Protocol (signature V) P (σ V) :=
  PaddedEcho.protocol T κTop 0 stable participants allP values allV

theorem environment_eq : protocol.env = Environment := by
  funext M
  apply propext
  constructor
  · rintro ⟨ht,hk,he⟩
    exact ⟨HBB4.Local.ThreeAcceptors.env_of_envOK he hk,ht,hk⟩
  · intro he
    exact ⟨he.2.1,he.2.2,he.1.1.correlationSeq⟩

theorem hiding_completion : protocol.HidingCompletion :=
  PaddedEcho.hiding_completion T κTop 0 stable participants allP values allV

/-- A common principal quorum makes every signer of a delivered certificate
live whenever the Cascade Termination premise holds. -/
theorem correct : protocol.Correct := by
  refine ⟨?_,?_,?_⟩
  · intro M hr he a b v u hc ⟨d,hd,hD⟩ ⟨e,he',hE⟩
    exact PaddedEcho.certificates_agree hr he.2.2 hc hd he'
      (PaddedEcho.delivery_rule hr hd (ofEvent_iff.mp hD).1).1
      (PaddedEcho.delivery_rule hr he' (ofEvent_iff.mp hE).1).1
  · intro M hr he hf l v hQ hU hO p hp
    have every := PaddedEcho.live_echoes_unique hr hf hU hO
    obtain ⟨Q,hQ,live⟩ := hQ
    have cert : ⊨[M] □ᶠ↓[[l]] ((σ V).live ∧ᶠ PaddedEcho.echo v) := by
      intro q
      apply quorum_exists_iff.mpr
      refine ⟨Q,hQ,fun r hr => ?_⟩
      obtain ⟨w,hw,hp,hE⟩ := every r (live r hr)
      exact ⟨w,hw,hp,Sat.and_intro M w (live_at_event hf.1 (live r hr) hw hp) hE⟩
    exact PaddedEcho.deliver_of_live_echo_quorum hf cert p hp
  · intro M hr he hf a b v _ liveQuorum ⟨d,hd,hD⟩ p hp
    obtain ⟨Q,hQ,cert⟩ := (PaddedEcho.delivery_rule hr hd (ofEvent_iff.mp hD).1).1
    obtain ⟨R,hR,live⟩ := liveQuorum
    have baseQ : base ⊆ Q := by rw [he.1] at hQ; exact hQ
    have baseR : base ⊆ R := by rw [he.1] at hR; exact hR
    have quorum : base ∈ (M.learner b).quorums := by rw [he.1]; exact fun _ h => h
    have all : ⊨[M] □ᶠ↓[[b]] ((σ V).live ∧ᶠ PaddedEcho.echo v) := by
      intro q
      apply quorum_exists_iff.mpr
      refine ⟨base,quorum,fun r hr => ?_⟩
      obtain ⟨w,hw,hp,hE⟩ := cert r (baseQ hr)
      have hm := M.history.time_subset hd w hw
      exact ⟨w,hm,hp,Sat.and_intro M w (live_at_event hf.1 (live r (baseR hr)) hm hp)
        (ofEvent_iff.mpr ⟨hE,hm⟩)⟩
    exact PaddedEcho.deliver_of_live_echo_quorum hf all p hp

/-- The lower bound permits arbitrary initial auxiliary events. They are
retained when replacing the initial proposal by an opposing proposal. -/
theorem outside_lower (Proto : Protocol (signature V) P (σ V))
    (hc : Proto.Correct) (hEnv : Proto.env = Environment)
    {M : Mdl} (exec : M ∈ Proto.executions) (env : Environment M)
    {a v u : V} (different : v ≠ u)
    (unique : ∃ s ∈ M.history.val, s.event = .some ⟨.propose,[v]⟩ ∧
      ∀ w ∈ M.history.val, ∀ z, w.event = .some ⟨.propose,[z]⟩ → w = s)
    {d : W} (mem : d ∈ M.history.val) (deliver : ⟪d⟫ ⊨[M] (σ V).deliver a v)
    (place : d.place = 2) (honest : HonestCone d) :
    3 ≤ worldDepth d := by
  apply Classical.byContradiction
  intro shallow
  obtain ⟨s,hs,hsv,only⟩ := unique
  let C := coneHist M.history d mem
  have subC : C.val ⊆ M.history.val := by
    intro w hw
    exact (mem_cone.mp hw).elim (fun h => h ▸ mem) (M.history.time_subset mem w)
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
  obtain ⟨r,hr,hrs⟩ : ∃ r ∈ base, r ≠ s.place := by
    by_cases h : s.place = 0
    · exact ⟨1,Or.inr rfl,by rw [h]; decide⟩
    · exact ⟨0,Or.inl rfl,Ne.symm h⟩
  have rC : ∀ w ∈ C.val, w.place = r → w ∈ A.val := by
    intro w hw hp
    apply mem_filterHist.mpr
    refine ⟨hw,?_,?_⟩
    · intro eq
      have bad : r = (2 : P) := hp.symm.trans (eq ▸ place)
      rcases hr with hr | hr <;> rw [hr] at bad <;> contradiction
    · intro z hE
      exact hrs (hp.symm.trans (congrArg World.place (only w (subC w hw) z hE)))
  let run (K : H) := PaddedEcho.run T κTop ∅ K
  have corrK (K : H) : corrOf (σ V) (run K) = κTop := PaddedEcho.run_corr ..
  have execA : run A ∈ Proto.executions := by
    apply Proto.local_closure
    intro w hw _ _
    exact ⟨M,exec,env.2.1,env.2.2.trans (corrK A).symm,subA w hw⟩
  let prop : W := (s.place,.some ⟨.propose,[u]⟩,A.val)
  let B := append A s.place (.some ⟨.propose,[u]⟩)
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
  have envK : Proto.env (run K) := hEnv ▸ standard_of_seq rfl (corrK K) hr (seqK r)
  obtain ⟨N,execN,fairN,envN,topN,corrN,liveN,subN,newN⟩ :=
    Proto.fair_completion (run K) execK envK base (fun p _ => seqK p)
  have hrLive : IsLive (σ V) N r N.history.val := (liveN _ _).mpr hr
  have hkN : corrOf (σ V) N = κTop := corrN.trans (corrK K)
  have propN : prop ∈ N.history.val := subN prop (append_subset _ _ _ prop memProp)
  have obsN : obs ∈ N.history.val := subN obs obsK
  have uniqueN {w : W} (hw : w ∈ N.history.val) {z : V}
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
  have quorumN : base ∈ (N.learner a).quorums := by rw [topN]; exact fun _ h => h
  obtain ⟨e,he,hep,hE⟩ := hc.2.1 N execN envN fairN a u
    ⟨base,quorumN,fun p hp => (liveN p _).mpr hp⟩
    ⟨u,⟨prop,propN,ofEvent_iff.mpr ⟨rfl,propN⟩⟩,
      fun z ⟨w,hw,hwE⟩ => uniqueN hw (ofEvent_iff.mp hwE).1⟩
    ⟨obs,obsN,(liveN r _).mpr hr,prop,memProp,ofEvent_iff.mpr ⟨rfl,propN⟩⟩ r hrLive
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
  have envF : Proto.env (run F) := hEnv ▸ standard_of_seq rfl (corrK F) hr seqF
  have hdF : d ∈ F.val := mem_unionHist.mpr (Or.inr (mem_cone.mpr (Or.inl rfl)))
  have heF : e ∈ F.val := mem_unionHist.mpr (Or.inl he)
  exact different (hc.1 _ execF envF a a v u (fun p => correlated_of_top (corrK F) _ _ _)
    ⟨d,hdF,ofEvent_transfer deliver hdF⟩ ⟨e,heF,ofEvent_transfer hE heF⟩)

theorem attains (target : Synthesis.Target T) :
    ∃ M ∈ protocol.executions, protocol.env M ∧ protocol.fair M ∧ Synthesis.Within 3 target M := by
  open PaddedEcho.Witness in
  obtain ⟨p,r,hp,hr,hpr,hpq,pair⟩ : ∃ p r : P, p ∈ base ∧ r ∈ base ∧ p ≠ r ∧
      p ≠ target.deliverer ∧ (∀ z ∈ base, z = p ∨ z = r) := by
    by_cases h : target.deliverer = 0
    · exact ⟨1,0,Or.inr rfl,Or.inl rfl,by decide,by rw [h]; decide,
        fun z hz => hz.elim (fun eq => Or.inr eq) (fun eq => Or.inl eq)⟩
    · exact ⟨0,1,Or.inl rfl,Or.inr rfl,by decide,Ne.symm h,fun _ hz => hz⟩
  let a := target.learner
  let v := target.value
  let q := target.deliverer
  let S := PaddedEcho.Witness.echoes p r v
  let K := append S q (.some ⟨.deliverSlow,[a,v]⟩)
  let d : W := (q,.some ⟨.deliverSlow,[a,v]⟩,S.val)
  let prop : W := PaddedEcho.Witness.proposal p v
  have propS : prop ∈ S.val := PaddedEcho.Witness.mem_echoes.mpr (Or.inr (Or.inr rfl))
  have dK : d ∈ K.val := append_mem _ _ _
  have seq (z : P) : isSequential z K.val :=
    append_sequential_iff.mpr (PaddedEcho.Witness.echoes_sequential p r hpr v z)
  have permitted : PaddedEcho.Rules T 0 K := by
    intro w hw E hE
    rcases mem_append.mp hw with rfl | hw
    · right; right
      refine ⟨a,v,rfl,⟨base,(fun _ h => h),?_⟩,Nat.zero_le _⟩
      intro z hz
      have echoS : PaddedEcho.Witness.echoWorld p z v ∈ S.val := by
        rcases pair z hz with rfl | rfl
        · exact PaddedEcho.Witness.mem_echoes.mpr (Or.inl rfl)
        · exact PaddedEcho.Witness.mem_echoes.mpr (Or.inr (Or.inl rfl))
      exact ⟨_,echoS,rfl,rfl⟩
    · rcases PaddedEcho.Witness.mem_echoes.mp hw with rfl | rfl | rfl
      · right; left
        refine ⟨v,rfl,⟨prop,mem_singleHist.mpr rfl,rfl⟩,?_⟩
        intro z hz _ u hu
        obtain rfl := mem_singleHist.mp hz
        cases hu
      · right; left
        refine ⟨v,rfl,⟨prop,mem_singleHist.mpr rfl,rfl⟩,?_⟩
        intro z hz _ u hu
        obtain rfl := mem_singleHist.mp hz
        cases hu
      · exact Or.inl ⟨v,rfl⟩
  let M0 := PaddedEcho.run T κTop ∅ K
  have env0 : protocol.env M0 :=
    ⟨rfl,PaddedEcho.run_corr ..,envOK_of_seq rfl hp (seq p)⟩
  obtain ⟨M,exec, fair,henv,top,_,live,sub,new⟩ :=
    protocol.fair_completion M0 permitted env0 target.quorum (fun z _ => seq z)
  have propM : prop ∈ M.history.val := sub prop (append_subset _ _ _ prop propS)
  have dM : d ∈ M.history.val := sub d dK
  have unique {w : W} (hw : w ∈ M.history.val) {u : V}
      (hE : w.event = .some ⟨.propose,[u]⟩) : w = prop ∧ u = v := by
    by_cases old : w ∈ K.val
    · rcases mem_append.mp old with rfl | hw
      · cases hE
      · rcases PaddedEcho.Witness.mem_echoes.mp hw with rfl | rfl | rfl
        · cases hE
        · cases hE
        · exact ⟨rfl,by
            have hs := (congrArg Signature.Event.args (MaybeEvent.some.inj hE)).symm
            simp at hs; exact hs⟩
    · exact ((new w hw old).2 u hE).elim
  have baseQ : base ⊆ target.quorum := target.quorum_ok
  refine ⟨M,exec,henv,fair,live,?_,⟨prop,propM,rfl,fun w hw u hE => (unique hw hE).1⟩,
    d,dM,ofEvent_iff.mpr ⟨rfl,dM⟩,rfl,?_,?_,?_,?_⟩
  · refine ⟨⟨target.quorum,top ▸ target.quorum_ok,fun z hz => (live z _).mpr hz⟩,
      ⟨v,⟨prop,propM,ofEvent_iff.mpr ⟨rfl,propM⟩⟩,?_⟩,
      d,dM,(live q _).mpr target.member,prop,propS,ofEvent_iff.mpr ⟨rfl,propM⟩⟩
    rintro u ⟨w,hw,hE⟩
    exact (unique hw (ofEvent_iff.mp hE).1).2
  · refine ⟨target.member,?_⟩
    intro w hw
    rcases PaddedEcho.Witness.mem_echoes.mp hw with rfl | rfl | rfl
    · exact baseQ hp
    · exact baseQ hr
    · exact baseQ hp
  · intro z
    apply isSequential_of_events_in (H' := K.val) _ (seq z)
    intro w hw _
    exact (mem_cone.mp hw).elim (fun eq => eq ▸ dK) (K.time_subset dK w)
  · intro w hw hq
    rcases mem_cone.mp hw with rfl | hw
    · exact ⟨prop,propS,v,rfl⟩
    · rcases PaddedEcho.Witness.mem_echoes.mp hw with rfl | rfl | rfl
      · exact ⟨prop,mem_singleHist.mpr rfl,v,rfl⟩
      · exact ⟨prop,mem_singleHist.mpr rfl,v,rfl⟩
      · exact (hpq hq).elim
  · exact Nat.le_of_eq (PaddedEcho.Witness.height_echoes p r v)

theorem realizable_three : Synthesis.Realizable Environment (Synthesis.Within (T := T) 3) :=
  ⟨protocol,correct,hiding_completion,environment_eq,fun _ hf => hf.1,attains⟩

theorem lower (n : Nat) (real : Synthesis.Realizable Environment (Synthesis.Within (T := T) n)) :
    3 ≤ n := by
  let target : Synthesis.Target T :=
    ⟨0,0,Set.univ,(fun _ _ => trivial),2,trivial,⟨0,trivial,by decide⟩⟩
  obtain ⟨Proto,correct,_,env,_,all⟩ := real
  obtain ⟨M,exec,henv,_,_,_,unique,d,mem,deliver,place,_,honest,_,depth⟩ := all target
  exact Nat.le_trans (outside_lower Proto correct env exec (env ▸ henv)
    (u := (1 : V)) (by decide : (0 : V) ≠ 1) unique mem deliver place honest) depth

theorem optimum_three : Synthesis.first Environment T 4 = some 3 := by
  have real4 : Synthesis.Realizable Environment (Synthesis.Within (T := T) 4) := by
    obtain ⟨Proto,correct,hide,env,network,all⟩ := realizable_three
    refine ⟨Proto,correct,hide,env,network,?_⟩
    intro target
    obtain ⟨M,exec,henv,fair,live,happy,unique,d,mem,deliver,place,only,honest,after,depth⟩ := all target
    exact ⟨M,exec,henv,fair,live,happy,unique,d,mem,deliver,place,only,honest,after,
      Nat.le_trans depth (by decide)⟩
  obtain ⟨n,eq,_,yes,minimal⟩ := Synthesis.first_spec T κTop Environment (fun _ he => he.2) 4 real4
  have same : n = 3 := Nat.le_antisymm (minimal 3 realizable_three) (lower n yes)
  rwa [same] at eq

/-- Every candidate depth is classified on this instance. -/
theorem realizable_iff (n : Nat) :
    Synthesis.Realizable Environment (Synthesis.Within (T := T) n) ↔ 3 ≤ n := by
  constructor
  · exact lower n
  · intro hn
    obtain ⟨Proto,correct,hide,env,network,all⟩ := realizable_three
    refine ⟨Proto,correct,hide,env,network,?_⟩
    intro target
    obtain ⟨M,exec,henv,fair,live,happy,unique,d,mem,deliver,place,only,honest,after,depth⟩ := all target
    exact ⟨M,exec,henv,fair,live,happy,unique,d,mem,deliver,place,only,honest,after,
      Nat.le_trans depth hn⟩

/-- info: 'ModalDistribution.LowerBound.TopologyDepth.Principal.outside_lower' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outside_lower

/-- info: 'ModalDistribution.LowerBound.TopologyDepth.Principal.optimum_three' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms optimum_three

end ModalDistribution.LowerBound.TopologyDepth.Principal
