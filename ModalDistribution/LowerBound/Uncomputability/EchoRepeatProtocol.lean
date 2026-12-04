import ModalDistribution.LowerBound.Uncomputability.EchoHistoryCompletion
import ModalDistribution.LowerBound.Uncomputability.EchoConditionalCorrelation
import ModalDistribution.LowerBound.FiniteHistories.EnvironmentOperations

/-! # An echo protocol with a finite non-null receipt

A live designated participant that has echoed a value also echoes that same
value once with the earlier echo in its strict past. The existential obligation
needs only one extra echo and does not require an infinite sequence of repeats.
The added echo is made from the visible saturated history, so hiding completion
is retained and every previously admitted target prefix is retained.
-/

namespace ModalDistribution.LowerBound.PaddedEcho

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds (signature)
open HBB4.Stable.Construction (append mem_append append_subset append_mem)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

def RepeatAt (p : P) (M : Model (signature V) P) : Prop :=
  IsLive symbols M p M.history.val → ∀ v, OccursAt M p (echo v) →
    ∃ d ∈ M.history.val, d.place = p ∧ d.event = .some ⟨.echo,[v]⟩ ∧
      ∃ e ∈ d.time, e.place = p ∧ e.event = .some ⟨.echo,[v]⟩

def FairRepeat (p : P) (M : Model (signature V) P) : Prop := Fair M ∧ RepeatAt p M

namespace Completion

omit [Nonempty P] in
theorem same_echo_of_sequential {T : Topology (signature V) P} {N : Nat}
    {H : History P (signature V).EventType} (hr : Rules T N H)
    {p : P} (seq : isSequential p H.val) {v u : V}
    (hv : Present H p (.echo v)) (hu : Present H p (.echo u)) : v = u := by
  obtain ⟨s,hs,hsp,hsE⟩ := hv
  obtain ⟨t,ht,htp,htE⟩ := hu
  rcases seq s t hs ht hsp htp with st | ts | eq
  · exact (echo_rule hr ht htE).2 s st (hsp.trans htp.symm) v hsE
  · exact ((echo_rule hr hs hsE).2 t ts (htp.trans hsp.symm) u htE).symm
  · subst t
    have ha := congrArg Signature.Event.args (MaybeEvent.some.inj (hsE.symm.trans htE))
    simp [Action.atom] at ha; exact ha

omit [Nonempty P] in
theorem repeat_extension {T : Topology (signature V) P} {N : Nat}
    {A W H : History P (signature V).EventType} {Live : Set P}
    (hg : Good T N A W Live H)
    (visible : ∀ t ∈ A.val, t.place ∈ Live → t ∈ W.val)
    (liveSeq : ∀ p ∈ Live, isSequential p A.val) (repeatAuthor : P) :
    ∃ J, Good T N A W Live J ∧ H.val ⊆ J.val ∧
      (∀ u ∈ J.val, ∃ s ∈ H.val, s.place = u.place ∧ s.event = u.event) ∧
      (repeatAuthor ∈ Live → ∀ v, Present H repeatAuthor (.echo v) →
        ∃ d ∈ J.val, d.place = repeatAuthor ∧ d.event = .some ⟨.echo,[v]⟩ ∧
          ∃ e ∈ d.time, e.place = repeatAuthor ∧ e.event = .some ⟨.echo,[v]⟩) := by
  classical
  by_cases hit : repeatAuthor ∈ Live ∧ ∃ v, Present H repeatAuthor (.echo v)
  · obtain ⟨hp,v,e,he,hep,heE⟩ := hit
    have hseq : isSequential repeatAuthor H.val :=
      isSequential_of_events_in (fun _ hw _ => mem_unionHist.mpr (Or.inr hw))
        ((hg.sequential repeatAuthor).mpr (liveSeq repeatAuthor hp))
    have present : Present H repeatAuthor (.echo v) := ⟨e,he,hep,heE⟩
    let J := append H repeatAuthor (.some ⟨.echo,[v]⟩)
    let d : World P (signature V).EventType := (repeatAuthor,.some ⟨.echo,[v]⟩,H.val)
    have hj : Good T N A W Live J := by
      apply good_append hg visible hp
      · intro E hE
        right; left
        obtain ⟨s,hs,hS⟩ := (echo_rule hg.rules he heE).1
        refine ⟨v,rfl,⟨s,H.time_subset he s hs,hS⟩,?_⟩
        intro w hw hwp u hu
        exact same_echo_of_sequential hg.rules hseq ⟨w,hw,hwp,hu⟩ present
      · intro u h; cases h
    refine ⟨J,hj,append_subset _ _ _,?_,?_⟩
    · intro u hu
      rcases mem_append.mp hu with rfl | hu
      · exact ⟨e,he,hep,heE⟩
      · exact ⟨u,hu,rfl,rfl⟩
    · intro _ u hu
      have eq := same_echo_of_sequential hg.rules hseq present hu
      subst u
      exact ⟨d,append_mem _ _ _,rfl,rfl,e,he,hep,heE⟩
  · refine ⟨H,hg,fun _ hw => hw,fun u hu => ⟨u,hu,rfl,rfl⟩,?_⟩
    intro hp v hv
    exact (hit ⟨hp,v,hv⟩).elim

/-- Complete every finite prefix while retaining any prescribed hidden worlds. -/
theorem complete_repeat (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (N : Nat) (repeatAuthor : P)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values)
    (M : Model (signature V) P) (hr : Rules M.learner N M.history)
    (hT : M.learner = T) (hκ : corrOf symbols M = κ)
    (Live : Set P) (Vis : Set (World P (signature V).EventType))
    (hlive : ∀ p ∈ Live, isSequential (Event := (signature V).EventType) p M.history.val)
    (hdown : ∀ t ∈ M.history.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hvisible : ∀ t ∈ M.history.val, t.place ∈ Live → t ∈ Vis) :
    ∃ M', Rules M'.learner N M'.history ∧ FairRepeat repeatAuthor M' ∧
      M'.learner = M.learner ∧ corrOf symbols M' = corrOf symbols M ∧
      (∀ p h, IsLive symbols M' p h ↔ p ∈ Live) ∧ M.history.val ⊆ M'.history.val ∧
      (∀ p, isSequential p M'.history.val ↔ isSequential p M.history.val) ∧
      ∀ w ∈ M'.history.val, w ∉ M.history.val → w.place ∈ Live ∧
        (∀ v, w.event ≠ .some ⟨.propose,[v]⟩) ∧
        ∀ u, u ≪ w → u ∈ M.history.val → u ∈ Vis := by
  classical
  let W := filterHist M.history Vis (fun t ht hv u hu => hdown t ht hv u hu)
  have hWA : W.val ⊆ M.history.val := fun t ht => (mem_filterHist.mp ht).1
  have hvis : ∀ t ∈ M.history.val, t.place ∈ Live → t ∈ W.val :=
    fun t ht hp => mem_filterHist.mpr ⟨ht,hvisible t ht hp⟩
  let ps := participants.filter (fun p => decide (p ∈ Live))
  have hps : ∀ p, p ∈ ps ↔ p ∈ Live := by
    intro p
    simp only [ps,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨hparticipants p,h⟩⟩
  have initial : Good T N M.history W Live W := by
    refine ⟨?_,fun _ ht => ht,fun _ ht _ => ht,?_,?_⟩
    · intro t ht E hE
      exact hT ▸ hr t (hWA t ht) E hE
    · intro t ht hn
      exact (hn (hWA t ht)).elim
    · intro p
      exact ⟨fun hs => isSequential_of_events_in
        (fun t ht _ => mem_unionHist.mpr (Or.inl ht)) hs,
        fun hs => isSequential_of_events_in (fun t ht _ => by
          rcases mem_unionHist.mp ht with ht | ht
          · exact ht
          · exact hWA t ht) hs⟩
  let pairs := ps.flatMap (fun p => (actions values).map (fun a => (p,a)))
  obtain ⟨H,hg,hsat⟩ := FiniteSaturation.exists_saturated pairs
    (Good T N M.history W Live) (fun H x => Present H x.1 x.2)
    (fun H x => Eligible T Live H x.1 x.2) ⟨W,initial⟩ (by
      intro H hg x _ hx _
      obtain ⟨K,hK,hsub,hnew⟩ := grow hg hvis hx
      exact ⟨K,hK,fun y hy => present_mono hsub hy,hnew⟩)
  have sat : ∀ p a, Eligible T Live H p a → Present H p a := by
    intro p a ha
    exact hsat (p,a) (List.mem_flatMap.mpr ⟨p,(hps p).mpr ha.1,
      List.mem_map.mpr ⟨a,actions_complete values hvalues a,rfl⟩⟩) ha
  obtain ⟨J,hj,hHJ,copies,repeated⟩ := repeat_extension hg hvis hlive repeatAuthor
  let C := ObservationClosure.twice J ps
  let F := unionHist M.history C
  let M' := run T κ Live F
  have hC := good_twice hj hvis ps hps
  have hCF : C.val ⊆ F.val := fun t ht => mem_unionHist.mpr (Or.inr ht)
  have hliveC : ∀ t ∈ F.val, t.place ∈ Live → t ∈ C.val := by
    intro t ht hp
    rcases mem_unionHist.mp ht with ht | ht
    · exact hC.subset t (hvis t ht hp)
    · exact ht
  have hFR : Rules T N F := by
    intro t ht E hE
    rcases mem_unionHist.mp ht with ht | ht
    · exact hT ▸ hr t ht E hE
    · exact hC.rules t ht E hE
  have htLive : Theory.Valid (M := M') (ThyLive symbols.liveSymb) :=
    HiddenObservation.thyLive hCF
      (fun w => (run_live T κ Live F w).trans (hps w.place).symm)
      (fun t ht hp => hliveC t ht ((hps t.place).mp hp))
      (fun p hp => (hC.sequential p).mpr (hlive p ((hps p).mp hp)))
  have atomH : ∀ t ∈ F.val, t.place ∈ Live → ∀ u ∈ t.time, ∀ E,
      u.event = .some E → ∃ z ∈ H.val, z.place = u.place ∧ z.event = .some E := by
    intro t ht hp u hu E hE
    have huJ := ObservationClosure.twice_atom_original
      (C.time_subset (hliveC t ht hp) u hu) hE
    obtain ⟨z,hz,hp,hzE⟩ := copies u huJ
    exact ⟨z,hz,hp,hzE.trans hE⟩
  have present_occ : ∀ p a, Present H p a →
      OccursAt M' p (.ofEvent a.atom) := by
    rintro p a ⟨t,ht,htp,hE⟩
    have htM : t ∈ M'.history.val := hCF t (ObservationClosure.subset_twice J ps t (hHJ t ht))
    exact ⟨t,htM,htp,ofEvent_iff.mpr ⟨hE,htM⟩⟩
  have hfair : Fair M' := by
    refine ⟨htLive,?_,?_⟩
    · intro t ht hl v hprop
      have hp : t.place ∈ Live := (run_live T κ Live F t).mp hl
      by_cases he : ∃ u, Present H t.place (.echo u)
      · obtain ⟨u,hu⟩ := he
        exact ⟨u,present_occ _ _ hu⟩
      · obtain ⟨u,hu,hE⟩ := hprop
        obtain ⟨z,hz,_,hE⟩ := atomH t ht hp u hu _ hE
        have ha : Eligible T Live H t.place (.echo v) :=
          ⟨hp,⟨z,hz,hE⟩,fun u hu => he ⟨u,hu⟩⟩
        exact ⟨v,present_occ _ _ (sat _ _ ha)⟩
    · intro t ht hl l v hcert
      have hp : t.place ∈ Live := (run_live T κ Live F t).mp hl
      have hc : HBB4.HasCert T l (t.place,†,H.val) ⟨.echo,[v]⟩ := by
        obtain ⟨Q,hQ,hall⟩ := hcert
        refine ⟨Q,hQ,fun q hq => ?_⟩
        obtain ⟨u,hu,hup,hE⟩ := hall q hq
        obtain ⟨z,hz,hzp,hzE⟩ := atomH t ht hp u hu _ hE
        exact ⟨z,hz,hzp.trans hup,hzE⟩
      exact present_occ _ (.deliver l v) (sat _ (.deliver l v) ⟨hp,hc⟩)
  have hrepeat : RepeatAt repeatAuthor M' := by
    intro hl v present
    have hp : repeatAuthor ∈ Live := (run_live T κ Live F (finalWorld M' repeatAuthor)).mp hl
    obtain ⟨e,he,hep,hE⟩ := present
    have eJ := ObservationClosure.twice_atom_original
      (hliveC e he (hep ▸ hp)) (ofEvent_iff.mp hE).1
    obtain ⟨z,hz,hzp,hzE⟩ := copies e eJ
    have presentH : Present H repeatAuthor (.echo v) :=
      ⟨z,hz,hzp.trans hep,hzE.trans (ofEvent_iff.mp hE).1⟩
    obtain ⟨d,hd,hdp,hdE,u,hu,hup,huE⟩ := repeated hp v presentH
    exact ⟨d,hCF d (ObservationClosure.subset_twice J ps d hd),hdp,hdE,u,hu,hup,huE⟩
  refine ⟨M',hFR,⟨hfair,hrepeat⟩,hT.symm,(run_corr T κ Live F).trans hκ.symm,
    fun p h => run_live T κ Live F (p,†,h),
    fun t ht => mem_unionHist.mpr (Or.inl ht),hC.sequential,?_⟩
  intro t ht hn
  have htC : t ∈ C.val := (mem_unionHist.mp ht).resolve_left hn
  obtain ⟨hp,hnotprop⟩ := hC.newOnly t htC hn
  refine ⟨hp,hnotprop,?_⟩
  intro u hu huA
  have huC := C.time_subset htC u hu
  exact (mem_filterHist.mp (hC.old u huC huA)).2

theorem complete_repeat_env (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (N : Nat) (repeatAuthor : P) (stable : EnvironmentStable T κ N)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (M : Model (signature V) P) (hr : Rules M.learner N M.history)
    (ht : M.learner = T) (hk : corrOf symbols M = κ) (he : EnvOK symbols M)
    (Live : Set P) (Vis : Set (World P (signature V).EventType))
    (liveSeq : ∀ p ∈ Live, isSequential p M.history.val)
    (down : ∀ t ∈ M.history.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (visible : ∀ t ∈ M.history.val, t.place ∈ Live → t ∈ Vis) :
    ∃ M', Rules M'.learner N M'.history ∧ FairRepeat repeatAuthor M' ∧ EnvOK symbols M' ∧
      M'.learner = M.learner ∧ corrOf symbols M' = corrOf symbols M ∧
      (∀ p h, IsLive symbols M' p h ↔ p ∈ Live) ∧ M.history.val ⊆ M'.history.val ∧
      ∀ w ∈ M'.history.val, w ∉ M.history.val → w.place ∈ Live ∧
        (∀ v, w.event ≠ .some ⟨.propose,[v]⟩) ∧
        ∀ u, u ≪ w → u ∈ M.history.val → u ∈ Vis := by
  obtain ⟨M',rules,fair,top,corr,marks,sub,seq,new⟩ := complete_repeat T κ N repeatAuthor
    participants allP values allV M hr ht hk Live Vis liveSeq down visible
  have rulesT : Rules T N M'.history := rules_topology (top.trans ht) rules
  have good : EnvOK symbols (run T κ Live M'.history) :=
    stable M ht hk he M'.history rulesT seq Live
  have env : EnvOK symbols M' := EnvironmentOperations.envOK_transfer
    (top.trans ht) ((corr.trans hk).trans (run_corr T κ Live M'.history).symm) rfl good
  exact ⟨M',rules,fair,env,top,corr,marks,sub,new⟩

end Completion

def protocol_repeat (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (N : Nat) (repeatAuthor : P) (stable : EnvironmentStable T κ N)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) : Protocol (signature V) P symbols where
  executions := fun M => Rules M.learner N M.history
  env := fun M => M.learner = T ∧ corrOf symbols M = κ ∧ EnvOK symbols M
  fair := FairRepeat repeatAuthor
  fair_sequential := fun _ hf p hp => fair_sequential hf.1 p hp
  fair_observes := fun _ hf p hp w hw E hE hl => fair_observes hf.1 p hp w hw E hE hl
  local_closure := by
    intro M all w hw E hE
    obtain ⟨M',hr,ht,_,hw'⟩ := all w hw E hE
    exact ht ▸ hr w hw' E hE
  propose_free := by
    intro M M' hr ht _ w v label added u hu E hE
    rcases (added u).mp hu with hu | rfl
    · exact ht.symm ▸ hr u hu E hE
    · exact Or.inl ⟨v,label⟩
  fair_completion := by
    intro M hr env Live seq
    obtain ⟨M',rules,fair,env',ht,hk,marks,sub,new⟩ := Completion.complete_repeat_env T κ N repeatAuthor
      stable participants allP values allV M hr env.1 env.2.1 env.2.2 Live Set.univ
      seq (by intros; trivial) (by intros; trivial)
    exact ⟨M',rules,fair,⟨ht.trans env.1,hk.trans env.2.1,env'⟩,ht,hk,marks,sub,
      fun w hw hn => ⟨(new w hw hn).1,(new w hw hn).2.1⟩⟩

theorem protocol_repeat_hiding (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (N : Nat) (repeatAuthor : P) (stable : EnvironmentStable T κ N)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) :
    (protocol_repeat T κ N repeatAuthor stable participants allP values allV).HidingCompletion := by
  intro M hr env Live Vis seq down visible
  obtain ⟨M',rules,fair,env',ht,hk,marks,sub,new⟩ := Completion.complete_repeat_env T κ N repeatAuthor
    stable participants allP values allV M hr env.1 env.2.1 env.2.2 Live Vis seq down visible
  exact ⟨M',rules,fair,⟨ht.trans env.1,hk.trans env.2.1,env'⟩,ht,hk,marks,sub,
    fun w hw hn => ⟨(new w hw hn).1,(new w hw hn).2.2⟩⟩

/-- info: 'ModalDistribution.LowerBound.PaddedEcho.Completion.complete_repeat' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Completion.complete_repeat

/-- info: 'ModalDistribution.LowerBound.PaddedEcho.protocol_repeat_hiding' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms protocol_repeat_hiding

end ModalDistribution.LowerBound.PaddedEcho
