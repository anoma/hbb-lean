import ModalDistribution.LowerBound.Clocks.EchoWitness

/-! # Broadcast with a compulsory sequential participant

An initial proposal of the distinguished participant and each of its deliveries
certify a value. Later proposals remain free. A different participant can
deliver only after observing such a certificate. -/

namespace ModalDistribution.LowerBound.TopologyDepth

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds (signature)
open HBB4.Stable.Construction (append mem_append append_subset append_mem append_sequential_iff)
open scoped Formula PreHistory

variable {P V : Type}
abbrev σ (V : Type) := PaddedEcho.symbols (V := V)
abbrev Event (V : Type) := (signature V).EventType

def Token (hub : P) (w : World P (Event V)) (v : V) : Prop :=
  w.place = hub ∧ ((w.event = .some ⟨.propose,[v]⟩ ∧ ∀ u ∈ w.time, u.place ≠ hub) ∨
    ∃ l, w.event = .some ⟨.deliverSlow,[l,v]⟩)

def Seen (hub : P) (h : PreHistory P (Event V)) (v : V) : Prop :=
  ∃ w ∈ h, Token hub w v

def Can (hub p : P) (h : PreHistory P (Event V)) (v : V) : Prop :=
  (p = hub ∧ PaddedEcho.Proposed h v ∧ ∀ u, Seen hub h u → u = v) ∨
    (p ≠ hub ∧ Seen hub h v)

def Rules (hub : P) (H : History P (Event V)) : Prop :=
  ∀ w ∈ H.val, ∀ E, w.event = .some E →
    (∃ v, w.event = .some ⟨.propose,[v]⟩) ∨
    ∃ l v, w.event = .some ⟨.deliverSlow,[l,v]⟩ ∧ Can hub w.place w.time v

theorem delivery_rule {hub : P} {H : History P (Event V)} (hr : Rules hub H)
    {w} (hw : w ∈ H.val) {l v : V} (he : w.event = .some ⟨.deliverSlow,[l,v]⟩) :
    Can hub w.place w.time v := by
  rcases hr w hw _ he with ⟨u,hu⟩ | ⟨a,u,hE,hc⟩
  · cases he.symm.trans hu
  · obtain ⟨rfl,rfl⟩ : l = a ∧ v = u := by
      have hs := congrArg Signature.Event.args (MaybeEvent.some.inj (he.symm.trans hE))
      simp at hs
      exact hs
    exact hc

theorem token_atom {hub : P} {w : World P (Event V)} {v} (ht : Token hub w v) :
    ∃ E, w.event = .some E := by
  rcases ht.2 with ⟨he,_⟩ | ⟨_,he⟩ <;> exact ⟨_,he⟩

theorem token_eq {hub : P} {w : World P (Event V)} {v u}
    (hv : Token hub w v) (hu : Token hub w u) : v = u := by
  rcases hv.2 with ⟨he,_⟩ | ⟨l,he⟩ <;> rcases hu.2 with ⟨hf,_⟩ | ⟨k,hf⟩
  · have hs := congrArg Signature.Event.args (MaybeEvent.some.inj (he.symm.trans hf))
    simp at hs
    exact hs
  · cases he.symm.trans hf
  · cases he.symm.trans hf
  · have h : l = k ∧ v = u := by
      have hs := congrArg Signature.Event.args (MaybeEvent.some.inj (he.symm.trans hf))
      simp at hs
      exact hs
    exact h.2

theorem tokens_agree {hub : P} {H : History P (Event V)} (hr : Rules hub H)
    (hs : isSequential hub H.val) {v u} (hv : Seen hub H.val v) (hu : Seen hub H.val u) : v = u := by
  have earlier {s t : World P (Event V)} {a b} (ht : t ∈ H.val)
      (has : Token hub s a) (hbt : Token hub t b) (hst : s ≪ t) : a = b := by
    rcases hbt.2 with ⟨_,hf⟩ | ⟨l,he⟩
    · exact (hf s hst has.1).elim
    · rcases delivery_rule hr ht he with ⟨_,_,h⟩ | ⟨hne,_⟩
      · exact h a ⟨s,hst,has⟩
      · exact (hne hbt.1).elim
  obtain ⟨s,hs',hsE⟩ := hv
  obtain ⟨t,ht,htE⟩ := hu
  rcases hs s t hs' ht hsE.1 htE.1 with h | h | h
  · exact earlier ht hsE htE h
  · exact (earlier hs' htE hsE h).symm
  · exact token_eq hsE (h ▸ htE)

theorem seen_proposal {hub : P} {H : History P (Event V)} (hr : Rules hub H)
    {v} (hv : Seen hub H.val v) : PaddedEcho.Proposed H.val v := by
  obtain ⟨t,ht,htok⟩ := hv
  rcases htok.2 with ⟨he,_⟩ | ⟨l,he⟩
  · exact ⟨t,ht,he⟩
  · rcases delivery_rule hr ht he with ⟨_,⟨w,hw,hE⟩,_⟩ | ⟨hn,_⟩
    · exact ⟨w,H.time_subset ht w hw,hE⟩
    · exact (hn htok.1).elim

theorem delivery_token {hub : P} {H : History P (Event V)} (hr : Rules hub H)
    {w} (hw : w ∈ H.val) {l v : V} (he : w.event = .some ⟨.deliverSlow,[l,v]⟩) :
    Seen hub H.val v := by
  rcases delivery_rule hr hw he with ⟨hp,_,_⟩ | ⟨_,t,ht,htok⟩
  · exact ⟨w,hw,hp,Or.inr ⟨l,he⟩⟩
  · exact ⟨t,H.time_subset hw t ht,htok⟩

variable [Nonempty P]

def Fair (hub : P) (M : Model (signature V) P) : Prop :=
  (M ⊨ᵀ ThyLive (σ V).liveSymb) ∧
  (∀ t ∈ M.history.val, (⟪t⟫ ⊨[M] (σ V).live) → t.place = hub → ∀ v,
    PaddedEcho.Proposed t.time v → ∀ l, ∃ u, OccursAt M hub ((σ V).deliver l u)) ∧
  (∀ t ∈ M.history.val, (⟪t⟫ ⊨[M] (σ V).live) → ∀ v, Seen hub t.time v →
    ∀ l, OccursAt M t.place ((σ V).deliver l v))

def Env (T : Topology (signature V) P) (κ : Correlation (signature V) P) (hub : P) (M : Model (signature V) P) : Prop :=
  M.learner = T ∧ corrOf (σ V) M = κ ∧ isSequential hub M.history.val

structure Good (hub : P) (A W : History P (Event V)) (Live : Set P)
    (H : History P (Event V)) : Prop where
  rules : Rules hub H
  subset : W.val ⊆ H.val
  old : ∀ t ∈ H.val, t ∈ A.val → t ∈ W.val
  newOnly : ∀ t ∈ H.val, t ∉ A.val → t.place ∈ Live ∧ ∀ v, t.event ≠ .some ⟨.propose,[v]⟩
  seq : ∀ p, isSequential p (unionHist A H).val ↔ isSequential p A.val

abbrev Act (P V : Type) := P × V × V

def Present (H : History P (Event V)) (x : Act P V) : Prop :=
  ∃ w ∈ H.val, w.place = x.1 ∧ w.event = .some ⟨.deliverSlow,[x.2.1,x.2.2]⟩

omit [Nonempty P] in
theorem grow {hub : P} {A W H : History P (Event V)} {Live : Set P}
    (hg : Good hub A W Live H) (hvis : ∀ w ∈ A.val, w.place ∈ Live → w ∈ W.val)
    {x : Act P V} (hp : x.1 ∈ Live) (hcan : Can hub x.1 H.val x.2.2) :
    ∃ K, Good hub A W Live K ∧ H.val ⊆ K.val ∧ Present K x := by
  let e : MaybeEvent (Event V) := .some ⟨.deliverSlow,[x.2.1,x.2.2]⟩
  refine ⟨append H x.1 e,?_,append_subset _ _ _,_,append_mem _ _ _,rfl,rfl⟩
  refine ⟨?_,fun t ht => append_subset _ _ _ t (hg.subset t ht),?_,?_,?_⟩
  · intro t ht E hE
    rcases mem_append.mp ht with rfl | ht
    · exact Or.inr ⟨_,_,rfl,hcan⟩
    · exact hg.rules t ht E hE
  · intro t ht htA
    rcases mem_append.mp ht with rfl | ht
    · exact hvis _ htA hp
    · exact hg.old t ht htA
  · intro t ht htA
    rcases mem_append.mp ht with rfl | ht
    · exact ⟨hp,fun v hv => by cases hv⟩
    · exact hg.newOnly t ht htA
  · intro p
    exact (HiddenObservation.union_append_sequential_iff (fun t ht he =>
      hg.subset t (hvis t ht (he ▸ hp)))).trans (hg.seq p)

theorem complete (T : Topology (signature V) P) (κ : Correlation (signature V) P) (hub : P)
    (ps₀ : List P) (allP : ∀ p, p ∈ ps₀) (vs : List V) (allV : ∀ v, v ∈ vs)
    (M : Model (signature V) P) (hr : Rules hub M.history) (he : Env T κ hub M)
    (Live : Set P) (Vis : Set (World P (Event V)))
    (hlive : ∀ p ∈ Live, isSequential p M.history.val)
    (hdown : ∀ t ∈ M.history.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hvisible : ∀ t ∈ M.history.val, t.place ∈ Live → t ∈ Vis) :
    ∃ N, Rules hub N.history ∧ Fair hub N ∧ Env T κ hub N ∧
      N.learner = M.learner ∧ corrOf (σ V) N = corrOf (σ V) M ∧
      (∀ p h, IsLive (σ V) N p h ↔ p ∈ Live) ∧ M.history.val ⊆ N.history.val ∧
      ∀ w ∈ N.history.val, w ∉ M.history.val → w.place ∈ Live ∧
        (∀ v, w.event ≠ .some ⟨.propose,[v]⟩) ∧
        ∀ u, u ≪ w → u ∈ M.history.val → u ∈ Vis := by
  classical
  let W := filterHist M.history Vis hdown
  have hWA : W.val ⊆ M.history.val := fun _ ht => (mem_filterHist.mp ht).1
  have hvis : ∀ t ∈ M.history.val, t.place ∈ Live → t ∈ W.val :=
    fun t ht hp => mem_filterHist.mpr ⟨ht,hvisible t ht hp⟩
  let ps := ps₀.filter (fun p => decide (p ∈ Live))
  have hps : ∀ p, p ∈ ps ↔ p ∈ Live := by intro p; simp [ps,allP]
  have initial : Good hub M.history W Live W := by
    refine ⟨fun t ht => hr t (hWA t ht),fun _ ht => ht,fun _ ht _ => ht,
      fun t ht hn => (hn (hWA t ht)).elim,?_⟩
    intro p
    exact ⟨fun hs => isSequential_of_events_in (fun _ ht _ => mem_unionHist.mpr (Or.inl ht)) hs,
      fun hs => isSequential_of_events_in (fun t ht _ => (mem_unionHist.mp ht).elim id (hWA t)) hs⟩
  let actions := ps.flatMap fun p => vs.flatMap fun l => vs.map fun v => (p,l,v)
  obtain ⟨H,hg,hsat⟩ := FiniteSaturation.exists_saturated actions (Good hub M.history W Live)
    Present (fun H x => x.1 ∈ Live ∧ Can hub x.1 H.val x.2.2) ⟨W,initial⟩ (by
      intro H hg x _ hx _
      obtain ⟨K,hK,hsub,hn⟩ := grow hg hvis hx.1 hx.2
      exact ⟨K,hK,fun y ⟨t,ht,hy⟩ => ⟨t,hsub t ht,hy⟩,hn⟩)
  have sat (p : P) (hp : p ∈ Live) (l v : V) (hc : Can hub p H.val v) : Present H (p,l,v) := by
    apply hsat _ _ ⟨hp,hc⟩
    exact List.mem_flatMap.mpr ⟨p,(hps p).mpr hp,List.mem_flatMap.mpr
      ⟨l,allV l,List.mem_map.mpr ⟨v,allV v,rfl⟩⟩⟩
  let C := ObservationClosure.twice H ps
  let F := unionHist M.history C
  let N := PaddedEcho.run T κ Live F
  have hHF : H.val ⊆ F.val := fun t ht => mem_unionHist.mpr (Or.inr (ObservationClosure.subset_twice H ps t ht))
  have hCF : C.val ⊆ F.val := fun _ ht => mem_unionHist.mpr (Or.inr ht)
  have hLC : ∀ t ∈ F.val, t.place ∈ Live → t ∈ C.val := by
    intro t ht hp
    rcases mem_unionHist.mp ht with h | h
    · exact ObservationClosure.subset_twice H ps t (hg.subset t (hvis t h hp))
    · exact h
  have seq (p : P) : isSequential p F.val ↔ isSequential p M.history.val :=
    (HiddenObservation.union_twice_sequential_iff (fun t ht hp =>
      hg.subset t (hvis t ht ((hps _).mp hp)))).trans (hg.seq p)
  have hsH : isSequential hub H.val := isSequential_of_events_in
    (fun t ht _ => hHF t ht) ((seq hub).mpr he.2.2)
  have atom {t u : World P (Event V)} (ht : t ∈ F.val) (hl : t.place ∈ Live) (hu : u ≪ t)
      {E} (hE : u.event = .some E) : u ∈ H.val :=
    ObservationClosure.twice_atom_original (C.time_subset (hLC t ht hl) u hu) hE
  have occ {p l v} (h : Present H (p,l,v)) : OccursAt N p ((σ V).deliver l v) := by
    obtain ⟨w,hw,hp,hE⟩ := h
    exact ⟨w,hHF w hw,hp,ofEvent_iff.mpr ⟨hE,hHF w hw⟩⟩
  have canSeen (p : P) {v} (ht : Seen hub H.val v) : Can hub p H.val v := by
    by_cases hp : p = hub
    · exact Or.inl ⟨hp,seen_proposal hg.rules ht,fun _ hu => tokens_agree hg.rules hsH hu ht⟩
    · exact Or.inr ⟨hp,ht⟩
  have hcold {u} (hu : u ∈ C.val) (huM : u ∈ M.history.val) : u ∈ W.val := by
    by_cases h : u ∈ H.val
    · exact hg.old u h huM
    · exact hvis u huM ((hps _).mp (ObservationClosure.twice_new hu h).1)
  refine ⟨N,?_,⟨?_,?_,?_⟩,⟨rfl,PaddedEcho.run_corr _ _ _ _,(seq hub).mpr he.2.2⟩,
    he.1.symm,(PaddedEcho.run_corr _ _ _ _).trans he.2.1.symm,
    fun p h => PaddedEcho.run_live T κ Live F (p,†,h),
    fun _ ht => mem_unionHist.mpr (Or.inl ht),?_⟩
  · intro t ht E hE
    rcases mem_unionHist.mp ht with h | h
    · exact hr t h E hE
    · exact hg.rules t (ObservationClosure.twice_atom_original h hE) E hE
  · exact HiddenObservation.thyLive hCF
      (fun w => (PaddedEcho.run_live T κ Live F w).trans (hps _).symm)
      (fun t ht hp => hLC t ht ((hps _).mp hp))
      (fun p hp => (seq p).mpr (hlive p ((hps p).mp hp)))
  · intro t ht hl hp v hprop l
    have hl' := (PaddedEcho.run_live T κ Live F t).mp hl
    have hhub : hub ∈ Live := hp ▸ hl'
    by_cases chosen : ∃ u, Seen hub H.val u
    · obtain ⟨u,hu⟩ := chosen
      exact ⟨u,occ (sat hub hhub l u (canSeen hub hu))⟩
    · obtain ⟨s,hs,hE⟩ := hprop
      exact ⟨v,occ (sat hub hhub l v (Or.inl ⟨rfl,⟨s,atom ht hl' hs hE,hE⟩,
        fun u hu => (chosen ⟨u,hu⟩).elim⟩))⟩
  · intro t ht hl v htkn l
    have hl' := (PaddedEcho.run_live T κ Live F t).mp hl
    obtain ⟨s,hs,hTok⟩ := htkn
    obtain ⟨E,hE⟩ := token_atom hTok
    exact occ (sat t.place hl' l v (canSeen _ ⟨s,atom ht hl' hs hE,hTok⟩))
  · intro t ht hn
    have hc := (mem_unionHist.mp ht).resolve_left hn
    have hnew : t.place ∈ Live ∧ ∀ v, t.event ≠ .some ⟨.propose,[v]⟩ := by
      by_cases h : t ∈ H.val
      · exact hg.newOnly t h hn
      · obtain ⟨hp,hE⟩ := ObservationClosure.twice_new hc h
        exact ⟨(hps _).mp hp,fun v hv => by rw [hE] at hv; cases hv⟩
    exact ⟨hnew.1,hnew.2,fun u hu huM => (mem_filterHist.mp (hcold (C.time_subset hc u hu) huM)).2⟩

theorem observes {hub : P} {M : Model (signature V) P} (hf : Fair hub M) {p : P}
    (hp : IsLive (σ V) M p M.history.val) {w} (hw : w ∈ M.history.val)
    {E} (hE : w.event = .some E) (hl : IsLive (σ V) M w.place w.time) :
    ∃ e ∈ M.history.val, e.place = p ∧ ObservedAt M e (Formula.ofEvent E) := by
  have ha := thyLive_knowledgeDiamond hf.1 [] (Formula.ofEvent E) (.event E)
    (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _)
  have hpre : ⟪finalWorld M p⟫ ⊨[M] ⤒ᶠ (♢ᶠ↓[[]] ((σ V).live ∧ᶠ Formula.ofEvent E)) := by
    apply (Sat.atEnd ..).mpr
    exact observedAt_iff.mp ⟨w,hw,Sat.and_intro M w hl (ofEvent_iff.mpr ⟨hE,hw⟩)⟩
  obtain ⟨e,he,hep,ho⟩ := (Sat.sometime ..).mp (ha hpre hp)
  exact ⟨e,he,hep,observedAt_iff.mpr ho⟩

def protocol (T : Topology (signature V) P) (κ : Correlation (signature V) P) (hub : P)
    (ps : List P) (allP : ∀ p, p ∈ ps) (vs : List V) (allV : ∀ v, v ∈ vs) :
    Protocol (signature V) P (σ V) where
  executions := fun M => Rules hub M.history
  env := Env T κ hub
  fair := Fair hub
  fair_sequential := fun M hf p hp =>
    thyLive_liveSeq hf.1 (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _) hp
  fair_observes := fun _ hf _ hp _ hw _ hE hl => observes hf hp hw hE hl
  local_closure := by
    intro M h w hw E he
    obtain ⟨N,hr,_,_,hw'⟩ := h w hw E he
    exact hr w hw' E he
  propose_free := by
    intro M N hr _ _ w v he hmem t ht E hE
    rcases (hmem t).mp ht with ht | rfl
    · exact hr t ht E hE
    · exact Or.inl ⟨v,he⟩
  fair_completion := by
    intro M hr he Live hlive
    obtain ⟨N,hN,hf,heN,hT,hκ,hl,hsub,hn⟩ := complete T κ hub ps allP vs allV M hr he
      Live Set.univ hlive (by intros; trivial) (by intros; trivial)
    exact ⟨N,hN,hf,heN,hT,hκ,hl,hsub,fun w hw h => ⟨(hn w hw h).1,(hn w hw h).2.1⟩⟩

theorem hidingCompletion (T : Topology (signature V) P) (κ : Correlation (signature V) P) (hub : P)
    (ps : List P) (allP : ∀ p, p ∈ ps) (vs : List V) (allV : ∀ v, v ∈ vs) :
    (protocol T κ hub ps allP vs allV).HidingCompletion := by
  intro M hr he Live Vis hlive hdown hvis
  obtain ⟨N,hN,hf,heN,hT,hκ,hl,hsub,hn⟩ := complete T κ hub ps allP vs allV M hr he
    Live Vis hlive hdown hvis
  exact ⟨N,hN,hf,heN,hT,hκ,hl,hsub,fun w hw h => ⟨(hn w hw h).1,(hn w hw h).2.2⟩⟩

theorem disseminate_delivery {hub : P} {M : Model (signature V) P}
    (hr : Rules hub M.history) (hf : Fair hub M) {p : P} (hp : IsLive (σ V) M p M.history.val)
    {b l v : V} {w} (hw : w ∈ M.history.val) (hl : IsLive (σ V) M w.place w.time)
    (hE : w.event = .some ⟨.deliverSlow,[b,v]⟩) : OccursAt M p ((σ V).deliver l v) := by
  obtain ⟨e,he,hep,s,hs,hsE⟩ := observes hf hp hw hE hl
  have hsM := M.history.time_subset he s hs
  have seen : Seen hub e.time v := by
    rcases delivery_rule hr hsM (ofEvent_iff.mp hsE).1 with ⟨hq,_⟩ | ⟨_,z,hz,hTok⟩
    · exact ⟨s,hs,hq,Or.inr ⟨b,(ofEvent_iff.mp hsE).1⟩⟩
    · exact ⟨z,accessible_trans (M.time_le_of_mem he) hz hs,hTok⟩
  obtain ⟨d,hd,hdp,hdE⟩ := hf.2.2 e he (live_at_event hf.1 hp he hep) v seen l
  exact ⟨d,hd,hdp.trans hep,hdE⟩

theorem correct (T : Topology (signature V) P) (κ : Correlation (signature V) P) (hub : P)
    (hQ : ∀ l Q, Q ∈ (T l).quorums → hub ∈ Q)
    (ps : List P) (allP : ∀ p, p ∈ ps) (vs : List V) (allV : ∀ v, v ∈ vs) :
    (protocol T κ hub ps allP vs allV).Correct := by
  have pivot {M : Model (signature V) P} (he : Env T κ hub M) {l : V}
      (hl : ∃ Q ∈ (M.learner l).quorums, ∀ p ∈ Q, IsLive (σ V) M p M.history.val) :
      IsLive (σ V) M hub M.history.val := by
    obtain ⟨Q,h,hl⟩ := hl
    exact hl hub (hQ l Q (he.1 ▸ h))
  refine ⟨?_,?_,?_⟩
  · intro M hr he a b v u _ ⟨w,hw,hv⟩ ⟨t,ht,hu⟩
    exact tokens_agree hr he.2.2 (delivery_token hr hw (ofEvent_iff.mp hv).1)
      (delivery_token hr ht (ofEvent_iff.mp hu).1)
  · intro M hr he hf l v hq hU ⟨w,hw,hl,ho⟩ p hp
    have hh := pivot he hq
    have hknown : ⟪finalWorld M hub⟫ ⊨[M] ♢ᶠ↓[[]] ((σ V).live ∧ᶠ ♢ᶠ↓[[]] ((σ V).propose v)) :=
      observedAt_iff.mp ⟨w,hw,Sat.and_intro M w hl (observedAt_iff.mp ho)⟩
    have hk := knowledgeDiamond_sometime_at_end_formula (M := M) (hTheory := hf.1)
      (hAllowed := .known _) (hLive := hh) (hEvent := hknown)
    obtain ⟨e,he',hep,hobs⟩ := (Sat.sometime ..).mp hk
    obtain ⟨t,ht,ht'⟩ := observedAt_iff.mpr hobs
    obtain ⟨s,hs,hs'⟩ := observedAt_iff.mpr ht'
    obtain ⟨u,d,hd,hdp,hE⟩ := hf.2.1 e he' (live_at_event hf.1 hh he' hep) hep v
      ⟨s,accessible_trans (M.time_le_of_mem he') hs ht,(ofEvent_iff.mp hs').1⟩ l
    obtain ⟨s₁,hs₁,hE₁⟩ := seen_proposal hr (delivery_token hr hd (ofEvent_iff.mp hE).1)
    obtain ⟨s₂,hs₂,hE₂⟩ := ho
    obtain ⟨z,_,hz⟩ := hU
    have huv := (hz u ⟨s₁,hs₁,ofEvent_iff.mpr ⟨hE₁,hs₁⟩⟩).trans
      (hz v ⟨s₂,M.history.time_subset hw s₂ hs₂,hE₂⟩).symm
    subst u
    exact disseminate_delivery hr hf hp hd (live_at_event hf.1 hh hd hdp) (ofEvent_iff.mp hE).1
  · intro M hr he hf a b v _ hq ⟨w,hw,hE⟩ p hp
    have hh := pivot he hq
    have chosen := delivery_token hr hw (ofEvent_iff.mp hE).1
    obtain ⟨t,ht,hTok⟩ := chosen
    have htL := live_at_event hf.1 hh ht hTok.1
    rcases hTok.2 with ⟨hP,_⟩ | ⟨l,hD⟩
    · obtain ⟨e,he',hep,s,hs,hsE⟩ := observes hf hh ht hP htL
      obtain ⟨u,d,hd,hdp,hD⟩ := hf.2.1 e he' (live_at_event hf.1 hh he' hep) hep v
        ⟨s,hs,(ofEvent_iff.mp hsE).1⟩ b
      have huv := tokens_agree hr he.2.2 (delivery_token hr hd (ofEvent_iff.mp hD).1)
        (delivery_token hr hw (ofEvent_iff.mp hE).1)
      subst u
      exact disseminate_delivery hr hf hp hd (live_at_event hf.1 hh hd hdp) (ofEvent_iff.mp hD).1
    · exact disseminate_delivery hr hf hp ht htL hD

end ModalDistribution.LowerBound.TopologyDepth
