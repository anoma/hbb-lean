import ModalDistribution.LowerBound.TopologyOptimum.ZeroBudgetStar
import ModalDistribution.LowerBound.Recovery.HeterogeneousPooledFastContracts

/-! # Compulsory-hub broadcast with the original fast-delivery guard

An initial hub proposal, a hub echo, and a hub slow delivery all endorse a
value. Every later hub endorsement agrees with its predecessors. Proposals
remain free. The fast permission is exactly the original `seqEchoes` test.
Only the learner list is finite; the application-value type is arbitrary.
-/

namespace ModalDistribution.LowerBound.HubFast

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append append_subset append_mem append_sequential_iff)
open scoped Formula PreHistory

variable {P V : Type}
abbrev Event (V : Type) := (signature V).EventType
abbrev base (V : Type) := (symbols (V := V) 0).toBase

def Token (hub : P) (w : World P (Event V)) (v : V) : Prop :=
  w.place = hub ∧ ((w.event = .some ⟨.propose,[v]⟩ ∧ ∀ u ∈ w.time, u.place ≠ hub) ∨
    w.event = .some ⟨.echo,[v]⟩ ∨ ∃ l, w.event = .some ⟨.deliverSlow,[l,v]⟩)

def Seen (hub : P) (h : PreHistory P (Event V)) (v : V) : Prop :=
  ∃ w ∈ h, Token hub w v

def OwnEcho (p : P) (h : PreHistory P (Event V)) (v : V) : Prop :=
  ∃ w ∈ h, w.place = p ∧ w.event = .some ⟨.echo,[v]⟩

def CanSlow (hub p : P) (h : PreHistory P (Event V)) (v : V) : Prop :=
  (p = hub ∧ PaddedEcho.Proposed h v ∧ ∀ u, Seen hub h u → u = v) ∨
    (p ≠ hub ∧ Seen hub h v)

def CanEcho (hub p : P) (h : PreHistory P (Event V)) (v : V) : Prop :=
  PaddedEcho.Proposed h v ∧ (∀ u, OwnEcho p h u → u = v) ∧
    (p = hub → ∀ u, Seen hub h u → u = v)

def CanFast (h : PreHistory P (Event V)) (v : V) : Prop :=
  ∀ p, isSequential p h → OwnEcho p h v

inductive Action (V : Type) where
  | echo (v : V)
  | slow (l v : V)
  | fast (l v : V)
  deriving DecidableEq

def Action.atom : Action V → Event V
  | .echo v => ⟨.echo,[v]⟩
  | .slow l v => ⟨.deliverSlow,[l,v]⟩
  | .fast l v => ⟨.deliverFast,[l,v]⟩

def Action.value : Action V → V
  | .echo v | .slow _ v | .fast _ v => v

def Qualified (learners : List V) : Action V → Prop
  | .echo _ => True
  | .slow l _ | .fast l _ => l ∈ learners

def Permitted (hub p : P) (h : PreHistory P (Event V)) : Action V → Prop
  | .echo v => CanEcho hub p h v
  | .slow _ v => CanSlow hub p h v
  | .fast _ v => CanFast h v

def Rules (hub : P) (learners : List V) (H : History P (Event V)) : Prop :=
  ∀ w ∈ H.val, ∀ E, w.event = .some E →
    (∃ v, w.event = .some ⟨.propose,[v]⟩) ∨
    ∃ a : Action V, w.event = .some a.atom ∧ Qualified learners a ∧ Permitted hub w.place w.time a

theorem atom_injective : Function.Injective (Action.atom (V := V)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [Action.atom]

theorem rule {hub : P} {ls : List V} {H : History P (Event V)} (hr : Rules hub ls H)
    {w} (hw : w ∈ H.val) {a : Action V} (he : w.event = .some a.atom) :
    Qualified ls a ∧ Permitted hub w.place w.time a := by
  rcases hr w hw _ he with ⟨v,hv⟩ | ⟨b,hb,hq,hp⟩
  · cases a <;> cases he.symm.trans hv
  · obtain rfl := atom_injective (MaybeEvent.some.inj (he.symm.trans hb))
    exact ⟨hq,hp⟩

theorem token_atom {hub : P} {w : World P (Event V)} {v} (ht : Token hub w v) :
    ∃ E, w.event = .some E := by
  rcases ht.2 with ⟨he,_⟩ | he | ⟨_,he⟩ <;> exact ⟨_,he⟩

theorem token_eq {hub : P} {w : World P (Event V)} {v u}
    (hv : Token hub w v) (hu : Token hub w u) : v = u := by
  rcases hv.2 with ⟨he,_⟩ | he | ⟨l,he⟩ <;>
    rcases hu.2 with ⟨hf,_⟩ | hf | ⟨k,hf⟩
  all_goals cases he.symm.trans hf <;> rfl

theorem tokens_agree {hub : P} {ls : List V} {H : History P (Event V)} (hr : Rules hub ls H)
    (hs : isSequential hub H.val) {v u} (hv : Seen hub H.val v) (hu : Seen hub H.val u) : v = u := by
  have earlier {s t : World P (Event V)} {a b} (ht : t ∈ H.val)
      (has : Token hub s a) (hbt : Token hub t b) (hst : s ≪ t) : a = b := by
    rcases hbt.2 with ⟨_,hf⟩ | he | ⟨l,he⟩
    · exact (hf s hst has.1).elim
    · exact (rule hr ht (a := .echo b) he).2.2.2 hbt.1 a ⟨s,hst,has⟩
    · rcases (rule hr ht (a := .slow l b) he).2 with ⟨_,_,h⟩ | ⟨hne,_⟩
      · exact h a ⟨s,hst,has⟩
      · exact (hne hbt.1).elim
  obtain ⟨s,hs',hsE⟩ := hv
  obtain ⟨t,ht,htE⟩ := hu
  rcases hs s t hs' ht hsE.1 htE.1 with h | h | h
  · exact earlier ht hsE htE h
  · exact (earlier hs' htE hsE h).symm
  · exact token_eq hsE (h ▸ htE)

theorem seen_proposal {hub : P} {ls : List V} {H : History P (Event V)} (hr : Rules hub ls H)
    {v} (hv : Seen hub H.val v) : PaddedEcho.Proposed H.val v := by
  obtain ⟨t,ht,htok⟩ := hv
  rcases htok.2 with ⟨he,_⟩ | he | ⟨l,he⟩
  · exact ⟨t,ht,he⟩
  · obtain ⟨w,hw,hE⟩ := (rule hr ht (a := .echo v) he).2.1
    exact ⟨w,H.time_subset ht w hw,hE⟩
  · rcases (rule hr ht (a := .slow l v) he).2 with ⟨_,⟨w,hw,hE⟩,_⟩ | ⟨hn,_⟩
    · exact ⟨w,H.time_subset ht w hw,hE⟩
    · exact (hn htok.1).elim

theorem slow_token {hub : P} {ls : List V} {H : History P (Event V)} (hr : Rules hub ls H)
    {w} (hw : w ∈ H.val) {l v : V} (he : w.event = .some ⟨.deliverSlow,[l,v]⟩) :
    Seen hub H.val v := by
  rcases (rule hr hw (a := .slow l v) he).2 with ⟨hp,_,_⟩ | ⟨_,t,ht,htok⟩
  · exact ⟨w,hw,hp,Or.inr (Or.inr ⟨l,he⟩)⟩
  · exact ⟨t,H.time_subset hw t ht,htok⟩

theorem fast_token {hub : P} {ls : List V} {H : History P (Event V)} (hr : Rules hub ls H)
    (hs : isSequential hub H.val) {w} (hw : w ∈ H.val) {l v : V}
    (he : w.event = .some ⟨.deliverFast,[l,v]⟩) : Seen hub H.val v := by
  obtain ⟨t,ht,hp,hE⟩ := (rule hr hw (a := .fast l v) he).2 hub
    (isSequential_of_events_in (fun t ht _ => H.time_subset hw t ht) hs)
  exact ⟨t,H.time_subset hw t ht,hp,Or.inr (Or.inl hE)⟩

theorem echoes_agree {hub p : P} {ls : List V} {H : History P (Event V)} (hr : Rules hub ls H)
    (hs : isSequential p H.val) {v u} (hv : OwnEcho p H.val v) (hu : OwnEcho p H.val u) : v = u := by
  obtain ⟨s,hs',hsp,hsE⟩ := hv
  obtain ⟨t,ht,htp,htE⟩ := hu
  rcases hs s t hs' ht hsp htp with h | h | h
  · exact (rule hr ht (a := .echo u) htE).2.2.1 v ⟨s,h,hsp.trans htp.symm,hsE⟩
  · exact ((rule hr hs' (a := .echo v) hsE).2.2.1 u ⟨t,h,htp.trans hsp.symm,htE⟩).symm
  · subst t
    have hs := congrArg Signature.Event.args (MaybeEvent.some.inj (hsE.symm.trans htE))
    simp at hs
    exact hs

variable [Nonempty P]

def Env (T : Topology (signature V) P) (κ : Correlation (signature V) P) (hub : P)
    (M : Model (signature V) P) : Prop :=
  M.learner = T ∧ corrOf (base V) M = κ ∧ isSequential hub M.history.val

def Fair (hub : P) (ls : List V) (M : Model (signature V) P) : Prop :=
  (M ⊨ᵀ ThyLive (base V).liveSymb) ∧
  (∀ t ∈ M.history.val, (⟪t⟫ ⊨[M] (base V).live) → t.place = hub → ∀ v,
    PaddedEcho.Proposed t.time v → ∀ l ∈ ls, ∃ u, OccursAt M hub ((symbols 0).deliverSlow l u)) ∧
  (∀ t ∈ M.history.val, (⟪t⟫ ⊨[M] (base V).live) → ∀ v, Seen hub t.time v →
    ∀ l ∈ ls, OccursAt M t.place ((symbols 0).deliverSlow l v)) ∧
  (∀ t ∈ M.history.val, (⟪t⟫ ⊨[M] (base V).live) → ∀ v, PaddedEcho.Proposed t.time v →
    ∃ u, OccursAt M t.place ((symbols 0).echo u)) ∧
  (∀ p, IsLive (base V) M p M.history.val → ∀ t ∈ M.history.val, t.place = p →
    ∀ v, (⟪t⟫ ⊨[M] (symbols 0).seqEchoes v) → ∀ l ∈ ls,
      OccursAt M p ((symbols 0).deliverFast l v))

theorem fast_permission_iff {M : Model (signature V) P} {w : World P (Event V)}
    (hw : w.time ⪯ M.history.val) (v : V) :
    CanFast w.time v ↔ (⟪w⟫ ⊨[M] (symbols 0).seqEchoes v) := by
  rw [HBB4.seqEchoes_iff hw]
  rfl

omit [Nonempty P] in
theorem canSlow_seen {hub p : P} {ls : List V} {H : History P (Event V)}
    (hr : Rules hub ls H) (hs : isSequential hub H.val) {v} (hv : Seen hub H.val v) :
    CanSlow hub p H.val v := by
  by_cases hp : p = hub
  · exact Or.inl ⟨hp,seen_proposal hr hv,fun _ hu => tokens_agree hr hs hu hv⟩
  · exact Or.inr ⟨hp,hv⟩

omit [Nonempty P] in
theorem canEcho_exists {hub p : P} {ls : List V} {H : History P (Event V)}
    (hr : Rules hub ls H) (hs : isSequential hub H.val) (hp : isSequential p H.val)
    {v} (hv : PaddedEcho.Proposed H.val v) : ∃ u, CanEcho hub p H.val u := by
  classical
  by_cases had : ∃ u, OwnEcho p H.val u
  · obtain ⟨u,hu⟩ := had
    obtain ⟨e,he,hep,hE⟩ := hu
    obtain ⟨t,ht,hT⟩ := (rule hr he (a := .echo u) hE).2.1
    refine ⟨u,⟨t,H.time_subset he t ht,hT⟩,fun b hb => echoes_agree hr hp hb ⟨e,he,hep,hE⟩,?_⟩
    intro hph b hb
    exact tokens_agree hr hs hb ⟨e,he,hep.trans hph,Or.inr (Or.inl hE)⟩
  · have noEcho : ∀ u, OwnEcho p H.val u → u = v := fun u hu => (had ⟨u,hu⟩).elim
    by_cases hph : p = hub
    · by_cases seen : ∃ u, Seen hub H.val u
      · obtain ⟨u,hu⟩ := seen
        exact ⟨u,seen_proposal hr hu,fun b hb => (had ⟨b,hb⟩).elim,
          fun _ b hb => tokens_agree hr hs hb hu⟩
      · exact ⟨v,hv,noEcho,fun _ b hb => (seen ⟨b,hb⟩).elim⟩
    · exact ⟨v,hv,noEcho,fun h => (hph h).elim⟩

structure Good (hub : P) (ls : List V) (A W : History P (Event V)) (Live : Set P)
    (H : History P (Event V)) : Prop where
  rules : Rules hub ls H
  subset : W.val ⊆ H.val
  old : ∀ t ∈ H.val, t ∈ A.val → t ∈ W.val
  newOnly : ∀ t ∈ H.val, t ∉ A.val → t.place ∈ Live ∧ ∀ v, t.event ≠ .some ⟨.propose,[v]⟩
  seq : ∀ p, isSequential p (unionHist A H).val ↔ isSequential p A.val

def Present (H : History P (Event V)) (x : P × Action V) : Prop :=
  ∃ w ∈ H.val, w.place = x.1 ∧ w.event = .some x.2.atom

omit [Nonempty P] in
theorem grow {hub : P} {ls : List V} {A W H : History P (Event V)} {Live : Set P}
    (hg : Good hub ls A W Live H) (hvis : ∀ w ∈ A.val, w.place ∈ Live → w ∈ W.val)
    {x : P × Action V} (hp : x.1 ∈ Live) (hq : Qualified ls x.2)
    (hcan : Permitted hub x.1 H.val x.2) :
    ∃ K, Good hub ls A W Live K ∧ H.val ⊆ K.val ∧ Present K x := by
  let e : MaybeEvent (Event V) := .some x.2.atom
  refine ⟨append H x.1 e,?_,append_subset _ _ _,_,append_mem _ _ _,rfl,rfl⟩
  refine ⟨?_,fun t ht => append_subset _ _ _ t (hg.subset t ht),?_,?_,?_⟩
  · intro t ht E hE
    rcases mem_append.mp ht with rfl | ht
    · exact Or.inr ⟨x.2,rfl,hq,hcan⟩
    · exact hg.rules t ht E hE
  · intro t ht htA
    rcases mem_append.mp ht with rfl | ht
    · exact hvis _ htA hp
    · exact hg.old t ht htA
  · intro t ht htA
    rcases mem_append.mp ht with rfl | ht
    · refine ⟨hp,?_⟩
      intro v hv
      cases hx : x.2 <;> simp [e,hx,Action.atom] at hv
    · exact hg.newOnly t ht htA
  · intro p
    exact (HiddenObservation.union_append_sequential_iff (fun t ht he =>
      hg.subset t (hvis t ht (he ▸ hp)))).trans (hg.seq p)

theorem complete (T : Topology (signature V) P) (κ : Correlation (signature V) P) (hub : P)
    (ps₀ : List P) (allP : ∀ p, p ∈ ps₀) (ls : List V)
    (M : Model (signature V) P) (hr : Rules hub ls M.history) (he : Env T κ hub M)
    (Live : Set P) (Vis : Set (World P (Event V)))
    (hlive : ∀ p ∈ Live, isSequential p M.history.val)
    (hdown : ∀ t ∈ M.history.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hvisible : ∀ t ∈ M.history.val, t.place ∈ Live → t ∈ Vis) :
    ∃ N, Rules hub ls N.history ∧ Fair hub ls N ∧ Env T κ hub N ∧
      N.learner = M.learner ∧ corrOf (base V) N = corrOf (base V) M ∧
      (∀ p h, IsLive (base V) N p h ↔ p ∈ Live) ∧ M.history.val ⊆ N.history.val ∧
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
  obtain ⟨vs,hvs₀⟩ := HBB4.Local.Hiding.proposed_list M.history.val.toList
  have hvs : ∀ v, PaddedEcho.Proposed M.history.val v → v ∈ vs := by
    rintro v ⟨w,hw,hE⟩
    exact hvs₀ w (mem_toList.mpr hw) v hE
  have initial : Good hub ls M.history W Live W := by
    refine ⟨fun t ht => hr t (hWA t ht),fun _ ht => ht,fun _ ht _ => ht,
      fun t ht hn => (hn (hWA t ht)).elim,?_⟩
    intro p
    exact ⟨fun hs => isSequential_of_events_in (fun _ ht _ => mem_unionHist.mpr (Or.inl ht)) hs,
      fun hs => isSequential_of_events_in (fun t ht _ => (mem_unionHist.mp ht).elim id (hWA t)) hs⟩
  let actions : List (P × Action V) := ps.flatMap fun p =>
    (vs.map fun v => (p,Action.echo v)) ++
    ls.flatMap fun l => vs.flatMap fun v => [(p,Action.slow l v),(p,Action.fast l v)]
  obtain ⟨H,hg,hsat⟩ := FiniteSaturation.exists_saturated actions (Good hub ls M.history W Live)
    Present (fun H x => x.1 ∈ Live ∧ Qualified ls x.2 ∧ Permitted hub x.1 H.val x.2)
    ⟨W,initial⟩ (by
      intro H hg x _ hx _
      obtain ⟨K,hK,hsub,hn⟩ := grow hg hvis hx.1 hx.2.1 hx.2.2
      exact ⟨K,hK,fun y ⟨t,ht,hy⟩ => ⟨t,hsub t ht,hy⟩,hn⟩)
  have propH {v} (hv : PaddedEcho.Proposed H.val v) : PaddedEcho.Proposed M.history.val v := by
    obtain ⟨t,ht,hE⟩ := hv
    by_cases old : t ∈ M.history.val
    · exact ⟨t,old,hE⟩
    · exact ((hg.newOnly t ht old).2 v hE).elim
  have member (p : P) (hp : p ∈ Live) (a : Action V) (hq : Qualified ls a)
      (hv : a.value ∈ vs) : (p,a) ∈ actions := by
    apply List.mem_flatMap.mpr
    refine ⟨p,(hps p).mpr hp,?_⟩
    cases a with
    | echo v => exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨v,hv,rfl⟩))
    | slow l v => exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
        ⟨l,hq,List.mem_flatMap.mpr ⟨v,hv,by simp⟩⟩))
    | fast l v => exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
        ⟨l,hq,List.mem_flatMap.mpr ⟨v,hv,by simp⟩⟩))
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
  have seqH {p} (hp : p ∈ Live) : isSequential p H.val :=
    isSequential_of_events_in (fun t ht _ => hHF t ht) ((seq p).mpr (hlive p hp))
  have sat (p : P) (hp : p ∈ Live) (a : Action V) (hq : Qualified ls a)
      (hc : Permitted hub p H.val a) : Present H (p,a) := by
    have hv : a.value ∈ vs := by
      cases a with
      | echo v => exact hvs v (propH hc.1)
      | slow l v =>
        rcases hc with ⟨_,hv,_⟩ | ⟨_,hv⟩
        · exact hvs v (propH hv)
        · exact hvs v (propH (seen_proposal hg.rules hv))
      | fast l v =>
        obtain ⟨e,he',hep,hE⟩ := hc hub hsH
        exact hvs v (propH (seen_proposal hg.rules ⟨e,he',hep,Or.inr (Or.inl hE)⟩))
    exact hsat (p,a) (member p hp a hq hv) ⟨hp,hq,hc⟩
  have atom {t u : World P (Event V)} (ht : t ∈ F.val) (hl : t.place ∈ Live) (hu : u ≪ t)
      {E} (hE : u.event = .some E) : u ∈ H.val :=
    ObservationClosure.twice_atom_original (C.time_subset (hLC t ht hl) u hu) hE
  have occ {p a} (h : Present H (p,a)) : OccursAt N p (Formula.ofEvent a.atom) := by
    obtain ⟨w,hw,hp,hE⟩ := h
    exact ⟨w,hHF w hw,hp,ofEvent_iff.mpr ⟨hE,hHF w hw⟩⟩
  have hcold {u} (hu : u ∈ C.val) (huM : u ∈ M.history.val) : u ∈ W.val := by
    by_cases h : u ∈ H.val
    · exact hg.old u h huM
    · exact hvis u huM ((hps _).mp (ObservationClosure.twice_new hu h).1)
  refine ⟨N,?_,⟨?_,?_,?_,?_,?_⟩,⟨rfl,PaddedEcho.run_corr _ _ _ _,(seq hub).mpr he.2.2⟩,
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
  · intro t ht hl hp v hprop l hls
    have hl' := (PaddedEcho.run_live T κ Live F t).mp hl
    have hhub : hub ∈ Live := hp ▸ hl'
    by_cases chosen : ∃ u, Seen hub H.val u
    · obtain ⟨u,hu⟩ := chosen
      exact ⟨u,occ (sat hub hhub (.slow l u) hls (canSlow_seen hg.rules hsH hu))⟩
    · obtain ⟨s,hs,hE⟩ := hprop
      exact ⟨v,occ (sat hub hhub (.slow l v) hls (Or.inl ⟨rfl,⟨s,atom ht hl' hs hE,hE⟩,
        fun u hu => (chosen ⟨u,hu⟩).elim⟩))⟩
  · intro t ht hl v htkn l hls
    have hl' := (PaddedEcho.run_live T κ Live F t).mp hl
    obtain ⟨s,hs,hTok⟩ := htkn
    obtain ⟨E,hE⟩ := token_atom hTok
    exact occ (sat t.place hl' (.slow l v) hls
      (canSlow_seen hg.rules hsH ⟨s,atom ht hl' hs hE,hTok⟩))
  · intro t ht hl v hprop
    have hl' := (PaddedEcho.run_live T κ Live F t).mp hl
    obtain ⟨s,hs,hE⟩ := hprop
    obtain ⟨u,hu⟩ := canEcho_exists hg.rules hsH (seqH hl') ⟨s,atom ht hl' hs hE,hE⟩
    exact ⟨u,occ (sat t.place hl' (.echo u) trivial hu)⟩
  · intro p hp t ht htp v hfast l hls
    have hp' := (PaddedEcho.run_live T κ Live F (finalWorld N p)).mp hp
    have htL : t.place ∈ Live := htp ▸ hp'
    have can : CanFast H.val v := by
      intro q hq
      have hqC : isSequential q C.val := ObservationClosure.sequential_twice_iff.mpr hq
      have hqt : isSequential q t.time := isSequential_of_events_in
        (fun s hs _ => C.time_subset (hLC t ht htL) s hs) hqC
      obtain ⟨e,het,hep,hE⟩ := (fast_permission_iff (N.time_le_of_mem ht) v).mpr hfast q hqt
      exact ⟨e,atom ht htL het hE,hep,hE⟩
    exact occ (sat p hp' (.fast l v) hls can)
  · intro t ht hn
    have hc := (mem_unionHist.mp ht).resolve_left hn
    have hnew : t.place ∈ Live ∧ ∀ v, t.event ≠ .some ⟨.propose,[v]⟩ := by
      by_cases h : t ∈ H.val
      · exact hg.newOnly t h hn
      · obtain ⟨hp,hE⟩ := ObservationClosure.twice_new hc h
        exact ⟨(hps _).mp hp,fun v hv => by rw [hE] at hv; cases hv⟩
    exact ⟨hnew.1,hnew.2,fun u hu huM => (mem_filterHist.mp (hcold (C.time_subset hc u hu) huM)).2⟩

theorem observes {hub : P} {ls : List V} {M : Model (signature V) P}
    (hf : Fair hub ls M) {p : P} (hp : IsLive (base V) M p M.history.val)
    {w} (hw : w ∈ M.history.val) {E} (hE : w.event = .some E)
    (hl : IsLive (base V) M w.place w.time) :
    ∃ e ∈ M.history.val, e.place = p ∧ ObservedAt M e (Formula.ofEvent E) := by
  have ha := thyLive_knowledgeDiamond hf.1 [] (Formula.ofEvent E) (.event E)
    (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _)
  have hpre : ⟪finalWorld M p⟫ ⊨[M] ⤒ᶠ (♢ᶠ↓[[]] ((base V).live ∧ᶠ Formula.ofEvent E)) := by
    apply (Sat.atEnd ..).mpr
    exact observedAt_iff.mp ⟨w,hw,Sat.and_intro M w hl (ofEvent_iff.mpr ⟨hE,hw⟩)⟩
  obtain ⟨e,he,hep,ho⟩ := (Sat.sometime ..).mp (ha hpre hp)
  exact ⟨e,he,hep,observedAt_iff.mpr ho⟩

def protocol (T : Topology (signature V) P) (κ : Correlation (signature V) P) (hub : P)
    (ps : List P) (allP : ∀ p, p ∈ ps) (ls : List V) :
    Protocol (signature V) P (base V) where
  executions := fun M => Rules hub ls M.history
  env := Env T κ hub
  fair := Fair hub ls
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
    obtain ⟨N,hN,hf,heN,hT,hκ,hl,hsub,hn⟩ := complete T κ hub ps allP ls M hr he
      Live Set.univ hlive (by intros; trivial) (by intros; trivial)
    exact ⟨N,hN,hf,heN,hT,hκ,hl,hsub,fun w hw h => ⟨(hn w hw h).1,(hn w hw h).2.1⟩⟩

theorem hidingCompletion (T : Topology (signature V) P) (κ : Correlation (signature V) P) (hub : P)
    (ps : List P) (allP : ∀ p, p ∈ ps) (ls : List V) :
    (protocol T κ hub ps allP ls).HidingCompletion := by
  intro M hr he Live Vis hlive hdown hvis
  obtain ⟨N,hN,hf,heN,hT,hκ,hl,hsub,hn⟩ := complete T κ hub ps allP ls M hr he
    Live Vis hlive hdown hvis
  exact ⟨N,hN,hf,heN,hT,hκ,hl,hsub,fun w hw h => ⟨(hn w hw h).1,(hn w hw h).2.2⟩⟩

theorem disseminate_delivery {hub : P} {ls : List V} {M : Model (signature V) P}
    (hr : Rules hub ls M.history) (hf : Fair hub ls M)
    {p : P} (hp : IsLive (base V) M p M.history.val)
    {b l v : V} (hl : l ∈ ls) {w} (hw : w ∈ M.history.val)
    (hwL : IsLive (base V) M w.place w.time)
    (hE : w.event = .some ⟨.deliverSlow,[b,v]⟩) :
    OccursAt M p ((symbols 0).deliverSlow l v) := by
  obtain ⟨e,he,hep,s,hs,hsE⟩ := observes hf hp hw hE hwL
  have hsM := M.history.time_subset he s hs
  have seen : Seen hub e.time v := by
    rcases (rule hr hsM (a := .slow b v) (ofEvent_iff.mp hsE).1).2 with ⟨hq,_⟩ | ⟨_,z,hz,hTok⟩
    · exact ⟨s,hs,hq,Or.inr (Or.inr ⟨b,(ofEvent_iff.mp hsE).1⟩)⟩
    · exact ⟨z,accessible_trans (M.time_le_of_mem he) hz hs,hTok⟩
  obtain ⟨d,hd,hdp,hdE⟩ := hf.2.2.1 e he (live_at_event hf.1 hp he hep) v seen l hl
  exact ⟨d,hd,hdp.trans hep,hdE⟩

theorem cascade_token {hub : P} {ls : List V} {M : Model (signature V) P}
    (hr : Rules hub ls M.history) (hf : Fair hub ls M)
    (hs : isSequential hub M.history.val) (hh : IsLive (base V) M hub M.history.val)
    {v l : V} (htok : Seen hub M.history.val v) (hl : l ∈ ls)
    {p : P} (hp : IsLive (base V) M p M.history.val) :
    OccursAt M p ((symbols 0).deliverSlow l v) := by
  have fromHub {u} {d : World P (Event V)} (hd : d ∈ M.history.val) (hdp : d.place = hub)
      (hD : ⟪d⟫ ⊨[M] (symbols 0).deliverSlow l u) :
      OccursAt M p ((symbols 0).deliverSlow l v) := by
    have huv := tokens_agree hr hs (slow_token hr hd (ofEvent_iff.mp hD).1) htok
    subst u
    exact disseminate_delivery hr hf hp hl hd (live_at_event hf.1 hh hd hdp) (ofEvent_iff.mp hD).1
  obtain ⟨t,ht,hTok⟩ := htok
  have htL := live_at_event hf.1 hh ht hTok.1
  rcases hTok.2 with ⟨hP,_⟩ | hE | ⟨b,hD⟩
  · obtain ⟨e,he,hep,s,hs',hsE⟩ := observes hf hh ht hP htL
    obtain ⟨u,d,hd,hdp,hD⟩ := hf.2.1 e he (live_at_event hf.1 hh he hep) hep v
      ⟨s,hs',(ofEvent_iff.mp hsE).1⟩ l hl
    exact fromHub hd hdp hD
  · obtain ⟨u,d,hd,hdp,hD⟩ := hf.2.1 t ht htL hTok.1 v
      (rule hr ht (a := .echo v) hE).2.1 l hl
    exact fromHub hd hdp hD
  · exact disseminate_delivery hr hf hp hl ht htL hD

theorem correct (T : Topology (signature V) P) (κ : Correlation (signature V) P) (hub : P)
    (hQ : ∀ l Q, Q ∈ (T l).quorums → hub ∈ Q)
    (ps : List P) (allP : ∀ p, p ∈ ps) (ls : List V) :
    HBB4.Local.CorrectOn (protocol T κ hub ps allP ls) (fun l => l ∈ ls) := by
  have pivot {M : Model (signature V) P} (he : Env T κ hub M) {l : V}
      (hl : ∃ Q ∈ (M.learner l).quorums, ∀ p ∈ Q, IsLive (base V) M p M.history.val) :
      IsLive (base V) M hub M.history.val := by
    obtain ⟨Q,h,hl⟩ := hl
    exact hl hub (hQ l Q (he.1 ▸ h))
  refine ⟨?_,?_,?_⟩
  · intro M hr he a b v u _ ⟨w,hw,hv⟩ ⟨t,ht,hu⟩
    exact tokens_agree hr he.2.2 (slow_token hr hw (ofEvent_iff.mp hv).1)
      (slow_token hr ht (ofEvent_iff.mp hu).1)
  · intro M hr he hf l v hl hq hU ⟨w,hw,hwL,ho⟩ p hp
    have hh := pivot he hq
    have hknown : ⟪finalWorld M hub⟫ ⊨[M] ♢ᶠ↓[[]] ((base V).live ∧ᶠ ♢ᶠ↓[[]] ((base V).propose v)) :=
      observedAt_iff.mp ⟨w,hw,Sat.and_intro M w hwL (observedAt_iff.mp ho)⟩
    have hk := knowledgeDiamond_sometime_at_end_formula (M := M) (hTheory := hf.1)
      (hAllowed := .known _) (hLive := hh) (hEvent := hknown)
    obtain ⟨e,he',hep,hobs⟩ := (Sat.sometime ..).mp hk
    obtain ⟨t,ht,ht'⟩ := observedAt_iff.mpr hobs
    obtain ⟨s,hs,hs'⟩ := observedAt_iff.mpr ht'
    obtain ⟨u,d,hd,hdp,hE⟩ := hf.2.1 e he' (live_at_event hf.1 hh he' hep) hep v
      ⟨s,accessible_trans (M.time_le_of_mem he') hs ht,(ofEvent_iff.mp hs').1⟩ l hl
    obtain ⟨s₁,hs₁,hE₁⟩ := seen_proposal hr (slow_token hr hd (ofEvent_iff.mp hE).1)
    obtain ⟨s₂,hs₂,hE₂⟩ := ho
    obtain ⟨z,_,hz⟩ := hU
    have huv := (hz u ⟨s₁,hs₁,ofEvent_iff.mpr ⟨hE₁,hs₁⟩⟩).trans
      (hz v ⟨s₂,M.history.time_subset hw s₂ hs₂,hE₂⟩).symm
    subst u
    exact disseminate_delivery hr hf hp hl hd (live_at_event hf.1 hh hd hdp) (ofEvent_iff.mp hE).1
  · intro M hr he hf a b v hb _ hq ⟨w,hw,hE⟩ p hp
    exact cascade_token hr hf he.2.2 (pivot he hq) (slow_token hr hw (ofEvent_iff.mp hE).1) hb hp

theorem fast_happy {hub : P} {ls : List V} {M : Model (signature V) P}
    (hr : Rules hub ls M.history) (hf : Fair hub ls M)
    (hAll : ∀ p, IsLive (base V) M p M.history.val)
    {a v : V} (ha : a ∈ ls) (hUnique : UniqueOccurrence M (symbols 0).propose)
    (hProposed : Occurs M ((symbols 0).propose v)) (p : P) :
    OccursAt M p ((symbols 0).deliverFast a v) := by
  have echo (q : P) : OccursAt M q ((symbols 0).echo v) := by
    obtain ⟨s,hs,hS⟩ := hProposed
    obtain ⟨e,he,hep,t,ht,hT⟩ := observes hf (hAll q) hs (ofEvent_iff.mp hS).1
      (live_at_event hf.1 (hAll s.place) hs rfl)
    obtain ⟨u,d,hd,hdp,hD⟩ := hf.2.2.2.1 e he (live_at_event hf.1 (hAll q) he hep) v
      ⟨t,ht,(ofEvent_iff.mp hT).1⟩
    obtain ⟨z,hz,hZ⟩ := (rule hr hd (a := .echo u) (ofEvent_iff.mp hD).1).2.1
    obtain ⟨_,_,hu⟩ := hUnique
    have huv := (hu u ⟨z,M.history.time_subset hd z hz,
      ofEvent_iff.mpr ⟨hZ,M.history.time_subset hd z hz⟩⟩).trans (hu v ⟨s,hs,hS⟩).symm
    subst u
    exact ⟨d,hd,hdp.trans hep,hD⟩
  have hbox : ⊨[M] □ᶠ↓[[]] ((symbols 0).live ∧ᶠ (symbols 0).echo v) := by
    intro z
    apply (Sat.boxEmpty M _ _).mpr
    intro q
    obtain ⟨e,he,heq,hE⟩ := echo q
    exact (Sat.past M _ _).mpr
      ⟨e,he,heq,Sat.and_intro M e (live_at_event hf.1 (hAll q) he heq) hE⟩
  have hax := thyLive_knowledgeBox hf.1 [] ((symbols 0).echo v) (KnowledgeBody.event _)
    (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _)
  have known := Sat.imp_elim M _ (Sat.imp_elim M _ hax ((Sat.atEnd M _ _).mpr (hbox p))) (hAll p)
  obtain ⟨t,ht,htp,hAllEcho⟩ := (Sat.sometime M _ _).mp known
  apply hf.2.2.2.2 p (hAll p) t ht htp v _ a ha
  apply sequentialEchoes_iff.mpr
  intro q _
  exact (Sat.past M _ _).mp ((Sat.boxEmpty M t _).mp hAllEcho q)

theorem fastGuarantees (T : Topology (signature V) P) (κ : Correlation (signature V) P) (hub : P)
    (hQ : ∀ l Q, Q ∈ (T l).quorums → hub ∈ Q)
    (ps : List P) (allP : ∀ p, p ∈ ps) (ls : List V) :
    HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (r := 0)
      (protocol T κ hub ps allP ls) (fun l => l ∈ ls) := by
  constructor
  · intro M hr w hw a v hv
    obtain ⟨hE,hm⟩ := ofEvent_iff.mp hv
    exact (fast_permission_iff hw v).mp (rule hr hm (a := .fast a v) hE).2
  · intro M hr he a b v u _ _ ⟨w,hw,hv⟩ hu
    have ht := fast_token hr he.2.2 hw (ofEvent_iff.mp hv).1
    rcases occurs_deliver_iff.mp hu with ⟨t,hm,hE⟩ | ⟨t,hm,hE⟩
    · exact tokens_agree hr he.2.2 ht (slow_token hr hm (ofEvent_iff.mp hE).1)
    · exact tokens_agree hr he.2.2 ht (fast_token hr he.2.2 hm (ofEvent_iff.mp hE).1)
  · intro M hr he hf a b v hb _ _ ⟨Q,hq,hL⟩ ⟨w,hw,hE⟩ p hp
    exact cascade_token hr hf he.2.2 (hL hub (hQ b Q (he.1 ▸ hq)))
      (fast_token hr he.2.2 hw (ofEvent_iff.mp hE).1) hb hp
  · intro M hf p hp t ht htp a ha v hv
    exact hf.2.2.2.2 p hp t ht htp v hv a ha
  · intro M hr hf hAll hU a ha v hV p
    exact fast_happy hr hf hAll ha hU hV p

end ModalDistribution.LowerBound.HubFast
