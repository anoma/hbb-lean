import ModalDistribution.LowerBound.Clocks.ClockHBB4Facts

/-! # Original-rule hiding completion on the threshold clock -/
namespace ModalDistribution.LowerBound.HBB4.Clock.Construction
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open Stable.Construction
open scoped Formula PreHistory
open HidingClockExclusion.Finite (Sig T Q κ)
open ZeroBudget.CompletionConstruction (Seen Certificate)

noncomputable section

variable (B : Nat) (hB : 1 ≤ B)

def model (B : Nat) (Live : Set (Fin 4)) (H : History (Fin 4) Sig.EventType) : Model Sig (Fin 4) :=
  PaddedEcho.run T (κ (B+4)) Live H

theorem model_correlation (Live : Set (Fin 4)) (H : History (Fin 4) Sig.EventType) :
    corrOf (symbols B).toBase (model B Live H) = κ (B+4) := PaddedEcho.run_corr T (κ (B+4)) Live H

theorem model_live (Live : Set (Fin 4)) (H : History (Fin 4) Sig.EventType)
    (w : World (Fin 4) Sig.EventType) :
    (⟪w⟫ ⊨[model B Live H] (symbols B).live) ↔ w.place ∈ Live := PaddedEcho.run_live T (κ (B+4)) Live H w

include hB in
theorem preserve_environment {M : Model Sig (Fin 4)} (he : Env (symbols B) M)
    (hT : M.learner = T) (hκ : corrOf (symbols B).toBase M = κ (B+4))
    (Live : Set (Fin 4)) (H : History (Fin 4) Sig.EventType)
    (hb : BackwardRules (model B Live H) (symbols B))
    (hseq : ∀ p, isSequential (Event := Sig.EventType) p M.history.val →
      isSequential (Event := Sig.EventType) p H.val) : Env (symbols B) (model B Live H) := by
  obtain ⟨q,hq,hs⟩ := Clock.main_witness he hT hκ
  exact Clock.environment hB hb rfl (model_correlation B Live H) ⟨q,hq,hseq q hs⟩

def Enabled (B : Nat) (T : Topology Sig (Fin 4)) (Live : Set (Fin 4))
    (H : History (Fin 4) (Sig).EventType) (p : Fin 4) (a : Action (Fin 2) B) : Prop :=
  p ∈ Live ∧ match a with
  | .echo v => Seen H ⟨.propose,[v]⟩ ∧ ∀ u, ¬ Present H p (.echo u : Action (Fin 2) B)
  | .vote l v n => if n.val = 0 then Certificate T H l ⟨.echo,[v]⟩
      else Certificate T H l ⟨.vote (n.val-1),[l,v]⟩
  | .slow l v => Certificate T H l ⟨.vote B,[l,v]⟩
  | .fast _ v => ∀ q, isSequential (Event := (Sig).EventType) q H.val →
      ∃ w ∈ H.val, w.place = q ∧ w.event = .some ⟨.echo,[v]⟩

def run (B : Nat) (M₀ : Model Sig (Fin 4)) (Live : Set (Fin 4))
    (H : History (Fin 4) (Sig).EventType) : Model Sig (Fin 4) :=
  model B Live (unionHist M₀.history H)

structure Good (B : Nat) (M₀ : Model Sig (Fin 4)) (Live : Set (Fin 4))
    (Vis : Set (World (Fin 4) (Sig).EventType))
    (H : History (Fin 4) (Sig).EventType) : Prop where
  backward : BackwardRules (run B M₀ Live H) (symbols B)
  environment : Env (symbols B) (run B M₀ Live H)
  thyLive : Theory.Valid (M := run B M₀ Live H) (ThyLive (symbols B).liveSymb)
  oldLive : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ H.val
  oldVisible : ∀ t ∈ H.val, t ∈ M₀.history.val → t ∈ Vis
  sequential : ∀ p, isSequential (Event := (Sig).EventType) p
      (unionHist M₀.history H).val ↔
    isSequential (Event := (Sig).EventType) p M₀.history.val
  newOnly : ∀ t ∈ H.val, t ∉ M₀.history.val → t.place ∈ Live ∧
    ∀ v : Fin 2, t.event ≠ .some ⟨.propose,[v]⟩

theorem visible_backward (M₀ : Model Sig (Fin 4)) (Live : Set (Fin 4))
    (H : History (Fin 4) Sig.EventType)
    (hb : BackwardRules (run B M₀ Live H) (symbols B)) :
    BackwardRules (model B Live H) (symbols B) := by
  apply backwardRules_of_cover (distinct_symbols B)
  intro w hw E hE _
  exact ⟨run B M₀ Live H,hb,rfl,rfl,mem_unionHist.mpr (Or.inr hw)⟩

include hB in
theorem visible_environment (M₀ : Model Sig (Fin 4)) (Live : Set (Fin 4))
    (H : History (Fin 4) Sig.EventType)
    (hb : BackwardRules (run B M₀ Live H) (symbols B))
    (he : Env (symbols B) (run B M₀ Live H)) : Env (symbols B) (model B Live H) := by
  apply preserve_environment B hB he rfl (model_correlation B _ _) Live H (visible_backward B M₀ Live H hb)
  intro p hs
  exact isSequential_of_events_in (fun t ht _ => mem_unionHist.mpr (Or.inr ht)) hs

 theorem seen_origin (M₀ : Model Sig (Fin 4)) (Live : Set (Fin 4))
    (H : History (Fin 4) Sig.EventType)
    (hb : BackwardRules (run B M₀ Live H) (symbols B))
    {l v : Fin 2} {n : Nat} (hv : Seen H ⟨.vote n,[l,v]⟩) : Certificate T H l ⟨.echo,[v]⟩ := by
  obtain ⟨t,ht,hE⟩ := hv
  have hcert := Clock.vote_echo_certificate (visible_backward B M₀ Live H hb)
    (model_correlation B Live H) ht hE
  obtain ⟨Q,hQ,hall⟩ := hcert
  refine ⟨Q,hQ,fun q hq => ?_⟩
  obtain ⟨s,hs,hsp,he⟩ := hall q hq
  exact ⟨s,H.time_subset ht s hs,hsp,he⟩

theorem vote_prerequisite_origin (M₀ : Model Sig (Fin 4)) (Live : Set (Fin 4))
    (H : History (Fin 4) Sig.EventType)
    (hb : BackwardRules (run B M₀ Live H) (symbols B))
    {l v : Fin 2} {n : Nat}
    (hv : if n = 0 then Certificate T H l ⟨.echo,[v]⟩
      else Certificate T H l ⟨.vote (n-1),[l,v]⟩) : Certificate T H l ⟨.echo,[v]⟩ := by
  by_cases hn : n = 0
  · simpa only [ite_eq_left hn] using hv
  · rw [ite_eq_right hn] at hv
    obtain ⟨Q,hQ,hall⟩ := hv
    obtain ⟨q,hq,_⟩ := (T l).pairwiseInter hQ hQ
    obtain ⟨t,ht,_,he⟩ := hall q hq
    exact seen_origin B M₀ Live H hb ⟨t,ht,he⟩

 include hB in
theorem local_enabled (M₀ : Model Sig (Fin 4)) (Live : Set (Fin 4))
    (H : History (Fin 4) Sig.EventType)
    (hb : BackwardRules (run B M₀ Live H) (symbols B))
    (he : Env (symbols B) (run B M₀ Live H)) (p : Fin 4) (a : Action (Fin 2) B)
    (ha : Enabled B T Live H p a) : LocalRules (symbols B) T (κ (B+4)) (p,.some a.atom,H.val) := by
  cases a with
  | echo v₀ =>
    obtain ⟨_,hv,hnone⟩ := ha
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro v he
      simp [World.event, Action.atom, symbols] at he
      subst v
      exact hv
    · intro l v he; simp [World.event, Action.atom, symbols] at he
    · intro l v n he; simp [World.event, Action.atom, symbols] at he
    · intro l v he; simp [World.event, Action.atom, symbols] at he
    · intro l v he; simp [World.event, Action.atom, symbols] at he
    · intro v u _ hu
      exact (hnone u hu).elim
    · intro l b v u n he; simp [World.event, Action.atom, symbols] at he
  | vote l₀ v₀ n₀ =>
    obtain ⟨_,hpre⟩ := ha
    have hsource := vote_prerequisite_origin B M₀ Live H hb hpre
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro v he; simp [World.event, Action.atom, symbols] at he
    · intro l v hE
      simp [World.event, Action.atom, symbols] at hE
      have hn : n₀.val = 0 := EventSymbol.vote.inj hE.1
      obtain ⟨_,rfl,rfl⟩ := hE
      exact Or.inl (by simp only [ite_eq_left hn] at hpre; exact hpre)
    · intro l v n hE
      simp [World.event, Action.atom, symbols] at hE
      have hn : n₀.val = n+1 := EventSymbol.vote.inj hE.1
      obtain ⟨_,rfl,rfl⟩ := hE
      simp only [ite_eq_right (by omega : n₀.val ≠ 0)] at hpre
      simp only [hn,Nat.add_sub_cancel] at hpre
      exact hpre
    · intro l v he; simp [World.event, Action.atom, symbols] at he
    · intro l v he; simp [World.event, Action.atom, symbols] at he
    · intro v u he; simp [World.event, Action.atom, symbols] at he
    · intro l b v u n hE hu hc hne
      simp [World.event, Action.atom, symbols] at hE
      obtain ⟨_,rfl,rfl⟩ := hE
      have hlb : l₀ = b := by
        rcases hc with ⟨hl,hb⟩ | ⟨hl,hb,_⟩
        · exact hl.trans hb.symm
        · exact hl.trans hb.symm
      subst b
      obtain ⟨t,ht,_,hE⟩ := hu
      have hother := seen_origin B M₀ Live H hb ⟨t,ht,hE⟩
      have hcorr : Correlated (model B Live H) (symbols B).correlationSymb
          (finalWorld (model B Live H) (0 : Fin 4)) l₀ l₀ := by
        change corrOf (symbols B).toBase (model B Live H) _ _ _ _
        rw [model_correlation]
        exact hc
      have heq := Clock.echo_certificates_agree (visible_backward B M₀ Live H hb)
        (visible_environment B hB M₀ Live H hb he) hcorr hsource hother
      exact (hne heq.symm).elim
  | slow l₀ v₀ =>
    obtain ⟨_,hc⟩ := ha
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro v he; simp [World.event, Action.atom, symbols] at he
    · intro l v he; simp [World.event, Action.atom, symbols] at he
    · intro l v n he; simp [World.event, Action.atom, symbols] at he
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
      obtain ⟨rfl,rfl⟩ := he
      exact hc
    · intro l v he; simp [World.event, Action.atom, symbols] at he
    · intro v u he; simp [World.event, Action.atom, symbols] at he
    · intro l b v u n he; simp [World.event, Action.atom, symbols] at he
  | fast l₀ v₀ =>
    obtain ⟨_,hc⟩ := ha
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro v he; simp [World.event, Action.atom, symbols] at he
    · intro l v he; simp [World.event, Action.atom, symbols] at he
    · intro l v n he; simp [World.event, Action.atom, symbols] at he
    · intro l v he; simp [World.event, Action.atom, symbols] at he
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
      obtain ⟨rfl,rfl⟩ := he
      exact hc
    · intro v u he; simp [World.event, Action.atom, symbols] at he
    · intro l b v u n he; simp [World.event, Action.atom, symbols] at he

include hB in
theorem close_good (M₀ : Model Sig (Fin 4)) (Live : Set (Fin 4))
    (Vis : Set (World (Fin 4) (Sig).EventType)) (H : History (Fin 4) (Sig).EventType)
    (ps : List (Fin 4)) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (hb : BackwardRules (run B M₀ Live H) (symbols B))
    (he : Env (symbols B) (run B M₀ Live H))
    (hold : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ H.val)
    (hvis : ∀ t ∈ H.val, t ∈ M₀.history.val → t ∈ Vis)
    (hseq : ∀ p, isSequential (Event := (Sig).EventType) p
      (unionHist M₀.history H).val ↔ isSequential p M₀.history.val)
    (hnew : ∀ t ∈ H.val, t ∉ M₀.history.val → t.place ∈ Live ∧
      ∀ v : Fin 2, t.event ≠ .some ⟨.propose,[v]⟩)
    (hlive : ∀ p ∈ Live, isSequential (Event := (Sig).EventType) p M₀.history.val) :
    Good B M₀ Live Vis (ObservationClosure.twice H ps) := by
  let K := ObservationClosure.twice H ps
  have hseq' : ∀ p, isSequential (Event := (Sig).EventType) p
      (unionHist M₀.history K).val ↔ isSequential p M₀.history.val :=
    fun p => (HiddenObservation.union_twice_sequential_iff
      (fun t ht hp => hold t ht ((hps t.place).mp hp))).trans (hseq p)
  have hbK : BackwardRules (run B M₀ Live K) (symbols B) := by
    apply backwardRules_of_cover (distinct_symbols B)
    intro w hw E hE _
    refine ⟨run B M₀ Live H,hb,rfl,rfl,?_⟩
    rcases mem_unionHist.mp hw with hw | hw
    · exact mem_unionHist.mpr (Or.inl hw)
    · exact mem_unionHist.mpr (Or.inr (ObservationClosure.twice_atom_original hw hE))
  refine ⟨hbK, ?_, ?_, ?_, ?_, hseq', ?_⟩
  · exact preserve_environment B hB he rfl (model_correlation B _ _) Live _ hbK
      (fun p hs => (hseq' p).mpr ((hseq p).mp hs))
  · apply HiddenObservation.thyLive
      (fun t ht => mem_unionHist.mpr (Or.inr ht))
      (fun w => (model_live B _ _ w).trans (hps w.place).symm)
    · intro t ht hp
      rcases mem_unionHist.mp ht with ht | ht
      · exact ObservationClosure.subset_twice H ps t (hold t ht ((hps t.place).mp hp))
      · exact ht
    · intro p hp
      exact (hseq' p).mpr (hlive p ((hps p).mp hp))
  · intro t ht hp
    exact ObservationClosure.subset_twice H ps t (hold t ht hp)
  · intro t ht htold
    by_cases htH : t ∈ H.val
    · exact hvis t htH htold
    · obtain ⟨hp,_⟩ := ObservationClosure.twice_new ht htH
      exact (htH (hold t htold ((hps t.place).mp hp))).elim
  · intro t ht htold
    by_cases htH : t ∈ H.val
    · exact hnew t htH htold
    · obtain ⟨hp,he⟩ := ObservationClosure.twice_new ht htH
      exact ⟨(hps t.place).mp hp,fun v hh => by rw [he] at hh; cases hh⟩

include hB in
theorem grow_good (M₀ : Model Sig (Fin 4)) (Live : Set (Fin 4))
    (Vis : Set (World (Fin 4) (Sig).EventType))
    (ps : List (Fin 4)) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (hlive : ∀ p ∈ Live, isSequential (Event := (Sig).EventType) p M₀.history.val)
    (H : History (Fin 4) (Sig).EventType) (hg : Good B M₀ Live Vis H)
    (p : Fin 4) (a : Action (Fin 2) B) (ha : Enabled B T Live H p a) :
    ∃ K, Good B M₀ Live Vis K ∧ H.val ⊆ K.val ∧ Present K p a := by
  let J := append H p (.some a.atom)
  let K := ObservationClosure.twice J ps
  have hsub := append_subset H p (.some a.atom)
  have hb : BackwardRules (run B M₀ Live J) (symbols B) := by
    apply backward_of_local
    intro t ht
    rw [show corrOf (symbols B).toBase (run B M₀ Live J) = κ (B+4) from model_correlation B _ _]
    rcases mem_unionHist.mp ht with ht | ht
    · have hh := local_of_backward hg.backward (mem_unionHist.mpr (Or.inl ht))
      rw [show corrOf (symbols B).toBase (run B M₀ Live H) = κ (B+4) from model_correlation B _ _] at hh
      exact hh
    · rcases mem_append.mp ht with rfl | ht
      · exact local_enabled B hB M₀ Live H hg.backward hg.environment p a ha
      · have hh := local_of_backward hg.backward (mem_unionHist.mpr (Or.inr ht))
        rw [show corrOf (symbols B).toBase (run B M₀ Live H) = κ (B+4) from model_correlation B _ _] at hh
        exact hh
  have hseq : ∀ q, isSequential (Event := (Sig).EventType) q
      (unionHist M₀.history J).val ↔ isSequential q M₀.history.val :=
    fun q => (HiddenObservation.union_append_sequential_iff
      (fun t ht hp => hg.oldLive t ht (hp ▸ ha.1))).trans (hg.sequential q)
  have he : Env (symbols B) (run B M₀ Live J) :=
    preserve_environment B hB hg.environment rfl (model_correlation B _ _) Live _ hb
      (fun q hs => (hseq q).mpr ((hg.sequential q).mp hs))
  have hold : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ J.val :=
    fun t ht hp => hsub t (hg.oldLive t ht hp)
  have hvis : ∀ t ∈ J.val, t ∈ M₀.history.val → t ∈ Vis := by
    intro t ht htold
    rcases mem_append.mp ht with rfl | ht
    · have hh := hg.oldLive (p,.some a.atom,H.val) htold ha.1
      exact False.elim (PreHistory.accessible_irrefl _ hh)
    · exact hg.oldVisible t ht htold
  have hnew : ∀ t ∈ J.val, t ∉ M₀.history.val → t.place ∈ Live ∧
      ∀ v : Fin 2, t.event ≠ .some ⟨.propose,[v]⟩ := by
    intro t ht htold
    rcases mem_append.mp ht with rfl | ht
    · refine ⟨ha.1,?_⟩
      intro v
      cases a <;> simp [World.event,Action.atom]
    · exact hg.newOnly t ht htold
  refine ⟨K, close_good B hB M₀ Live Vis J ps hps hb he hold hvis hseq hnew hlive,
    fun t ht => ObservationClosure.subset_twice J ps t (hsub t ht), ?_⟩
  exact ⟨(p,.some a.atom,H.val),ObservationClosure.subset_twice J ps _ (append_mem H p _),rfl,rfl⟩

theorem forward_of_saturated (M₀ : Model Sig (Fin 4)) (Live : Set (Fin 4))
    (Vis : Set (World (Fin 4) (Sig).EventType))
    (H : History (Fin 4) (Sig).EventType) (hg : Good B M₀ Live Vis H)
    (hsat : ∀ p a, Enabled B T Live H p a → Present H p a) :
    ForwardRules (run B M₀ Live H) (symbols B) := by
  let M := run B M₀ Live H
  have visible : ∀ t ∈ M.history.val, (⟪t⟫ ⊨[M] (symbols B).live) → t ∈ H.val := by
    intro t ht hl
    rcases mem_unionHist.mp ht with ht | ht
    · exact hg.oldLive t ht ((model_live B _ _ t).mp hl)
    · exact ht
  have obs : ∀ {t : World (Fin 4) (Sig).EventType} {E : Sig.EventType},
      t ∈ H.val → ObservedAt M t (Formula.ofEvent E) → Seen H E := by
    intro t E ht ⟨u,hu,he⟩
    exact ⟨u,H.time_subset ht u hu,(ofEvent_iff.mp he).1⟩
  have cert : ∀ {t : World (Fin 4) (Sig).EventType} {l : Fin 2} {E : Sig.EventType},
      t ∈ H.val → (⟪t⟫ ⊨[M] □ᶠ↓[[l]] (Formula.ofEvent E)) →
      Certificate T H l E := by
    intro t l E ht hc
    obtain ⟨Q,hQ,hall⟩ := quorum_exists_iff.mp hc
    refine ⟨Q,hQ,fun q hq => ?_⟩
    obtain ⟨u,hu,hup,he⟩ := hall q hq
    exact ⟨u,H.time_subset ht u hu,hup,(ofEvent_iff.mp he).1⟩
  have perform : ∀ p (a : Action (Fin 2) B), Present H p a → OccursAt M p (Formula.ofEvent a.atom) := by
    intro p a ⟨t,ht,htp,he⟩
    have htM : t ∈ M.history.val := mem_unionHist.mpr (Or.inr ht)
    exact ⟨t,htM,htp,ofEvent_iff.mpr ⟨he,htM⟩⟩
  constructor
  · intro w _ v htrig
    obtain ⟨t,ht,htp,hs⟩ := (Sat.sometime M w _).mp htrig
    obtain ⟨hl,ho⟩ := (Sat.and ..).mp hs
    by_cases hex : ∃ u, Present H t.place (.echo u : Action (Fin 2) B)
    · obtain ⟨u,hu⟩ := hex
      refine ⟨u,(Sat.sometime ..).mpr ?_⟩
      exact htp ▸ perform t.place (.echo u) hu
    · have hel : Enabled B T Live H t.place (.echo v) :=
        ⟨(model_live B _ _ t).mp hl,obs (visible t ht hl) (observedAt_iff.mpr ho),
          fun u hu => hex ⟨u,hu⟩⟩
      refine ⟨v,(Sat.sometime ..).mpr ?_⟩
      exact htp ▸ perform t.place (.echo v) (hsat _ _ hel)
  · intro t ht l v hl _ hc
    apply (Sat.sometime ..).mpr
    exact perform t.place (.vote l v 0)
      (hsat _ _ ⟨(model_live B _ _ t).mp hl,cert (visible t ht hl) hc⟩)
  · intro t ht l s v hl _ hcorr ho
    have hls : l = s := Clock.diagonal (model_correlation B _ _) t (everytime_now_of_mem _ ht hcorr)
    subst s
    have hsource : Certificate T H l ⟨.echo,[v]⟩ :=
      seen_origin B M₀ Live H hg.backward (obs (visible t ht hl) (observedAt_iff.mpr ho))
    apply (Sat.sometime ..).mpr
    exact perform t.place (.vote l v 0)
      (hsat _ _ ⟨(model_live B _ _ t).mp hl,by simpa using hsource⟩)
  · intro t ht l v n hn hl _ hc
    have hnB : n < B := hn
    let index : Fin (B+1) := ⟨n+1,by omega⟩
    apply (Sat.sometime ..).mpr
    exact perform t.place (.vote l v index)
      (hsat _ _ ⟨(model_live B _ _ t).mp hl,by
        change (if n+1 = 0 then _ else _)
        rw [ite_eq_right (by omega),Nat.add_sub_cancel]
        exact cert (visible t ht hl) hc⟩)
  · intro w _ l v htrig
    obtain ⟨t,ht,htp,hs⟩ := (Sat.sometime M w _).mp htrig
    obtain ⟨hl,hc⟩ := (Sat.and ..).mp hs
    apply (Sat.sometime ..).mpr
    exact htp ▸ perform t.place (.slow l v)
      (hsat _ _ ⟨(model_live B _ _ t).mp hl,cert (visible t ht hl) hc⟩)
  · intro w _ l v htrig
    obtain ⟨t,ht,htp,hs⟩ := (Sat.sometime M w _).mp htrig
    obtain ⟨hl,hc⟩ := (Sat.and ..).mp hs
    have htH := visible t ht hl
    have hseq : ∀ q, isSequential (Event := (Sig).EventType) q H.val →
        ∃ u ∈ H.val, u.place = q ∧ u.event = .some ⟨.echo,[v]⟩ := by
      intro q hq
      obtain ⟨u,hu,hup,he⟩ := (sequentialEchoes_iff.mp hc) q
        (Params.isSequential_mono (H.time_subset htH) hq)
      exact ⟨u,H.time_subset htH u hu,hup,(ofEvent_iff.mp he).1⟩
    apply (Sat.sometime ..).mpr
    exact htp ▸ perform t.place (.fast l v)
      (hsat _ _ ⟨(model_live B _ _ t).mp hl,hseq⟩)

include hB in
/-- Every original HBB4 prefix on the threshold clock has a fair completion
retaining any prescribed downward-closed visible part. -/
theorem hiding_extension
    (participants : List (Fin 4)) (hparticipants : ∀ p, p ∈ participants)
    (values : List (Fin 2)) (hvalues : ∀ v, v ∈ values)
    (M₀ : Model Sig (Fin 4)) (hb : BackwardRules M₀ (symbols B))
    (he : Env (symbols B) M₀) (hT : M₀.learner = T) (hκ : corrOf (symbols B).toBase M₀ = κ (B+4))
    (Live : Set (Fin 4)) (Vis : Set (World (Fin 4) (Sig).EventType))
    (hlive : ∀ p ∈ Live, isSequential (Event := (Sig).EventType) p M₀.history.val)
    (hdown : ∀ t ∈ M₀.history.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hvis : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ Vis) :
    ∃ M' : Model Sig (Fin 4), BackwardRules M' (symbols B) ∧
      Fair (symbols B) M' ∧ Env (symbols B) M' ∧ M'.learner = M₀.learner ∧
      corrOf (symbols B).toBase M' = corrOf (symbols B).toBase M₀ ∧
      (∀ p h, IsLive (symbols B).toBase M' p h ↔ p ∈ Live) ∧
      M₀.history.val ⊆ M'.history.val ∧
      ∀ w ∈ M'.history.val, w ∉ M₀.history.val →
        w.place ∈ Live ∧
        (∀ v : Fin 2, w.event ≠ .some ⟨.propose,[v]⟩) ∧
        ∀ u, u ≪ w → u ∈ M₀.history.val → u ∈ Vis := by
  classical
  let ps := participants.filter (fun p => decide (p ∈ Live))
  have hps : ∀ p, p ∈ ps ↔ p ∈ Live := by
    intro p
    simp only [ps,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hp => ⟨hparticipants p,hp⟩⟩
  let W := filterHist M₀.history Vis hdown
  have hW : ∀ t, t ∈ W.val ↔ t ∈ M₀.history.val ∧ t ∈ Vis := fun t => mem_filterHist
  have hseq : ∀ p, isSequential (Event := (Sig).EventType) p
      (unionHist M₀.history W).val ↔ isSequential p M₀.history.val := by
    intro p
    constructor
    · exact fun hs => isSequential_of_events_in
        (fun t ht _ => mem_unionHist.mpr (Or.inl ht)) hs
    · intro hs
      apply isSequential_of_events_in _ hs
      intro t ht _
      rcases mem_unionHist.mp ht with ht | ht
      · exact ht
      · exact ((hW t).mp ht).1
  have hbW : BackwardRules (run B M₀ Live W) (symbols B) := by
    apply backwardRules_of_cover (distinct_symbols B)
    intro t ht E _ _
    refine ⟨M₀,hb,hT,hκ.trans (model_correlation B _ _).symm,?_⟩
    rcases mem_unionHist.mp ht with ht | ht
    · exact ht
    · exact ((hW t).mp ht).1
  have heW : Env (symbols B) (run B M₀ Live W) :=
    preserve_environment B hB he hT hκ Live _ hbW (fun p hs => (hseq p).mpr hs)
  have initial : ∃ H, Good B M₀ Live Vis H := by
    refine ⟨ObservationClosure.twice W ps,
      close_good B hB M₀ Live Vis W ps hps hbW heW ?_ ?_ hseq ?_ hlive⟩
    · intro t ht hp
      exact (hW t).mpr ⟨ht,hvis t ht hp⟩
    · intro t ht _
      exact ((hW t).mp ht).2
    · intro t ht hn
      exact (hn ((hW t).mp ht).1).elim
  let pairs := ps.flatMap (fun p => (actions values B).map (fun a => (p,a)))
  obtain ⟨H,hg,hsat⟩ := FiniteSaturation.exists_saturated pairs (Good B M₀ Live Vis)
    (fun H x => Present H x.1 x.2) (fun H x => Enabled B T Live H x.1 x.2)
    initial (by
      intro H hg x _ hx _
      obtain ⟨K,hK,hsub,hpresent⟩ := grow_good B hB M₀ Live Vis ps hps hlive H hg x.1 x.2 hx
      exact ⟨K,hK,fun y hy => present_mono hsub hy,hpresent⟩)
  have hall : ∀ p a, Enabled B T Live H p a → Present H p a := by
    intro p a ha
    apply hsat (p,a) _ ha
    exact List.mem_flatMap.mpr ⟨p,(hps p).mpr ha.1,
      List.mem_map.mpr ⟨a,actions_complete values hvalues B a,rfl⟩⟩
  refine ⟨run B M₀ Live H,hg.backward,⟨hg.thyLive,forward_of_saturated B M₀ Live Vis H hg hall⟩,
    hg.environment,hT.symm,(model_correlation B _ _).trans hκ.symm,
    fun p h => model_live B _ _ (p,†,h),
    fun t ht => mem_unionHist.mpr (Or.inl ht),?_⟩
  intro w hw hold
  have hwH : w ∈ H.val := (mem_unionHist.mp hw).resolve_left hold
  refine ⟨(hg.newOnly w hwH hold).1,(hg.newOnly w hwH hold).2,?_⟩
  intro u hu huold
  exact hg.oldVisible u (H.time_subset hwH u hu) huold

end
end ModalDistribution.LowerBound.HBB4.Clock.Construction
