import ModalDistribution.LowerBound.HBB4Analysis.B0Analysis
import ModalDistribution.LowerBound.HBB4Analysis.StableSaturation
import ModalDistribution.LowerBound.FiniteHistories.HiddenObservation

/-!
# Original HBB4 completion at constant total correlation

The construction is independent of the particular quorum topology.  In
particular it applies to the two-out-of-three topology with decision budget
zero, retaining the original historical forward rules.
-/

namespace ModalDistribution.LowerBound.HBB4.ZeroBudget.CompletionConstruction

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open Stable.Construction
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

def model (T : Topology (signature V) P) (Live : Set P)
    (H : History P (signature V).EventType) : Model (signature V) P where
  history := H
  learner := T
  predInterp := fun p _ atom =>
    (atom = ⟨(symbols 0).liveSymb, []⟩ ∧ p ∈ Live) ∨
      ∃ a b, atom = ⟨(symbols 0).correlationSymb, [a,b]⟩

theorem model_correlation (T : Topology (signature V) P) (Live : Set P)
    (H : History P (signature V).EventType) :
    corrOf (symbols 0).toBase (model T Live H) = κTop := by
  funext p h a b
  exact propext ⟨fun _ => trivial, fun _ => Or.inr ⟨a,b,rfl⟩⟩

theorem model_live (T : Topology (signature V) P) (Live : Set P)
    (H : History P (signature V).EventType) (w : World P (signature V).EventType) :
    (⟪w⟫ ⊨[model T Live H] (symbols 0).live) ↔ w.place ∈ Live := by
  constructor
  · rintro (⟨_, hp⟩ | ⟨a,b,he⟩)
    · exact hp
    · have he' := congrArg Signature.AtomicPred.args he
      simp at he'
  · exact fun hp => Or.inl ⟨rfl,hp⟩

/-- Preserving final sequentiality preserves the original environment when
the correlation relation is constantly total. -/
theorem environment {M₀ : Model (signature V) P}
    (he : Env (symbols 0) M₀) (hκ : corrOf (symbols 0).toBase M₀ = κTop)
    (Live : Set P) (H : History P (signature V).EventType)
    (hseq : ∀ p, isSequential (Event := (signature V).EventType) p M₀.history.val →
      isSequential (Event := (signature V).EventType) p H.val) :
    Env (symbols 0) (model M₀.learner Live H) := by
  let M := model M₀.learner Live H
  have hc : ∀ w a b, Correlated M (symbols 0).correlationSymb w a b :=
    fun w a b => correlated_of_top (model_correlation _ _ _) w a b
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro l
    have hz : maxDepth M (Correlated M (symbols 0).correlationSymb) l = 0 := by
      apply maxDepth_eq_zero_of_constant
      intro w u
      funext a
      exact propext ⟨fun _ => hc u l a, fun _ => hc w l a⟩
    change maxDepth M (Correlated M (symbols 0).correlationSymb) l ≤ 0
    omega
  · intro w hw a b _
    let q : P := Classical.ofNonempty
    have hbase := he.1.correlationSeq (w := finalWorld M₀ q)
      (PreHistory.happensBeforeEq_refl _) (correlated_of_top hκ _ a b)
    apply (sat_diamond_pair_iff M w a b Formula.seq).mpr
    intro Q hQ R hR
    obtain ⟨p,hp,hs⟩ := (sat_diamond_pair_iff M₀ (finalWorld M₀ q) a b Formula.seq).mp
      hbase Q hQ R hR
    exact ⟨p,hp,isSequential_of_possible hw (hseq p hs)⟩
  · intro w _ a b _; exact hc w b a
  · intro w _ a b c _ _; exact hc w a c
  · intro w _ a b _ u _ _; exact hc u a b
  · intro w _ a b _ u _; exact hc u a b

def Seen (H : History P (signature V).EventType) (E : (signature V).EventType) : Prop :=
  ∃ w ∈ H.val, w.event = .some E

def Certificate (T : Topology (signature V) P) (H : History P (signature V).EventType)
    (l : V) (E : (signature V).EventType) : Prop :=
  ∃ Q ∈ (T l).quorums, ∀ p ∈ Q, ∃ w ∈ H.val, w.place = p ∧ w.event = .some E

def Enabled (T : Topology (signature V) P) (Live : Set P)
    (H : History P (signature V).EventType) (p : P) (a : Action V 0) : Prop :=
  p ∈ Live ∧ match a with
  | .echo v => Seen H ⟨.propose,[v]⟩ ∧ ∀ u, ¬ Present H p (.echo u : Action V 0)
  | .vote l v _ => Certificate T H l ⟨.echo,[v]⟩ ∨ ∃ s, Seen H ⟨.vote 0,[s,v]⟩
  | .slow l v => Certificate T H l ⟨.vote 0,[l,v]⟩
  | .fast _ v => ∀ q, isSequential (Event := (signature V).EventType) q H.val →
      ∃ w ∈ H.val, w.place = q ∧ w.event = .some ⟨.echo,[v]⟩

omit [Nonempty P] in
theorem local_enabled (T : Topology (signature V) P) (Live : Set P)
    (H : History P (signature V).EventType) (p : P) (a : Action V 0)
    (hagree : ∀ l v, (Certificate T H l ⟨.echo,[v]⟩ ∨ ∃ s, Seen H ⟨.vote 0,[s,v]⟩) →
      ∀ b u n, Seen H ⟨.vote n,[b,u]⟩ → v = u)
    (ha : Enabled T Live H p a) :
    LocalRules (symbols 0) T κTop (p,.some a.atom,H.val) := by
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
    have hn : n₀.val = 0 := by omega
    obtain ⟨_,hpre⟩ := ha
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro v he; simp [World.event, Action.atom, symbols] at he
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
      obtain ⟨rfl,rfl⟩ := he
      rcases hpre with hc | ⟨s,hs⟩
      · exact Or.inl hc
      · exact Or.inr ⟨s,0,trivial,hs⟩
    · intro l v n he
      simp [World.event, Action.atom, symbols] at he
      have hh := EventSymbol.vote.inj he.1
      omega
    · intro l v he; simp [World.event, Action.atom, symbols] at he
    · intro l v he; simp [World.event, Action.atom, symbols] at he
    · intro v u he; simp [World.event, Action.atom, symbols] at he
    · intro l b v u n he hu _ hne
      simp [World.event, Action.atom, symbols] at he
      obtain ⟨_,rfl,rfl⟩ := he
      obtain ⟨t,ht,_,hev⟩ := hu
      exact (hne (hagree l₀ v₀ hpre b u n ⟨t,ht,hev⟩).symm).elim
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

def run (M₀ : Model (signature V) P) (Live : Set P)
    (H : History P (signature V).EventType) : Model (signature V) P :=
  model M₀.learner Live (unionHist M₀.history H)

structure Good (M₀ : Model (signature V) P) (Live : Set P)
    (Vis : Set (World P (signature V).EventType))
    (H : History P (signature V).EventType) : Prop where
  backward : BackwardRules (run M₀ Live H) (symbols 0)
  environment : Env (symbols 0) (run M₀ Live H)
  thyLive : Theory.Valid (M := run M₀ Live H) (ThyLive (symbols 0).liveSymb)
  oldLive : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ H.val
  oldVisible : ∀ t ∈ H.val, t ∈ M₀.history.val → t ∈ Vis
  sequential : ∀ p, isSequential (Event := (signature V).EventType) p
      (unionHist M₀.history H).val ↔
    isSequential (Event := (signature V).EventType) p M₀.history.val
  newOnly : ∀ t ∈ H.val, t ∉ M₀.history.val → t.place ∈ Live ∧
    ∀ v : V, t.event ≠ .some ⟨.propose,[v]⟩

theorem close_good (M₀ : Model (signature V) P) (Live : Set P)
    (Vis : Set (World P (signature V).EventType)) (H : History P (signature V).EventType)
    (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (hb : BackwardRules (run M₀ Live H) (symbols 0))
    (he : Env (symbols 0) (run M₀ Live H))
    (hold : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ H.val)
    (hvis : ∀ t ∈ H.val, t ∈ M₀.history.val → t ∈ Vis)
    (hseq : ∀ p, isSequential (Event := (signature V).EventType) p
      (unionHist M₀.history H).val ↔ isSequential p M₀.history.val)
    (hnew : ∀ t ∈ H.val, t ∉ M₀.history.val → t.place ∈ Live ∧
      ∀ v : V, t.event ≠ .some ⟨.propose,[v]⟩)
    (hlive : ∀ p ∈ Live, isSequential (Event := (signature V).EventType) p M₀.history.val) :
    Good M₀ Live Vis (ObservationClosure.twice H ps) := by
  let K := ObservationClosure.twice H ps
  have hseq' : ∀ p, isSequential (Event := (signature V).EventType) p
      (unionHist M₀.history K).val ↔ isSequential p M₀.history.val :=
    fun p => (HiddenObservation.union_twice_sequential_iff
      (fun t ht hp => hold t ht ((hps t.place).mp hp))).trans (hseq p)
  refine ⟨?_, ?_, ?_, ?_, ?_, hseq', ?_⟩
  · apply backwardRules_of_cover (distinct_symbols 0)
    intro w hw E hE _
    refine ⟨run M₀ Live H,hb,rfl,rfl,?_⟩
    rcases mem_unionHist.mp hw with hw | hw
    · exact mem_unionHist.mpr (Or.inl hw)
    · exact mem_unionHist.mpr (Or.inr (ObservationClosure.twice_atom_original hw hE))
  · exact environment he (model_correlation _ _ _) Live _
      (fun p hs => (hseq' p).mpr ((hseq p).mp hs))
  · apply HiddenObservation.thyLive
      (fun t ht => mem_unionHist.mpr (Or.inr ht))
      (fun w => (model_live _ _ _ w).trans (hps w.place).symm)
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

theorem enabled_votes_agree (M₀ : Model (signature V) P) (Live : Set P)
    (H : History P (signature V).EventType)
    (hb : BackwardRules (run M₀ Live H) (symbols 0))
    (he : Env (symbols 0) (run M₀ Live H)) :
    ∀ l v, (Certificate M₀.learner H l ⟨.echo,[v]⟩ ∨ ∃ s, Seen H ⟨.vote 0,[s,v]⟩) →
      ∀ b u n, Seen H ⟨.vote n,[b,u]⟩ → v = u := by
  let M := run M₀ Live H
  have ho : ∀ l v n, Seen H ⟨.vote n,[l,v]⟩ → Occurs M ((symbols 0).vote l v n) := by
    intro l v n ⟨t,ht,hev⟩
    have htM : t ∈ M.history.val := mem_unionHist.mpr (Or.inr ht)
    exact ⟨t,htM,ofEvent_iff.mpr ⟨hev,htM⟩⟩
  intro l v hv b u n hu
  rcases hv with hc | ⟨s,hs⟩
  · apply echo_certificate_agrees_vote (distinct_symbols 0) hb he (model_correlation _ _ _)
    · intro p
      apply quorum_exists_iff.mpr
      obtain ⟨Q,hQ,hall⟩ := hc
      refine ⟨Q,hQ,fun q hq => ?_⟩
      obtain ⟨t,ht,htp,hev⟩ := hall q hq
      have htM : t ∈ M.history.val := mem_unionHist.mpr (Or.inr ht)
      exact ⟨t,htM,htp,ofEvent_iff.mpr ⟨hev,htM⟩⟩
    · exact ho b u n hu
  · exact votes_agree (distinct_symbols 0) hb he (model_correlation _ _ _)
      (ho s v 0 hs) (ho b u n hu)

theorem grow_good (M₀ : Model (signature V) P) (Live : Set P)
    (Vis : Set (World P (signature V).EventType))
    (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (hlive : ∀ p ∈ Live, isSequential (Event := (signature V).EventType) p M₀.history.val)
    (H : History P (signature V).EventType) (hg : Good M₀ Live Vis H)
    (p : P) (a : Action V 0) (ha : Enabled M₀.learner Live H p a) :
    ∃ K, Good M₀ Live Vis K ∧ H.val ⊆ K.val ∧ Present K p a := by
  let J := append H p (.some a.atom)
  let K := ObservationClosure.twice J ps
  have hsub := append_subset H p (.some a.atom)
  have hb : BackwardRules (run M₀ Live J) (symbols 0) := by
    apply backward_of_local
    intro t ht
    rw [show corrOf (symbols 0).toBase (run M₀ Live J) = κTop from model_correlation _ _ _]
    rcases mem_unionHist.mp ht with ht | ht
    · have hh := local_of_backward hg.backward (mem_unionHist.mpr (Or.inl ht))
      rw [show corrOf (symbols 0).toBase (run M₀ Live H) = κTop from model_correlation _ _ _] at hh
      exact hh
    · rcases mem_append.mp ht with rfl | ht
      · exact local_enabled _ _ H p a (enabled_votes_agree M₀ Live H hg.backward hg.environment) ha
      · have hh := local_of_backward hg.backward (mem_unionHist.mpr (Or.inr ht))
        rw [show corrOf (symbols 0).toBase (run M₀ Live H) = κTop from model_correlation _ _ _] at hh
        exact hh
  have hseq : ∀ q, isSequential (Event := (signature V).EventType) q
      (unionHist M₀.history J).val ↔ isSequential q M₀.history.val :=
    fun q => (HiddenObservation.union_append_sequential_iff
      (fun t ht hp => hg.oldLive t ht (hp ▸ ha.1))).trans (hg.sequential q)
  have he : Env (symbols 0) (run M₀ Live J) :=
    environment hg.environment (model_correlation _ _ _) Live _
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
      ∀ v : V, t.event ≠ .some ⟨.propose,[v]⟩ := by
    intro t ht htold
    rcases mem_append.mp ht with rfl | ht
    · refine ⟨ha.1,?_⟩
      intro v
      cases a <;> simp [World.event,Action.atom]
    · exact hg.newOnly t ht htold
  refine ⟨K, close_good M₀ Live Vis J ps hps hb he hold hvis hseq hnew hlive,
    fun t ht => ObservationClosure.subset_twice J ps t (hsub t ht), ?_⟩
  exact ⟨(p,.some a.atom,H.val),ObservationClosure.subset_twice J ps _ (append_mem H p _),rfl,rfl⟩

theorem forward_of_saturated (M₀ : Model (signature V) P) (Live : Set P)
    (Vis : Set (World P (signature V).EventType))
    (H : History P (signature V).EventType) (hg : Good M₀ Live Vis H)
    (hsat : ∀ p a, Enabled M₀.learner Live H p a → Present H p a) :
    ForwardRules (run M₀ Live H) (symbols 0) := by
  let M := run M₀ Live H
  have visible : ∀ t ∈ M.history.val, (⟪t⟫ ⊨[M] (symbols 0).live) → t ∈ H.val := by
    intro t ht hl
    rcases mem_unionHist.mp ht with ht | ht
    · exact hg.oldLive t ht ((model_live _ _ _ t).mp hl)
    · exact ht
  have obs : ∀ {t : World P (signature V).EventType} {E : (signature V).EventType},
      t ∈ H.val → ObservedAt M t (Formula.ofEvent E) → Seen H E := by
    intro t E ht ⟨u,hu,he⟩
    exact ⟨u,H.time_subset ht u hu,(ofEvent_iff.mp he).1⟩
  have cert : ∀ {t : World P (signature V).EventType} {l : V} {E : (signature V).EventType},
      t ∈ H.val → (⟪t⟫ ⊨[M] □ᶠ↓[[l]] (Formula.ofEvent E)) →
      Certificate M₀.learner H l E := by
    intro t l E ht hc
    obtain ⟨Q,hQ,hall⟩ := quorum_exists_iff.mp hc
    refine ⟨Q,hQ,fun q hq => ?_⟩
    obtain ⟨u,hu,hup,he⟩ := hall q hq
    exact ⟨u,H.time_subset ht u hu,hup,(ofEvent_iff.mp he).1⟩
  have perform : ∀ p (a : Action V 0), Present H p a → OccursAt M p (Formula.ofEvent a.atom) := by
    intro p a ⟨t,ht,htp,he⟩
    have htM : t ∈ M.history.val := mem_unionHist.mpr (Or.inr ht)
    exact ⟨t,htM,htp,ofEvent_iff.mpr ⟨he,htM⟩⟩
  constructor
  · intro w _ v htrig
    obtain ⟨t,ht,htp,hs⟩ := (Sat.sometime M w _).mp htrig
    obtain ⟨hl,ho⟩ := (Sat.and ..).mp hs
    by_cases hex : ∃ u, Present H t.place (.echo u : Action V 0)
    · obtain ⟨u,hu⟩ := hex
      refine ⟨u,(Sat.sometime ..).mpr ?_⟩
      exact htp ▸ perform t.place (.echo u) hu
    · have hel : Enabled M₀.learner Live H t.place (.echo v) :=
        ⟨(model_live _ _ _ t).mp hl,obs (visible t ht hl) (observedAt_iff.mpr ho),
          fun u hu => hex ⟨u,hu⟩⟩
      refine ⟨v,(Sat.sometime ..).mpr ?_⟩
      exact htp ▸ perform t.place (.echo v) (hsat _ _ hel)
  · intro t ht l v hl _ hc
    apply (Sat.sometime ..).mpr
    exact perform t.place (.vote l v 0)
      (hsat _ _ ⟨(model_live _ _ _ t).mp hl,Or.inl (cert (visible t ht hl) hc)⟩)
  · intro t ht l s v hl _ _ ho
    apply (Sat.sometime ..).mpr
    exact perform t.place (.vote l v 0)
      (hsat _ _ ⟨(model_live _ _ _ t).mp hl,Or.inr ⟨s,
        obs (visible t ht hl) (observedAt_iff.mpr ho)⟩⟩)
  · intro t ht l v n hn
    change n < 0 at hn
    omega
  · intro w _ l v htrig
    obtain ⟨t,ht,htp,hs⟩ := (Sat.sometime M w _).mp htrig
    obtain ⟨hl,hc⟩ := (Sat.and ..).mp hs
    apply (Sat.sometime ..).mpr
    exact htp ▸ perform t.place (.slow l v)
      (hsat _ _ ⟨(model_live _ _ _ t).mp hl,cert (visible t ht hl) hc⟩)
  · intro w _ l v htrig
    obtain ⟨t,ht,htp,hs⟩ := (Sat.sometime M w _).mp htrig
    obtain ⟨hl,hc⟩ := (Sat.and ..).mp hs
    have htH := visible t ht hl
    have hseq : ∀ q, isSequential (Event := (signature V).EventType) q H.val →
        ∃ u ∈ H.val, u.place = q ∧ u.event = .some ⟨.echo,[v]⟩ := by
      intro q hq
      obtain ⟨u,hu,hup,he⟩ := (sequentialEchoes_iff.mp hc) q
        (Params.isSequential_mono (H.time_subset htH) hq)
      exact ⟨u,H.time_subset htH u hu,hup,(ofEvent_iff.mp he).1⟩
    apply (Sat.sometime ..).mpr
    exact htp ▸ perform t.place (.fast l v)
      (hsat _ _ ⟨(model_live _ _ _ t).mp hl,hseq⟩)

/-- Every finite prefix with constant total correlation has an original-rule
fair completion, retaining any prescribed downward-closed visible part. -/
theorem hiding_extension
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values)
    (M₀ : Model (signature V) P) (hb : BackwardRules M₀ (symbols 0))
    (he : Env (symbols 0) M₀) (hκ : corrOf (symbols 0).toBase M₀ = κTop)
    (Live : Set P) (Vis : Set (World P (signature V).EventType))
    (hlive : ∀ p ∈ Live, isSequential (Event := (signature V).EventType) p M₀.history.val)
    (hdown : ∀ t ∈ M₀.history.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hvis : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ Vis) :
    ∃ M' : Model (signature V) P, BackwardRules M' (symbols 0) ∧
      Fair (symbols 0) M' ∧ Env (symbols 0) M' ∧ M'.learner = M₀.learner ∧
      corrOf (symbols 0).toBase M' = corrOf (symbols 0).toBase M₀ ∧
      (∀ p h, IsLive (symbols 0).toBase M' p h ↔ p ∈ Live) ∧
      M₀.history.val ⊆ M'.history.val ∧
      ∀ w ∈ M'.history.val, w ∉ M₀.history.val →
        w.place ∈ Live ∧
        (∀ v : V, w.event ≠ .some ⟨.propose,[v]⟩) ∧
        ∀ u, u ≪ w → u ∈ M₀.history.val → u ∈ Vis := by
  classical
  let ps := participants.filter (fun p => decide (p ∈ Live))
  have hps : ∀ p, p ∈ ps ↔ p ∈ Live := by
    intro p
    simp only [ps,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hp => ⟨hparticipants p,hp⟩⟩
  let W := filterHist M₀.history Vis hdown
  have hW : ∀ t, t ∈ W.val ↔ t ∈ M₀.history.val ∧ t ∈ Vis := fun t => mem_filterHist
  have hseq : ∀ p, isSequential (Event := (signature V).EventType) p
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
  have hbW : BackwardRules (run M₀ Live W) (symbols 0) := by
    apply backwardRules_of_cover (distinct_symbols 0)
    intro t ht E _ _
    refine ⟨M₀,hb,rfl,hκ.trans (model_correlation _ _ _).symm,?_⟩
    rcases mem_unionHist.mp ht with ht | ht
    · exact ht
    · exact ((hW t).mp ht).1
  have heW : Env (symbols 0) (run M₀ Live W) :=
    environment he hκ Live _ (fun p hs => (hseq p).mpr hs)
  have initial : ∃ H, Good M₀ Live Vis H := by
    refine ⟨ObservationClosure.twice W ps,
      close_good M₀ Live Vis W ps hps hbW heW ?_ ?_ hseq ?_ hlive⟩
    · intro t ht hp
      exact (hW t).mpr ⟨ht,hvis t ht hp⟩
    · intro t ht _
      exact ((hW t).mp ht).2
    · intro t ht hn
      exact (hn ((hW t).mp ht).1).elim
  let pairs := ps.flatMap (fun p => (actions values 0).map (fun a => (p,a)))
  obtain ⟨H,hg,hsat⟩ := FiniteSaturation.exists_saturated pairs (Good M₀ Live Vis)
    (fun H x => Present H x.1 x.2) (fun H x => Enabled M₀.learner Live H x.1 x.2)
    initial (by
      intro H hg x _ hx _
      obtain ⟨K,hK,hsub,hpresent⟩ := grow_good M₀ Live Vis ps hps hlive H hg x.1 x.2 hx
      exact ⟨K,hK,fun y hy => present_mono hsub hy,hpresent⟩)
  have hall : ∀ p a, Enabled M₀.learner Live H p a → Present H p a := by
    intro p a ha
    apply hsat (p,a) _ ha
    exact List.mem_flatMap.mpr ⟨p,(hps p).mpr ha.1,
      List.mem_map.mpr ⟨a,actions_complete values hvalues 0 a,rfl⟩⟩
  refine ⟨run M₀ Live H,hg.backward,⟨hg.thyLive,forward_of_saturated M₀ Live Vis H hg hall⟩,
    hg.environment,rfl,(model_correlation _ _ _).trans hκ.symm,
    fun p h => model_live _ _ _ (p,†,h),
    fun t ht => mem_unionHist.mpr (Or.inl ht),?_⟩
  intro w hw hold
  have hwH : w ∈ H.val := (mem_unionHist.mp hw).resolve_left hold
  refine ⟨(hg.newOnly w hwH hold).1,(hg.newOnly w hwH hold).2,?_⟩
  intro u hu huold
  exact hg.oldVisible u (H.time_subset hwH u hu) huold

end ModalDistribution.LowerBound.HBB4.ZeroBudget.CompletionConstruction

namespace ModalDistribution.LowerBound.HBB4.ZeroBudget

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

/-- Original-rule fair completion on every finite topology with constant total
correlation and zero decision budget. -/
theorem completion (T : Topology (signature V) P)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    Completion (symbols 0) T κTop := by
  intro M hb he _ hκ Live hlive
  obtain ⟨M',hb',hf',he',hT',hκ',hlive',hsub,hnew⟩ :=
    CompletionConstruction.hiding_extension participants hparticipants values hvalues
      M hb he hκ Live Set.univ hlive (by intros; trivial) (by intros; trivial)
  exact ⟨M',hb',hf',he',hT',hκ',hlive',hsub,
    fun w hw hn => ⟨(hnew w hw hn).1,(hnew w hw hn).2.1⟩⟩

/-- A concrete original HBB4 `Protocol`; its completion is proved, rather than
assumed. -/
def protocol (T : Topology (signature V) P)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    Protocol (signature V) P (symbols 0).toBase :=
  hbb4Protocol (symbols 0) (Stable.Construction.distinct_symbols 0) T κTop
    (completion T participants hparticipants values hvalues)

theorem protocol_correct (T : Topology (signature V) P)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    (protocol T participants hparticipants values hvalues).Correct :=
  hbb4Protocol_correct (symbols 0) (Stable.Construction.distinct_symbols 0) T κTop
    (completion T participants hparticipants values hvalues)

theorem protocol_hiding (T : Topology (signature V) P)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    (protocol T participants hparticipants values hvalues).HidingCompletion := by
  intro M hb he Live Vis hlive hdown hvis
  obtain ⟨M',hb',hf',he',hT',hκ',hlive',hsub,hnew⟩ :=
    CompletionConstruction.hiding_extension participants hparticipants values hvalues
      M hb he.1 he.2.2 Live Vis hlive hdown hvis
  refine ⟨M',hb',hf',⟨he',hT'.trans he.2.1,hκ'.trans he.2.2⟩,
    hT',hκ',hlive',hsub,?_⟩
  intro w hw hn
  exact ⟨(hnew w hw hn).1,(hnew w hw hn).2.2⟩

/-- The three distinct acceptors used in the zero-budget example. -/
def tri : Tri (Fin 3) := ⟨0,1,2,by decide,by decide⟩

/-- Original budget-zero HBB4 on the three-acceptor topology, with two values. -/
def triProtocol : Protocol (signature (Fin 2)) (Fin 3) (symbols 0).toBase :=
  protocol (fun _ => tri.sys) (List.finRange 3)
    (fun p => List.mem_ofFn.mpr ⟨p,rfl⟩)
    (List.finRange 2) (fun v => List.mem_ofFn.mpr ⟨v,rfl⟩)

theorem triProtocol_correct : triProtocol.Correct :=
  protocol_correct _ _ _ _ _

theorem triProtocol_hiding : triProtocol.HidingCompletion :=
  protocol_hiding _ _ _ _ _

/-- info: 'ModalDistribution.LowerBound.HBB4.ZeroBudget.protocol_correct' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms protocol_correct

/-- info: 'ModalDistribution.LowerBound.HBB4.ZeroBudget.protocol_hiding' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms protocol_hiding

end ModalDistribution.LowerBound.HBB4.ZeroBudget
