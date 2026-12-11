import ModalDistribution.LowerBound.HBB4Analysis.LocalCompletion
import ModalDistribution.LowerBound.Clocks.EchoProtocol

/-!
# Hiding completion for the last-tuple obligations

`Protocol.HidingCompletion` (`OneRound.lean`) strengthens fair completion: the
adversary also names a downward-closed set of *visible* events, containing every
event of the participants that are to be live, and the new events observe no
other event of the given execution. This file proves it for the rules of
`LocalFairness.lean`, for finitely many participants and finitely many learners
(the set `Λ` of values for which votes and deliveries are owed), on every
topology `T` and correlation `κ` satisfying two conditions:

* `EnvStable`: the environment rules survive any extension that respects the
  backward rules and exposes no further participant. The only way to leave the
  environment is a new equivocation.
* `TickInvariant`: a layer of null observations does not change who is
  correlated.

Neither mentions the protocol's forward rules. Both hold on every fuse topology
(`fuse_envStable`, `fuse_tickInvariant`), so `Local.finiteProtocol` has hiding
completion (`finiteProtocol_hidingCompletion`), and whenever all learners are
always correlated (`top_envStable`).

The values that may be proposed are not assumed finite. Only values proposed in
the given execution can be echoed, voted on or delivered, and the extension adds
no proposal, so the actions that can ever be owed are finitely many
(`enabled_bounded`). `fuse_protocol` and `top_protocol` package the result: a
protocol, correct for the learners in `Λ`, with hiding completion.

The first condition cannot be dropped: on the threshold-clock correlation of
`HidingClock.lean` a delivery below the threshold lets the adversary make the
environment rules fail, and `HidingClockExclusion.Finite.delivery_depth` shows
that no protocol with hiding completion delivers below the threshold there.

The construction follows `ClockHBB4Completion.lean`. The visible history is
saturated: while some live participant is obliged, by what is visible, to act,
its action is appended above the whole visible history, followed by two layers
of null observations. The obligations are those of the last tuple, so an
obligation that a later visible vote has overtaken never has to be met.
-/

namespace ModalDistribution.LowerBound.HBB4.Local.Hiding

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open Stable.Construction
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

section Construction

variable (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : Nat)

/-- The model with history `H`, topology `T`, correlation `κ` and live set `Live`. -/
def model (Live : Set P) (H : History P (signature V).EventType) : Model (signature V) P :=
  PaddedEcho.run T κ Live H

theorem model_correlation (Live : Set P) (H : History P (signature V).EventType) :
    corrOf (symbols B).toBase (model T κ Live H) = κ := PaddedEcho.run_corr T κ Live H

theorem model_live (Live : Set P) (H : History P (signature V).EventType)
    (w : World P (signature V).EventType) :
    (⟪w⟫ ⊨[model T κ Live H] (symbols B).live) ↔ w.place ∈ Live :=
  PaddedEcho.run_live T κ Live H w

/-- The environment rules survive every extension that respects the backward
rules and in which no further participant is exposed. -/
def EnvStable : Prop :=
  ∀ M : Model (signature V) P, Env (symbols B) M → M.learner = T →
    corrOf (symbols B).toBase M = κ →
    ∀ (Live : Set P) (H : History P (signature V).EventType),
      BackwardRules (model T κ Live H) (symbols B) →
      (∀ p, isSequential (Event := (signature V).EventType) p M.history.val →
        isSequential (Event := (signature V).EventType) p H.val) →
      Env (symbols B) (model T κ Live H)

/-- A layer of null observations does not change who is correlated. -/
def TickInvariant : Prop :=
  ∀ (q : P) (H : History P (signature V).EventType) (ps : List P),
    κ q (ObservationClosure.layer H ps).val = κ q H.val

def Seen (H : History P (signature V).EventType) (E : (signature V).EventType) : Prop :=
  ∃ w ∈ H.val, w.event = .some E

def Certificate (H : History P (signature V).EventType) (l : V)
    (E : (signature V).EventType) : Prop :=
  ∃ Q ∈ (T l).quorums, ∀ p ∈ Q, ∃ w ∈ H.val, w.place = p ∧ w.event = .some E

/-- `UoO(l, v)` for participant `p` over the visible history `H`, with the
correlations oriented as in `VoteNE`. -/
def UoOIn (H : History P (signature V).EventType) (p : P) (l v : V) : Prop :=
  ∀ b u n, κ p H.val l b → u ≠ v → Seen H ⟨.vote n, [b, u]⟩ →
    ∃ c m, n < m ∧ κ p H.val l c ∧ Seen H ⟨.vote m, [c, v]⟩

/-- What a live participant is obliged to do by the visible history `H`. Votes
and deliveries are owed only for the learners in `Λ`. -/
def Enabled (Λ : Set V) (Live : Set P) (H : History P (signature V).EventType) (p : P)
    (a : Action V B) : Prop :=
  p ∈ Live ∧ match a with
  | .echo v => Seen H ⟨.propose, [v]⟩ ∧ ∀ u, ¬ Present H p (.echo u : Action V B)
  | .vote l v n => l ∈ Λ ∧ UoOIn κ H p l v ∧
      if n.val = 0 then
        Certificate T H l ⟨.echo, [v]⟩ ∨ ∃ s, κ p H.val l s ∧ Seen H ⟨.vote B, [s, v]⟩
      else Certificate T H l ⟨.vote (n.val - 1), [l, v]⟩
  | .slow l v => l ∈ Λ ∧ Certificate T H l ⟨.vote B, [l, v]⟩
  | .fast l v => l ∈ Λ ∧ ∀ q, isSequential (Event := (signature V).EventType) q H.val →
      ∃ w ∈ H.val, w.place = q ∧ w.event = .some ⟨.echo, [v]⟩

/-- The full model: the given history together with the visible extension `H`. -/
def run (M₀ : Model (signature V) P) (Live : Set P)
    (H : History P (signature V).EventType) : Model (signature V) P :=
  model T κ Live (unionHist M₀.history H)

/-- Visible extensions considered by the saturation argument. -/
structure Good (M₀ : Model (signature V) P) (Live : Set P)
    (Vis : Set (World P (signature V).EventType)) (ps : List P)
    (H : History P (signature V).EventType) : Prop where
  backward : BackwardRules (run T κ M₀ Live H) (symbols B)
  environment : Env (symbols B) (run T κ M₀ Live H)
  thyLive : Theory.Valid (M := run T κ M₀ Live H) (ThyLive (symbols B).liveSymb)
  oldLive : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ H.val
  oldVisible : ∀ t ∈ H.val, t ∈ M₀.history.val → t ∈ Vis
  sequential : ∀ p, isSequential (Event := (signature V).EventType) p
      (unionHist M₀.history H).val ↔
    isSequential (Event := (signature V).EventType) p M₀.history.val
  newOnly : ∀ t ∈ H.val, t ∉ M₀.history.val → t.place ∈ Live ∧
    ∀ v : V, t.event ≠ .some ⟨.propose, [v]⟩
  closed : ∃ J, H = ObservationClosure.twice J ps

omit [Nonempty P] in
/-- An obliged action satisfies every backward rule above the visible history. -/
theorem local_enabled (Λ : Set V) (Live : Set P) (H : History P (signature V).EventType)
    (p : P) (a : Action V B) (ha : Enabled T κ B Λ Live H p a) :
    LocalRules (symbols B) T κ (p, .some a.atom, H.val) := by
  cases a with
  | echo v₀ =>
    obtain ⟨_, hv, hnone⟩ := ha
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    obtain ⟨_, _, huoo, hpre⟩ := ha
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v he; simp [World.event, Action.atom, symbols] at he
    · intro l v hE
      simp [World.event, Action.atom, symbols] at hE
      have hn : n₀.val = 0 := EventSymbol.vote.inj hE.1
      obtain ⟨_, rfl, rfl⟩ := hE
      rw [ite_eq_left hn] at hpre
      rcases hpre with hc | ⟨s, hs, t, ht, hEt⟩
      · exact Or.inl hc
      · exact Or.inr ⟨s, B, hs, t, ht, hEt⟩
    · intro l v n hE
      simp [World.event, Action.atom, symbols] at hE
      have hn : n₀.val = n + 1 := EventSymbol.vote.inj hE.1
      obtain ⟨_, rfl, rfl⟩ := hE
      rw [ite_eq_right (by omega : n₀.val ≠ 0), hn, Nat.add_sub_cancel] at hpre; exact hpre
    · intro l v he; simp [World.event, Action.atom, symbols] at he
    · intro l v he; simp [World.event, Action.atom, symbols] at he
    · intro v u he; simp [World.event, Action.atom, symbols] at he
    · intro l b v u n hE hu hc hne
      simp [World.event, Action.atom, symbols] at hE
      have hn : n₀.val = n := EventSymbol.vote.inj hE.1
      obtain ⟨_, rfl, rfl⟩ := hE
      obtain ⟨t, ht, _, hEt⟩ := hu
      obtain ⟨c, m, hm, hlc, hseen⟩ := huoo b u n hc hne ⟨t, ht, hEt⟩
      exact ⟨c, m, hm, hlc, hseen⟩
  | slow l₀ v₀ =>
    obtain ⟨_, _, hc⟩ := ha
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v he; simp [World.event, Action.atom, symbols] at he
    · intro l v he; simp [World.event, Action.atom, symbols] at he
    · intro l v n he; simp [World.event, Action.atom, symbols] at he
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hc
    · intro l v he; simp [World.event, Action.atom, symbols] at he
    · intro v u he; simp [World.event, Action.atom, symbols] at he
    · intro l b v u n he; simp [World.event, Action.atom, symbols] at he
  | fast l₀ v₀ =>
    obtain ⟨_, _, hc⟩ := ha
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v he; simp [World.event, Action.atom, symbols] at he
    · intro l v he; simp [World.event, Action.atom, symbols] at he
    · intro l v n he; simp [World.event, Action.atom, symbols] at he
    · intro l v he; simp [World.event, Action.atom, symbols] at he
    · intro l v he
      simp [World.event, Action.atom, symbols] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hc
    · intro v u he; simp [World.event, Action.atom, symbols] at he
    · intro l b v u n he; simp [World.event, Action.atom, symbols] at he

variable {T κ B} {Λ : Set V}

/-- Closing a valid visible extension under two layers of null observations. -/
theorem close_good (hstable : EnvStable T κ B) (M₀ : Model (signature V) P) (Live : Set P)
    (Vis : Set (World P (signature V).EventType)) (H : History P (signature V).EventType)
    (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (hb : BackwardRules (run T κ M₀ Live H) (symbols B))
    (he : Env (symbols B) (run T κ M₀ Live H))
    (hold : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ H.val)
    (hvis : ∀ t ∈ H.val, t ∈ M₀.history.val → t ∈ Vis)
    (hseq : ∀ p, isSequential (Event := (signature V).EventType) p
      (unionHist M₀.history H).val ↔
      isSequential (Event := (signature V).EventType) p M₀.history.val)
    (hnew : ∀ t ∈ H.val, t ∉ M₀.history.val → t.place ∈ Live ∧
      ∀ v : V, t.event ≠ .some ⟨.propose, [v]⟩)
    (hlive : ∀ p ∈ Live, isSequential (Event := (signature V).EventType) p M₀.history.val) :
    Good T κ B M₀ Live Vis ps (ObservationClosure.twice H ps) := by
  let K := ObservationClosure.twice H ps
  have hseq' : ∀ p, isSequential (Event := (signature V).EventType) p
      (unionHist M₀.history K).val ↔
      isSequential (Event := (signature V).EventType) p M₀.history.val :=
    fun p => (HiddenObservation.union_twice_sequential_iff
      (fun t ht hp => hold t ht ((hps t.place).mp hp))).trans (hseq p)
  have hbK : BackwardRules (run T κ M₀ Live K) (symbols B) := by
    apply backwardRules_of_cover (distinct_symbols B)
    intro w hw E hE _
    refine ⟨run T κ M₀ Live H, hb, rfl, rfl, ?_⟩
    rcases mem_unionHist.mp hw with hw | hw
    · exact mem_unionHist.mpr (Or.inl hw)
    · exact mem_unionHist.mpr (Or.inr (ObservationClosure.twice_atom_original hw hE))
  refine ⟨hbK, ?_, ?_, ?_, ?_, hseq', ?_, ⟨H, rfl⟩⟩
  · exact hstable _ he rfl (model_correlation T κ B _ _) Live _ hbK
      (fun p hs => (hseq' p).mpr ((hseq p).mp hs))
  · apply HiddenObservation.thyLive
      (fun t ht => mem_unionHist.mpr (Or.inr ht))
      (fun w => (model_live T κ B _ _ w).trans (hps w.place).symm)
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
    · obtain ⟨hp, _⟩ := ObservationClosure.twice_new ht htH
      exact (htH (hold t htold ((hps t.place).mp hp))).elim
  · intro t ht htold
    by_cases htH : t ∈ H.val
    · exact hnew t htH htold
    · obtain ⟨hp, he⟩ := ObservationClosure.twice_new ht htH
      exact ⟨(hps t.place).mp hp, fun v hh => by rw [he] at hh; cases hh⟩

/-- Appending an obliged action above the visible history and closing again. -/
theorem grow_good (hstable : EnvStable T κ B) (M₀ : Model (signature V) P) (Live : Set P)
    (Vis : Set (World P (signature V).EventType))
    (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (hlive : ∀ p ∈ Live, isSequential (Event := (signature V).EventType) p M₀.history.val)
    (H : History P (signature V).EventType) (hg : Good T κ B M₀ Live Vis ps H)
    (p : P) (a : Action V B) (ha : Enabled T κ B Λ Live H p a) :
    ∃ K, Good T κ B M₀ Live Vis ps K ∧ H.val ⊆ K.val ∧ Present K p a := by
  let J := append H p (.some a.atom)
  let K := ObservationClosure.twice J ps
  have hsub := append_subset H p (.some a.atom)
  have hb : BackwardRules (run T κ M₀ Live J) (symbols B) := by
    apply backward_of_local
    intro t ht
    rw [show corrOf (symbols B).toBase (run T κ M₀ Live J) = κ from model_correlation T κ B _ _]
    rcases mem_unionHist.mp ht with ht | ht
    · have hh := local_of_backward hg.backward (mem_unionHist.mpr (Or.inl ht))
      rw [show corrOf (symbols B).toBase (run T κ M₀ Live H) = κ from
        model_correlation T κ B _ _] at hh
      exact hh
    · rcases mem_append.mp ht with rfl | ht
      · exact local_enabled T κ B Λ Live H p a ha
      · have hh := local_of_backward hg.backward (mem_unionHist.mpr (Or.inr ht))
        rw [show corrOf (symbols B).toBase (run T κ M₀ Live H) = κ from
          model_correlation T κ B _ _] at hh
        exact hh
  have hseq : ∀ q, isSequential (Event := (signature V).EventType) q
      (unionHist M₀.history J).val ↔
      isSequential (Event := (signature V).EventType) q M₀.history.val :=
    fun q => (HiddenObservation.union_append_sequential_iff
      (fun t ht hp => hg.oldLive t ht (hp ▸ ha.1))).trans (hg.sequential q)
  have he : Env (symbols B) (run T κ M₀ Live J) :=
    hstable _ hg.environment rfl (model_correlation T κ B _ _) Live _ hb
      (fun q hs => (hseq q).mpr ((hg.sequential q).mp hs))
  have hold : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ J.val :=
    fun t ht hp => hsub t (hg.oldLive t ht hp)
  have hvis : ∀ t ∈ J.val, t ∈ M₀.history.val → t ∈ Vis := by
    intro t ht htold
    rcases mem_append.mp ht with rfl | ht
    · have hh := hg.oldLive (p, .some a.atom, H.val) htold ha.1
      exact False.elim (PreHistory.accessible_irrefl _ hh)
    · exact hg.oldVisible t ht htold
  have hnew : ∀ t ∈ J.val, t ∉ M₀.history.val → t.place ∈ Live ∧
      ∀ v : V, t.event ≠ .some ⟨.propose, [v]⟩ := by
    intro t ht htold
    rcases mem_append.mp ht with rfl | ht
    · refine ⟨ha.1, ?_⟩
      intro v
      cases a <;> simp [World.event, Action.atom]
    · exact hg.newOnly t ht htold
  refine ⟨K, close_good hstable M₀ Live Vis J ps hps hb he hold hvis hseq hnew hlive,
    fun t ht => ObservationClosure.subset_twice J ps t (hsub t ht), ?_⟩
  exact ⟨(p, .some a.atom, H.val), ObservationClosure.subset_twice J ps _ (append_mem H p _),
    rfl, rfl⟩

/-- A saturated visible extension satisfies the forward rules judged at the last
tuple. The last tuple of a live participant is its second null observation,
which has every visible labelled event in its past. -/
theorem forward_of_saturated (htick : TickInvariant κ) (M₀ : Model (signature V) P)
    (Live : Set P) (Vis : Set (World P (signature V).EventType))
    (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (H : History P (signature V).EventType) (hg : Good T κ B M₀ Live Vis ps H)
    (hsat : ∀ p a, Enabled T κ B Λ Live H p a → Present H p a) :
    Local.ForwardRules (run T κ M₀ Live H) (symbols B) Λ := by
  obtain ⟨J, hJ⟩ := hg.closed
  subst hJ
  let L := ObservationClosure.layer J ps
  let H := ObservationClosure.twice J ps
  let M := run T κ M₀ Live H
  have visible : ∀ t ∈ M.history.val, (⟪t⟫ ⊨[M] (symbols B).live) → t ∈ H.val := by
    intro t ht hl
    rcases mem_unionHist.mp ht with ht | ht
    · exact hg.oldLive t ht ((model_live T κ B _ _ t).mp hl)
    · exact ht
  have obs : ∀ {t : World P (signature V).EventType} {E : (signature V).EventType},
      t ∈ H.val → ObservedAt M t (Formula.ofEvent E) → Seen H E := by
    intro t E ht ⟨u, hu, he⟩
    exact ⟨u, H.time_subset ht u hu, (ofEvent_iff.mp he).1⟩
  have cert : ∀ {t : World P (signature V).EventType} {l : V} {E : (signature V).EventType},
      t ∈ H.val → (⟪t⟫ ⊨[M] □ᶠ↓[[l]] (Formula.ofEvent E)) → Certificate T H l E := by
    intro t l E ht hc
    obtain ⟨Q, hQ, hall⟩ := quorum_exists_iff.mp hc
    refine ⟨Q, hQ, fun q hq => ?_⟩
    obtain ⟨u, hu, hup, he⟩ := hall q hq
    exact ⟨u, H.time_subset ht u hu, hup, (ofEvent_iff.mp he).1⟩
  have perform : ∀ p (a : Action V B), Present H p a →
      OccursAt M p (Formula.ofEvent a.atom) := by
    intro p a ⟨t, ht, htp, he⟩
    have htM : t ∈ M.history.val := mem_unionHist.mpr (Or.inr ht)
    exact ⟨t, htM, htp, ofEvent_iff.mpr ⟨he, htM⟩⟩
  -- the last tuple of a live participant
  have tickH : ∀ p, p ∈ Live → ObservationClosure.tick L p ∈ H.val :=
    fun p hp => ObservationClosure.tick_mem ((hps p).mpr hp)
  have last : ∀ t, Local.Terminal M t → (⟪t⟫ ⊨[M] (symbols B).live) →
      ∃ p, p ∈ Live ∧ t = ObservationClosure.tick L p := by
    intro t ht hl
    have hp : t.place ∈ Live := (model_live T κ B _ _ t).mp hl
    refine ⟨t.place, hp, ?_⟩
    have htH := visible t ht.1 hl
    rcases ht.2 _ (mem_unionHist.mpr (Or.inr (tickH t.place hp))) rfl with hlt | heq
    · rcases ObservationClosure.mem_layer.mp htH with ⟨q, _, rfl⟩ | htL
      · rfl
      · exact (PreHistory.accessible_irrefl _ (L.time_subset htL _ hlt)).elim
    · exact heq.symm
  have seen : ∀ (p : P) {E : (signature V).EventType}, Seen H E →
      ObservedAt M (ObservationClosure.tick L p) (Formula.ofEvent E) := by
    intro p E ⟨w, hw, he⟩
    have hwJ : w ∈ J.val := ObservationClosure.twice_atom_original hw he
    exact ⟨w, ObservationClosure.subset_layer J ps w hwJ,
      ofEvent_iff.mpr ⟨he, mem_unionHist.mpr (Or.inr hw)⟩⟩
  have corr : ∀ (p : P) (a b : V),
      Correlated M (symbols B).correlationSymb (ObservationClosure.tick L p) a b ↔
        κ p H.val a b := by
    intro p a b
    change corrOf (symbols B).toBase M p L.val a b ↔ κ p (ObservationClosure.layer L ps).val a b
    rw [show corrOf (symbols B).toBase M = κ from model_correlation T κ B _ _, htick p L ps]
  have uoo : ∀ (p : P), p ∈ Live → ∀ {l v : V},
      UncontestedOrOutranked M (symbols B) (ObservationClosure.tick L p) l v →
      UoOIn κ H p l v := by
    intro p hp l v hu b u n hκ hne hseen
    have hkM : ObservationClosure.tick L p ∈ M.history.val :=
      mem_unionHist.mpr (Or.inr (tickH p hp))
    have hsymm : ∀ {a b : V},
        Correlated M (symbols B).correlationSymb (ObservationClosure.tick L p) a b →
        Correlated M (symbols B).correlationSymb (ObservationClosure.tick L p) b a :=
      fun h => hg.environment.1.correlationSymm (M.time_le_of_mem hkM) h
    obtain ⟨c, m, hm, hcl, hobs⟩ :=
      hu b u n (hsymm ((corr p l b).mpr hκ)) hne (seen p hseen)
    exact ⟨c, m, hm, (corr p l c).mp (hsymm hcl), obs (tickH p hp) hobs⟩
  constructor
  · intro w _ v htrig
    obtain ⟨t, ht, htp, hs⟩ := (Sat.sometime M w _).mp htrig
    obtain ⟨hl, ho⟩ := (Sat.and ..).mp hs
    by_cases hex : ∃ u, Present H t.place (.echo u : Action V B)
    · obtain ⟨u, hu⟩ := hex
      refine ⟨u, (Sat.sometime ..).mpr ?_⟩
      exact htp ▸ perform t.place (.echo u) hu
    · have hel : Enabled T κ B Λ Live H t.place (.echo v) :=
        ⟨(model_live T κ B _ _ t).mp hl, obs (visible t ht hl) (observedAt_iff.mpr ho),
          fun u hu => hex ⟨u, hu⟩⟩
      refine ⟨v, (Sat.sometime ..).mpr ?_⟩
      exact htp ▸ perform t.place (.echo v) (hsat _ _ hel)
  · intro t ht l v hΛ hl hu hc
    obtain ⟨p, hp, rfl⟩ := last t ht hl
    have h0 : ((0 : Fin (B + 1)) : Nat) = 0 := rfl
    apply (Sat.sometime ..).mpr
    exact perform p (.vote l v 0)
      (hsat _ _ ⟨hp, hΛ, uoo p hp hu, by
        rw [ite_eq_left h0]; exact Or.inl (cert (tickH p hp) hc)⟩)
  · intro t ht l s v hΛ hl hu hcorr ho
    obtain ⟨p, hp, rfl⟩ := last t ht hl
    have h0 : ((0 : Fin (B + 1)) : Nat) = 0 := rfl
    have hsv : Seen H ⟨.vote B, [s, v]⟩ := obs (tickH p hp) (observedAt_iff.mpr ho)
    apply (Sat.sometime ..).mpr
    exact perform p (.vote l v 0)
      (hsat _ _ ⟨hp, hΛ, uoo p hp hu, by
        rw [ite_eq_left h0]; exact Or.inr ⟨s, (corr p l s).mp hcorr, hsv⟩⟩)
  · intro t ht l v n hΛ hn hl hu hc
    obtain ⟨p, hp, rfl⟩ := last t ht hl
    have hnB : n < B := hn
    let index : Fin (B + 1) := ⟨n + 1, by omega⟩
    apply (Sat.sometime ..).mpr
    exact perform p (.vote l v index)
      (hsat _ _ ⟨hp, hΛ, uoo p hp hu, by
        change (if n + 1 = 0 then _ else _)
        rw [ite_eq_right (by omega), Nat.add_sub_cancel]
        exact cert (tickH p hp) hc⟩)
  · intro w _ l v hΛ htrig
    obtain ⟨t, ht, htp, hs⟩ := (Sat.sometime M w _).mp htrig
    obtain ⟨hl, hc⟩ := (Sat.and ..).mp hs
    apply (Sat.sometime ..).mpr
    exact htp ▸ perform t.place (.slow l v)
      (hsat _ _ ⟨(model_live T κ B _ _ t).mp hl, hΛ, cert (visible t ht hl) hc⟩)
  · intro w _ l v hΛ htrig
    obtain ⟨t, ht, htp, hs⟩ := (Sat.sometime M w _).mp htrig
    obtain ⟨hl, hc⟩ := (Sat.and ..).mp hs
    have htH := visible t ht hl
    have hseq : ∀ q, isSequential (Event := (signature V).EventType) q H.val →
        ∃ u ∈ H.val, u.place = q ∧ u.event = .some ⟨.echo, [v]⟩ := by
      intro q hq
      obtain ⟨u, hu, hup, he⟩ := (sequentialEchoes_iff.mp hc) q
        (Params.isSequential_mono (H.time_subset htH) hq)
      exact ⟨u, H.time_subset htH u hu, hup, (ofEvent_iff.mp he).1⟩
    apply (Sat.sometime ..).mpr
    exact htp ▸ perform t.place (.fast l v)
      (hsat _ _ ⟨(model_live T κ B _ _ t).mp hl, hΛ, hseq⟩)

/-! ### Finitely many actions

Only values proposed in the given execution can be echoed, voted on or
delivered, and the extension adds no proposal. So the actions that can ever be
owed are finitely many when the learners are, however many values there are. -/

omit [Nonempty P] in
/-- The values proposed in a finite list of tuples. -/
theorem proposed_list (ws : List (World P (signature V).EventType)) :
    ∃ vs : List V, ∀ w ∈ ws, ∀ v, w.event = .some ⟨.propose, [v]⟩ → v ∈ vs := by
  induction ws with
  | nil => exact ⟨[], fun w hw => by cases hw⟩
  | cons w ws ih =>
    obtain ⟨vs, hvs⟩ := ih
    rcases Classical.em (∃ v, w.event = .some ⟨.propose, [v]⟩) with ⟨v₀, hv₀⟩ | h
    · refine ⟨v₀ :: vs, fun w' hw' v hv => ?_⟩
      rcases List.mem_cons.mp hw' with rfl | hw'
      · have hvv : v = v₀ := by
          simpa using congrArg Signature.Event.args (MaybeEvent.some.inj (hv.symm.trans hv₀))
        rw [hvv]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hvs w' hw' v hv)
    · refine ⟨vs, fun w' hw' v hv => ?_⟩
      rcases List.mem_cons.mp hw' with rfl | hw'
      · exact (h ⟨v, hv⟩).elim
      · exact hvs w' hw' v hv

/-- The actions for learners in `ls` and values in `vs`. -/
def actionsFor (ls vs : List V) (B : Nat) : List (Action V B) :=
  vs.map Action.echo ++ ls.flatMap (fun l => vs.flatMap (fun v =>
    (List.finRange (B + 1)).map (Action.vote l v) ++ [Action.slow l v, Action.fast l v]))

omit [Nonempty P] in
theorem mem_actionsFor {ls vs : List V} {B : Nat} (a : Action V B)
    (h : match a with
      | .echo v => v ∈ vs
      | .vote l v _ => l ∈ ls ∧ v ∈ vs
      | .slow l v => l ∈ ls ∧ v ∈ vs
      | .fast l v => l ∈ ls ∧ v ∈ vs) : a ∈ actionsFor ls vs B := by
  cases a with
  | echo v =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨v, h, rfl⟩)
  | vote l v n =>
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨l, h.1, List.mem_flatMap.mpr ⟨v, h.2, ?_⟩⟩
    exact List.mem_append_left _ (List.mem_map.mpr
      ⟨n, List.mem_ofFn.mpr ⟨n, rfl⟩, rfl⟩)
  | slow l v =>
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨l, h.1, List.mem_flatMap.mpr ⟨v, h.2,
      List.mem_append_right _ (List.mem_cons_self)⟩⟩
  | fast l v =>
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨l, h.1, List.mem_flatMap.mpr ⟨v, h.2,
      List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self))⟩⟩

/-- In a valid visible extension, an action that is owed is for a learner in
`Λ` and for a value proposed in the given execution. -/
theorem enabled_bounded (M₀ : Model (signature V) P) (Live : Set P)
    (Vis : Set (World P (signature V).EventType)) (ps : List P)
    (hlive : ∀ p ∈ Live, isSequential (Event := (signature V).EventType) p M₀.history.val)
    (H : History P (signature V).EventType) (hg : Good T κ B M₀ Live Vis ps H)
    {ls vs : List V} (hls : ∀ l, l ∈ Λ → l ∈ ls)
    (hvs : ∀ w ∈ M₀.history.val, ∀ v, w.event = .some ⟨.propose, [v]⟩ → v ∈ vs)
    (p : P) (a : Action V B) (ha : Enabled T κ B Λ Live H p a) :
    a ∈ actionsFor ls vs B := by
  let M := run T κ M₀ Live H
  have inM : ∀ w ∈ H.val, w ∈ M.history.val := fun w hw => mem_unionHist.mpr (Or.inr hw)
  have proposed : ∀ {v : V}, Seen H ⟨.propose, [v]⟩ → v ∈ vs := by
    intro v ⟨w, hw, he⟩
    apply hvs w _ v he
    apply Classical.byContradiction
    intro hn
    exact (hg.newOnly w hw hn).2 v he
  have echoed : ∀ {v : V}, Seen H ⟨.echo, [v]⟩ → v ∈ vs := by
    intro v ⟨w, hw, he⟩
    have hloc := local_of_backward hg.backward (inM w hw)
    obtain ⟨t, ht, hte⟩ := hloc.echo v he
    exact proposed ⟨t, H.time_subset hw t ht, hte⟩
  have voted : ∀ {l v : V} {n : Nat}, Seen H ⟨.vote n, [l, v]⟩ → v ∈ vs := by
    intro l v n ⟨w, hw, he⟩
    have hsafe := Stable.safety_model (distinct_symbols B) hg.backward hg.environment
    have hwM := inM w hw
    have hvote : ⟪w⟫ ⊨[M] (symbols B).vote l v n := ofEvent_iff.mpr ⟨he, hwM⟩
    obtain ⟨s, hs, hprop⟩ :=
      vote_provenance hsafe.toBaseProtocol (M.time_le_of_mem hwM) hvote
    exact proposed ⟨s, H.time_subset hw s hs, (ofEvent_iff.mp hprop).1⟩
  have certified : ∀ {l : V} {E : (signature V).EventType}, Certificate T H l E → Seen H E := by
    intro l E ⟨Q, hQ, hall⟩
    obtain ⟨q, hq, _⟩ := (T l).pairwiseInter hQ hQ
    obtain ⟨w, hw, _, he⟩ := hall q hq
    exact ⟨w, hw, he⟩
  apply mem_actionsFor
  cases a with
  | echo v => exact proposed ha.2.1
  | vote l v n =>
    obtain ⟨_, hΛ, _, hpre⟩ := ha
    refine ⟨hls l hΛ, ?_⟩
    by_cases hn : n.val = 0
    · rw [ite_eq_left hn] at hpre
      rcases hpre with hc | ⟨s, _, hs⟩
      · exact echoed (certified hc)
      · exact voted hs
    · rw [ite_eq_right hn] at hpre
      exact voted (certified hpre)
  | slow l v =>
    obtain ⟨_, hΛ, hc⟩ := ha
    exact ⟨hls l hΛ, voted (certified hc)⟩
  | fast l v =>
    obtain ⟨hp, hΛ, hseq⟩ := ha
    refine ⟨hls l hΛ, ?_⟩
    have hsH : isSequential (Event := (signature V).EventType) p H.val :=
      isSequential_of_events_in (fun t ht _ => mem_unionHist.mpr (Or.inr ht))
        ((hg.sequential p).mpr (hlive p hp))
    obtain ⟨w, hw, _, he⟩ := hseq p hsH
    exact echoed ⟨w, hw, he⟩

/-- **The hidden extension.** Every execution within the environment extends to
a fair one with a prescribed live set, in which the new events are by live
participants, are not proposals, and observe only the prescribed visible part of
the given execution. -/
theorem hiding_extension (hstable : EnvStable T κ B) (htick : TickInvariant κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (learners : List V) (hlearners : ∀ l, l ∈ Λ → l ∈ learners)
    (M₀ : Model (signature V) P) (hb : BackwardRules M₀ (symbols B))
    (he : Env (symbols B) M₀) (hT : M₀.learner = T)
    (hκ : corrOf (symbols B).toBase M₀ = κ)
    (Live : Set P) (Vis : Set (World P (signature V).EventType))
    (hlive : ∀ p ∈ Live, isSequential (Event := (signature V).EventType) p M₀.history.val)
    (hdown : ∀ t ∈ M₀.history.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hvis : ∀ t ∈ M₀.history.val, t.place ∈ Live → t ∈ Vis) :
    ∃ M' : Model (signature V) P, BackwardRules M' (symbols B) ∧
      Local.Fair (symbols B) Λ M' ∧ Env (symbols B) M' ∧ M'.learner = M₀.learner ∧
      corrOf (symbols B).toBase M' = corrOf (symbols B).toBase M₀ ∧
      (∀ p h, IsLive (symbols B).toBase M' p h ↔ p ∈ Live) ∧
      M₀.history.val ⊆ M'.history.val ∧
      ∀ w ∈ M'.history.val, w ∉ M₀.history.val →
        w.place ∈ Live ∧
        (∀ v : V, w.event ≠ .some ⟨.propose, [v]⟩) ∧
        ∀ u, u ≪ w → u ∈ M₀.history.val → u ∈ Vis := by
  classical
  let ps := participants.filter (fun p => decide (p ∈ Live))
  have hps : ∀ p, p ∈ ps ↔ p ∈ Live := by
    intro p
    simp only [ps, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hp => ⟨hparticipants p, hp⟩⟩
  let W := filterHist M₀.history Vis hdown
  have hW : ∀ t, t ∈ W.val ↔ t ∈ M₀.history.val ∧ t ∈ Vis := fun t => mem_filterHist
  have hseq : ∀ p, isSequential (Event := (signature V).EventType) p
      (unionHist M₀.history W).val ↔
      isSequential (Event := (signature V).EventType) p M₀.history.val := by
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
  have hbW : BackwardRules (run T κ M₀ Live W) (symbols B) := by
    apply backwardRules_of_cover (distinct_symbols B)
    intro t ht E _ _
    refine ⟨M₀, hb, hT, hκ.trans (model_correlation T κ B _ _).symm, ?_⟩
    rcases mem_unionHist.mp ht with ht | ht
    · exact ht
    · exact ((hW t).mp ht).1
  have heW : Env (symbols B) (run T κ M₀ Live W) :=
    hstable M₀ he hT hκ Live _ hbW (fun p hs => (hseq p).mpr hs)
  have initial : ∃ H, Good T κ B M₀ Live Vis ps H := by
    refine ⟨ObservationClosure.twice W ps,
      close_good hstable M₀ Live Vis W ps hps hbW heW ?_ ?_ hseq ?_ hlive⟩
    · intro t ht hp
      exact (hW t).mpr ⟨ht, hvis t ht hp⟩
    · intro t ht _
      exact ((hW t).mp ht).2
    · intro t ht hn
      exact (hn ((hW t).mp ht).1).elim
  obtain ⟨vs, hvs'⟩ := proposed_list (P := P) M₀.history.val.toList
  have hvs : ∀ w ∈ M₀.history.val, ∀ v, w.event = .some ⟨.propose, [v]⟩ → v ∈ vs :=
    fun w hw v he => hvs' w (mem_toList.mpr hw) v he
  let pairs := ps.flatMap (fun p => (actionsFor learners vs B).map (fun a => (p, a)))
  obtain ⟨H, hg, hsat⟩ := FiniteSaturation.exists_saturated pairs (Good T κ B M₀ Live Vis ps)
    (fun H x => Present H x.1 x.2) (fun H x => Enabled T κ B Λ Live H x.1 x.2)
    initial (by
      intro H hg x _ hx _
      obtain ⟨K, hK, hsub, hpresent⟩ :=
        grow_good hstable M₀ Live Vis ps hps hlive H hg x.1 x.2 hx
      exact ⟨K, hK, fun y hy => present_mono hsub hy, hpresent⟩)
  have hall : ∀ p a, Enabled T κ B Λ Live H p a → Present H p a := by
    intro p a ha
    apply hsat (p, a) _ ha
    exact List.mem_flatMap.mpr ⟨p, (hps p).mpr ha.1,
      List.mem_map.mpr ⟨a, enabled_bounded M₀ Live Vis ps hlive H hg hlearners hvs p a ha, rfl⟩⟩
  refine ⟨run T κ M₀ Live H, hg.backward,
    ⟨hg.thyLive, forward_of_saturated htick M₀ Live Vis ps hps H hg hall⟩,
    hg.environment, hT.symm, (model_correlation T κ B _ _).trans hκ.symm,
    fun p h => model_live T κ B _ _ (p, †, h),
    fun t ht => mem_unionHist.mpr (Or.inl ht), ?_⟩
  intro w hw hold
  have hwH : w ∈ H.val := (mem_unionHist.mp hw).resolve_left hold
  refine ⟨(hg.newOnly w hwH hold).1, (hg.newOnly w hwH hold).2, ?_⟩
  intro u hu huold
  exact hg.oldVisible u (H.time_subset hwH u hu) huold

/-- Fair completion, with finitely many participants and learners, on every
topology with a stable environment. The values are not assumed finite. -/
theorem completion (hstable : EnvStable T κ B) (htick : TickInvariant κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (learners : List V) (hlearners : ∀ l, l ∈ Λ → l ∈ learners) :
    Local.Completion (symbols B) Λ T κ := by
  intro M hb he hT hκ Live hlive
  obtain ⟨M', hb', hf', he', hT', hκ', hlive', hsub, hnew⟩ :=
    hiding_extension hstable htick participants hparticipants learners hlearners
      M hb he hT hκ Live Set.univ hlive (by intros; trivial) (by intros; trivial)
  exact ⟨M', hb', hf', he', hT', hκ', hlive', hsub,
    fun w hw hn => ⟨(hnew w hw hn).1, (hnew w hw hn).2.1⟩⟩

/-- **Hiding completion**, with finitely many participants and learners, on every
topology with a stable environment, for the protocol of `LocalCompletion.lean`
whatever proof of its completion property it was built from. The values are not
assumed finite. -/
theorem hidingCompletion (hstable : EnvStable T κ B) (htick : TickInvariant κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (learners : List V) (hlearners : ∀ l, l ∈ Λ → l ∈ learners)
    (hcomp : Local.Completion (symbols B) Λ T κ) :
    (localProtocol (symbols B) Λ (distinct_symbols B) T κ hcomp).HidingCompletion := by
  intro M hb he Live Vis hlive hdown hvis
  obtain ⟨M', hb', hf', he', hT', hκ', hlive', hsub, hnew⟩ :=
    hiding_extension hstable htick participants hparticipants learners hlearners
      M hb he.1 he.2.1 he.2.2 Live Vis hlive hdown hvis
  exact ⟨M', hb', hf', ⟨he', hT'.trans he.2.1, hκ'.trans he.2.2⟩,
    hT', hκ', hlive', hsub, fun w hw hn => ⟨(hnew w hw hn).1, (hnew w hw hn).2.2⟩⟩

end Construction

/-! ## Fuse topologies -/

/-- On a fuse topology the environment rules depend only on the hub and some
fuse being sequential at the end. -/
theorem fuse_envStable (π : Params (signature V) P) (B : Nat) (hD : π.D = B + 1) :
    EnvStable π.T π.κ B :=
  fun M he hT hκ Live H _ hseq => environment_of_final π B Live hD M he hT hκ H hseq

omit [Nonempty P] in
/-- On a fuse topology correlation depends only on which fuses are sequential. -/
theorem fuse_tickInvariant (π : Params (signature V) P) : TickInvariant π.κ := by
  intro q H ps
  have hok : ∀ x, π.fuseOk (ObservationClosure.layer H ps).val x ↔ π.fuseOk H.val x := by
    intro x
    constructor
    · rintro (hx | ⟨i, hi, hx, hs⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨i, hi, hx, ObservationClosure.sequential_layer_iff.mp hs⟩
    · rintro (hx | ⟨i, hi, hx, hs⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨i, hi, hx, ObservationClosure.sequential_layer_iff.mpr hs⟩
  funext a b
  apply propext
  change (a = b ∨ (π.fuseOk _ a ∧ π.fuseOk _ b)) ↔ (a = b ∨ (π.fuseOk _ a ∧ π.fuseOk _ b))
  rw [hok a, hok b]

/-- Fair completion on every fuse topology at its prescribed budget, with
finitely many participants and learners and any number of values. -/
theorem fuse_completion (π : Params (signature V) P) (B : Nat) (hD : π.D = B + 1)
    (Λ : Set V) (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (learners : List V) (hlearners : ∀ l, l ∈ Λ → l ∈ learners) :
    Local.Completion (symbols B) Λ π.T π.κ :=
  completion (fuse_envStable π B hD) (fuse_tickInvariant π)
    participants hparticipants learners hlearners

/-- Hiding completion in the same generality. -/
theorem fuse_hidingCompletion (π : Params (signature V) P) (B : Nat) (hD : π.D = B + 1)
    (Λ : Set V) (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (learners : List V) (hlearners : ∀ l, l ∈ Λ → l ∈ learners)
    (hcomp : Local.Completion (symbols B) Λ π.T π.κ) :
    (localProtocol (symbols B) Λ (distinct_symbols B) π.T π.κ hcomp).HidingCompletion :=
  hidingCompletion (fuse_envStable π B hD) (fuse_tickInvariant π)
    participants hparticipants learners hlearners hcomp

/-- On every fuse topology at its prescribed budget, for finitely many
participants and learners and any number of values, there is a protocol that is
correct for those learners and has hiding completion. -/
theorem fuse_protocol (π : Params (signature V) P) (B : Nat) (hD : π.D = B + 1)
    (Λ : Set V) (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (learners : List V) (hlearners : ∀ l, l ∈ Λ → l ∈ learners) :
    ∃ Proto : Protocol (signature V) P (symbols B).toBase,
      CorrectOn Proto Λ ∧ Proto.HidingCompletion :=
  ⟨localProtocol (symbols B) Λ (distinct_symbols B) π.T π.κ
      (fuse_completion π B hD Λ participants hparticipants learners hlearners),
    localProtocol_correctOn (symbols B) Λ (distinct_symbols B) π.T π.κ _,
    fuse_hidingCompletion π B hD Λ participants hparticipants learners hlearners _⟩

/-- The finite protocol of `LocalCompletion.lean`, in which every value is a
learner, has hiding completion. -/
theorem finiteProtocol_hidingCompletion (B : Nat) :
    (Local.finiteProtocol B).HidingCompletion :=
  fuse_hidingCompletion (finiteParams B) B rfl Set.univ
    (List.finRange (B + 2)) (fun p => List.mem_ofFn.mpr ⟨p, rfl⟩)
    (List.finRange (B + 3)) (fun v _ => List.mem_ofFn.mpr ⟨v, rfl⟩) _

/-! ## Constant total correlation -/

/-- When all learners are always correlated, the environment rules depend only
on which participants are sequential at the end. -/
theorem top_envStable (T : Topology (signature V) P) (B : Nat) : EnvStable T κTop B := by
  intro M₀ he hT hκ Live H _ hseq
  subst hT
  let M := model M₀.learner κTop Live H
  have hc : ∀ w a b, Correlated M (symbols B).correlationSymb w a b :=
    fun w a b => correlated_of_top (model_correlation M₀.learner κTop B Live H) w a b
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro l
    have hz : maxDepth M (Correlated M (symbols B).correlationSymb) l = 0 := by
      apply maxDepth_eq_zero_of_constant
      intro w u
      funext a
      exact propext ⟨fun _ => hc u l a, fun _ => hc w l a⟩
    change maxDepth M (Correlated M (symbols B).correlationSymb) l ≤ B
    omega
  · intro w hw a b _
    let q : P := Classical.ofNonempty
    have hbase := he.1.correlationSeq (w := finalWorld M₀ q)
      (PreHistory.happensBeforeEq_refl _) (correlated_of_top hκ _ a b)
    apply (sat_diamond_pair_iff M w a b Formula.seq).mpr
    intro Q hQ R hR
    obtain ⟨p, hp, hs⟩ := (sat_diamond_pair_iff M₀ (finalWorld M₀ q) a b Formula.seq).mp
      hbase Q hQ R hR
    exact ⟨p, hp, isSequential_of_possible hw (hseq p hs)⟩
  · intro w _ a b _; exact hc w b a
  · intro w _ a b c _ _; exact hc w a c
  · intro w _ a b _ u _ _; exact hc u a b
  · intro w _ a b _ u _; exact hc u a b

omit [Nonempty P] in
theorem top_tickInvariant : TickInvariant (κTop : Correlation (signature V) P) :=
  fun _ _ _ => rfl

/-- Hiding completion on every topology in which all learners are always
correlated, at every budget, with finitely many participants and learners and
any number of values. This includes the three-acceptor topology of
`OneRound.lean`. -/
theorem top_hidingCompletion (T : Topology (signature V) P) (B : Nat) (Λ : Set V)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (learners : List V) (hlearners : ∀ l, l ∈ Λ → l ∈ learners)
    (hcomp : Local.Completion (symbols B) Λ T κTop) :
    (localProtocol (symbols B) Λ (distinct_symbols B) T κTop hcomp).HidingCompletion :=
  hidingCompletion (top_envStable T B) top_tickInvariant
    participants hparticipants learners hlearners hcomp

/-- Fair completion in the same generality, so that the protocol exists. -/
theorem top_completion (T : Topology (signature V) P) (B : Nat) (Λ : Set V)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (learners : List V) (hlearners : ∀ l, l ∈ Λ → l ∈ learners) :
    Local.Completion (symbols B) Λ T κTop :=
  completion (top_envStable T B) top_tickInvariant participants hparticipants learners hlearners

/-- With constant total correlation, on any topology and at any budget, for
finitely many participants and learners and any number of values, there is a
protocol that is correct for those learners and has hiding completion. -/
theorem top_protocol (T : Topology (signature V) P) (B : Nat) (Λ : Set V)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (learners : List V) (hlearners : ∀ l, l ∈ Λ → l ∈ learners) :
    ∃ Proto : Protocol (signature V) P (symbols B).toBase,
      CorrectOn Proto Λ ∧ Proto.HidingCompletion :=
  ⟨localProtocol (symbols B) Λ (distinct_symbols B) T κTop
      (top_completion T B Λ participants hparticipants learners hlearners),
    localProtocol_correctOn (symbols B) Λ (distinct_symbols B) T κTop _,
    top_hidingCompletion T B Λ participants hparticipants learners hlearners _⟩

end ModalDistribution.LowerBound.HBB4.Local.Hiding
