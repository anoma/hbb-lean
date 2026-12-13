import ModalDistribution.LowerBound.FuseLowerBound.Proof

/-!
# One round of acceptors is not enough

A second lower-bound argument, of a different kind from the fuse argument of
`Proof.lean`. It concerns equivocation that changes no correlation row — here,
an equivocating proposer — and uses a stronger closure property of protocols.

**The scheduling property** (`Protocol.HidingCompletion`). `fair_completion`
extends an execution fairly but says nothing about what the new events observe.
`HidingCompletion` lets the adversary also name the *visible* events (a
downward-closed set containing every event of the participants that are to be
live): the new events observe no other event of the given execution. This is the
adversary's control over message delivery: events of participants that are not
live may be delayed forever. It is compatible with `fair_observes`, which only
speaks of events of live participants, all of which are visible.

**The topology** (`Tri`). Three acceptors `x`, `y`, `z`; every learner's quorums
are the sets containing two of them; all learners are always correlated. Since
any two quorums meet in one acceptor, `correlationSeq` requires the acceptors to
be sequential, so the only misbehaviour available is by others (a proposer) and
by the scheduler.

**The theorem** (`one_round_impossible`). No correct protocol with the
scheduling property has, for two different values, deliveries `d₀` (of `v₀`,
backed by `x` and `z`) and `d₁` (of `v₁`, backed by `y` and `z`) in which the
acceptor on its own side acted without having heard from `z`: in `d₀`'s cone `y`
does not act and `x`'s events have no event of `z` below them, and symmetrically
for `d₁`. In particular "propose; a quorum of acceptors echoes; deliver" cannot
be available for two values, whoever delivers.

The argument: put `d₀`'s cone together with `y`'s part of `d₁`'s cone, and
complete it with `x` and `y` live, hiding `z`'s events and `d₀`. Liveness 2 makes
`x` deliver `v₀` without having seen anything of `z`. Now forget the hidden
events and add `d₁`'s cone: `z` appears only there, so it is sequential, and so
are `x` and `y`; the result is an execution within the environment assumptions
in which `v₀` and `v₁` are both delivered.
-/

namespace ModalDistribution.LowerBound
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples.ThyHBB4 (ProtocolSignature)
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P] {σ : ProtocolSignature S}

/-- **The scheduling property.** Any execution meeting the environment
assumptions extends to a fair one with a prescribed live set, in which the new
events are by live participants and observe, of the given execution, only events
of a prescribed downward-closed set `Vis` containing all events of the live
participants. -/
def Protocol.HidingCompletion (Proto : Protocol S P σ) : Prop :=
  ∀ M ∈ Proto.executions, Proto.env M →
    ∀ (Live : Set P) (Vis : Set (World P S.EventType)),
    (∀ p ∈ Live, isSequential (Event := S.EventType) p M.history.val) →
    (∀ t ∈ M.history.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis) →
    (∀ t ∈ M.history.val, t.place ∈ Live → t ∈ Vis) →
    ∃ M' ∈ Proto.executions, Proto.fair M' ∧ Proto.env M' ∧
      M'.learner = M.learner ∧ corrOf σ M' = corrOf σ M ∧
      (∀ p h, IsLive σ M' p h ↔ p ∈ Live) ∧
      M.history.val ⊆ M'.history.val ∧
      ∀ w ∈ M'.history.val, w ∉ M.history.val →
        w.place ∈ Live ∧ ∀ u, u ≪ w → u ∈ M.history.val → u ∈ Vis

/-- The correlation relation in which all learners are always correlated. -/
def κTop : Correlation S P := fun _ _ _ _ => True

theorem correlated_of_top {M : Model S P} (hκ : corrOf σ M = κTop)
    (w : World P S.EventType) (a b : S.Value) : Correlated M σ.correlationSymb w a b := by
  have := congrFun (congrFun (congrFun (congrFun hκ w.place) w.time) a) b
  exact (Iff.of_eq this).mpr trivial

/-- The part of a history at or below the events of participant `p`. -/
noncomputable def belowHist (X : History P S.EventType) (p : P) : History P S.EventType :=
  filterHist X (fun t => t.place = p ∨ ∃ e ∈ X.val, e.place = p ∧ t ≪ e)
    (by
      intro t ht hP u hu
      right
      rcases hP with hp | ⟨e, he, hep, hte⟩
      · exact ⟨t, ht, hp, hu⟩
      · exact ⟨e, he, hep,
          accessible_trans (H := X) (PreHistory.happensBeforeEq_of_mem he) hu hte⟩)

omit [Nonempty P] in
theorem mem_belowHist {X : History P S.EventType} {p : P} {t : World P S.EventType} :
    t ∈ (belowHist X p).val ↔
      t ∈ X.val ∧ (t.place = p ∨ ∃ e ∈ X.val, e.place = p ∧ t ≪ e) := mem_filterHist

/-! ## The topology -/

/-- Three acceptors. -/
structure Tri (P : Type) where
  x : P
  y : P
  z : P
  hxz : z ≠ x
  hyz : z ≠ y

namespace Tri

variable (τ : Tri P)

/-- The quorums: the sets containing two of the three acceptors. -/
def sys : Semifilter P where
  quorums := fun O => (τ.x ∈ O ∧ τ.y ∈ O) ∨ (τ.x ∈ O ∧ τ.z ∈ O) ∨ (τ.y ∈ O ∧ τ.z ∈ O)
  nonempty := ⟨Set.univ, Or.inl ⟨trivial, trivial⟩⟩
  upwardClosed := fun {_ _} hO hsub => by
    rcases hO with h | h | h
    · exact Or.inl ⟨hsub h.1, hsub h.2⟩
    · exact Or.inr (Or.inl ⟨hsub h.1, hsub h.2⟩)
    · exact Or.inr (Or.inr ⟨hsub h.1, hsub h.2⟩)
  pairwiseInter := fun {_ _} hO hO' => by
    rcases hO with h | h | h <;> rcases hO' with h' | h' | h'
    · exact ⟨τ.x, h.1, h'.1⟩
    · exact ⟨τ.x, h.1, h'.1⟩
    · exact ⟨τ.y, h.2, h'.1⟩
    · exact ⟨τ.x, h.1, h'.1⟩
    · exact ⟨τ.x, h.1, h'.1⟩
    · exact ⟨τ.z, h.2, h'.2⟩
    · exact ⟨τ.y, h.1, h'.2⟩
    · exact ⟨τ.z, h.2, h'.2⟩
    · exact ⟨τ.y, h.1, h'.1⟩

/-- `correlationSeq` holds when the three acceptors are sequential. -/
theorem envOK_of {M : Model S P} (hT : M.learner = fun _ => τ.sys)
    (hx : isSequential (Event := S.EventType) τ.x M.history.val)
    (hy : isSequential (Event := S.EventType) τ.y M.history.val)
    (hz : isSequential (Event := S.EventType) τ.z M.history.val) : EnvOK σ M := by
  intro w hw a b _
  have hsub : w.time ⊆ M.history.val :=
    PreHistory.subset_of_happensBeforeEq (fun _ hh => History.subset_of_happensBefore hh) hw
  have sx := Params.isSequential_mono hsub hx
  have sy := Params.isSequential_mono hsub hy
  have sz := Params.isSequential_mono hsub hz
  change Sat.check M (fun p => isSequential (Event := S.EventType) p w.time) [a, b] Set.univ
  intro O hO O' hO'
  have hO : O ∈ τ.sys.quorums := by rw [hT] at hO; exact hO
  have hO' : O' ∈ τ.sys.quorums := by rw [hT] at hO'; exact hO'
  rcases hO with h | h | h <;> rcases hO' with h' | h' | h'
  · exact ⟨τ.x, ⟨⟨trivial, h.1⟩, h'.1⟩, sx⟩
  · exact ⟨τ.x, ⟨⟨trivial, h.1⟩, h'.1⟩, sx⟩
  · exact ⟨τ.y, ⟨⟨trivial, h.2⟩, h'.1⟩, sy⟩
  · exact ⟨τ.x, ⟨⟨trivial, h.1⟩, h'.1⟩, sx⟩
  · exact ⟨τ.x, ⟨⟨trivial, h.1⟩, h'.1⟩, sx⟩
  · exact ⟨τ.z, ⟨⟨trivial, h.2⟩, h'.2⟩, sz⟩
  · exact ⟨τ.y, ⟨⟨trivial, h.1⟩, h'.2⟩, sy⟩
  · exact ⟨τ.z, ⟨⟨trivial, h.2⟩, h'.2⟩, sz⟩
  · exact ⟨τ.y, ⟨⟨trivial, h.1⟩, h'.1⟩, sy⟩

/-- The standard model on this topology with a given history and live set. -/
def model (σ : ProtocolSignature S) (H : History P S.EventType) (Live : Set P) : Model S P where
  history := H
  predInterp := fun p _ => fun a =>
    (a = ⟨σ.liveSymb, []⟩ ∧ p ∈ Live) ∨ ∃ l l', a = ⟨σ.correlationSymb, [l, l']⟩
  learner := fun _ => τ.sys

theorem model_corr (H : History P S.EventType) (Live : Set P) :
    corrOf σ (τ.model σ H Live) = κTop := by
  funext p h a b
  exact propext ⟨fun _ => trivial, fun _ => Or.inr ⟨a, b, rfl⟩⟩

end Tri

/-! ## The argument -/

/-- Liveness 2 from a learner to itself: if `v` is delivered for `L`, `L` is
correlated with itself at the end and has a live quorum, then every live
participant delivers `v` for `L`. This and Agreement are all the argument uses
of correctness. -/
def Protocol.SelfCascade (Proto : Protocol S P σ) (L : S.Value) : Prop :=
  ∀ M ∈ Proto.executions, Proto.env M → Proto.fair M → ∀ v : S.Value,
    (∀ p, Correlated M σ.correlationSymb (finalWorld M p) L L) →
    (∃ Q ∈ (M.learner L).quorums, ∀ p ∈ Q, ⟪finalWorld M p⟫ ⊨[M] σ.live) →
    Occurs M (σ.deliver L v) →
    ∀ p : P, (⟪finalWorld M p⟫ ⊨[M] σ.live) → OccursAt M p (σ.deliver L v)

theorem Protocol.Correct.selfCascade {Proto : Protocol S P σ} (h : Proto.Correct)
    (L : S.Value) : Proto.SelfCascade L :=
  fun M hM he hf v => h.2.2 M hM he hf L L v

/-- The core of the argument, for arbitrary sub-histories `C₀`, `C₁` of two
executions in place of the cones of the two deliveries. -/
theorem one_round_core (Proto : Protocol S P σ) (hAgree : Proto.Agreement)
    {L : S.Value} (hCascade : Proto.SelfCascade L)
    (hHide : Proto.HidingCompletion) (τ : Tri P)
    (henv : ∀ M : Model S P, M.learner = (fun _ => τ.sys) → EnvOK σ M → corrOf σ M = κTop →
      Proto.env M)
    {M0 M1 : Model S P} (hM0 : M0 ∈ Proto.executions) (hM1 : M1 ∈ Proto.executions)
    (hT0 : M0.learner = fun _ => τ.sys) (hT1 : M1.learner = fun _ => τ.sys)
    (hκ0 : corrOf σ M0 = κTop) (hκ1 : corrOf σ M1 = κTop)
    (C0 C1 : History P S.EventType)
    (hC0M : ∀ t ∈ C0.val, t ∈ M0.history.val) (hC1M : ∀ t ∈ C1.val, t ∈ M1.history.val)
    {d0 d1 : World P S.EventType} (hd0 : d0 ∈ C0.val) (hd1 : d1 ∈ C1.val)
    {v0 v1 : S.Value} (hdel0 : ⟪d0⟫ ⊨[M0] σ.deliver L v0) (hdel1 : ⟪d1⟫ ⊨[M1] σ.deliver L v1)
    (hx0 : isSequential (Event := S.EventType) τ.x C0.val)
    (hz0 : isSequential (Event := S.EventType) τ.z C0.val)
    (hy1 : isSequential (Event := S.EventType) τ.y C1.val)
    (hz1 : isSequential (Event := S.EventType) τ.z C1.val)
    (ha0 : ∀ t ∈ C0.val, t.place ≠ τ.y)
    (hb0 : ∀ e ∈ C0.val, e.place = τ.x → ∀ u, u ≪ e → u.place ≠ τ.z)
    (ha1 : ∀ t ∈ C1.val, t.place ≠ τ.x)
    (hb1 : ∀ e ∈ C1.val, e.place = τ.y → ∀ u, u ≪ e → u.place ≠ τ.z) :
    v0 = v1 := by
  let X0 := belowHist C0 τ.x
  let Y1 := belowHist C1 τ.y
  let H0 := unionHist C0 Y1
  let Live : Set P := fun p => p = τ.x ∨ p = τ.y
  let Vis : Set (World P S.EventType) := fun t => t ∈ X0.val ∨ t ∈ Y1.val
  have hY1C : ∀ t ∈ Y1.val, t ∈ C1.val := fun t ht => (mem_belowHist.mp ht).1
  have hX0nz : ∀ t ∈ X0.val, t.place ≠ τ.z := by
    intro t ht
    rcases (mem_belowHist.mp ht).2 with hp | ⟨e, he, hep, hte⟩
    · rw [hp]; exact fun h => τ.hxz h.symm
    · exact hb0 e he hep t hte
  have hY1nz : ∀ t ∈ Y1.val, t.place ≠ τ.z := by
    intro t ht
    rcases (mem_belowHist.mp ht).2 with hp | ⟨e, he, hep, hte⟩
    · rw [hp]; exact fun h => τ.hyz h.symm
    · exact hb1 e he hep t hte
  have hH0 : ∀ t, t ∈ H0.val ↔ t ∈ C0.val ∨ t ∈ Y1.val := fun _ => mem_unionHist
  have hxC0 : ∀ t ∈ H0.val, t.place = τ.x → t ∈ C0.val := by
    intro t ht hp
    rcases (hH0 t).mp ht with h | h
    · exact h
    · exact absurd hp (ha1 t (hY1C t h))
  have hyY1 : ∀ t ∈ H0.val, t.place = τ.y → t ∈ Y1.val := by
    intro t ht hp
    rcases (hH0 t).mp ht with h | h
    · exact absurd hp (ha0 t h)
    · exact h
  have hzC0 : ∀ t ∈ H0.val, t.place = τ.z → t ∈ C0.val := by
    intro t ht hp
    rcases (hH0 t).mp ht with h | h
    · exact h
    · exact absurd hp (hY1nz t h)
  have sx0 : isSequential (Event := S.EventType) τ.x H0.val := isSequential_of_events_in hxC0 hx0
  have sy0 : isSequential (Event := S.EventType) τ.y H0.val :=
    isSequential_of_events_in (fun t ht hp => hY1C t (hyY1 t ht hp)) hy1
  have sz0 : isSequential (Event := S.EventType) τ.z H0.val := isSequential_of_events_in hzC0 hz0
  -- the first execution: `C₀` with `y`'s part of `C₁`
  have hexec0 : τ.model σ H0 Live ∈ Proto.executions := by
    apply Proto.local_closure
    intro w hw _ _
    rcases (hH0 w).mp hw with h | h
    · exact ⟨M0, hM0, hT0, hκ0.trans (τ.model_corr H0 Live).symm, hC0M w h⟩
    · exact ⟨M1, hM1, hT1, hκ1.trans (τ.model_corr H0 Live).symm, hC1M w (hY1C w h)⟩
  have henv0 : Proto.env (τ.model σ H0 Live) :=
    henv _ rfl (τ.envOK_of rfl sx0 sy0 sz0) (τ.model_corr H0 Live)
  have hvisdown : ∀ t ∈ H0.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis := by
    intro t _ hV u hu
    rcases hV with h | h
    · exact Or.inl (X0.time_subset h u hu)
    · exact Or.inr (Y1.time_subset h u hu)
  have hlivevis : ∀ t ∈ H0.val, t.place ∈ Live → t ∈ Vis := by
    intro t ht hl
    rcases hl with hp | hp
    · exact Or.inl (mem_belowHist.mpr ⟨hxC0 t ht hp, Or.inl hp⟩)
    · exact Or.inr (hyY1 t ht hp)
  have hliveseq : ∀ p ∈ Live, isSequential (Event := S.EventType) p H0.val := by
    intro p hp
    rcases hp with rfl | rfl
    · exact sx0
    · exact sy0
  -- complete it with `x`, `y` live, hiding everything else
  obtain ⟨M', hM', hfair, henv', hT', hκ', hlive, hsub, hnew⟩ :=
    hHide _ hexec0 henv0 Live Vis hliveseq hvisdown hlivevis
  have hκM' : corrOf σ M' = κTop := hκ'.trans (τ.model_corr H0 Live)
  have hTM' : M'.learner = fun _ => τ.sys := hT'
  have hxlive : IsLive σ M' τ.x M'.history.val := (hlive _ _).mpr (Or.inl rfl)
  have hylive : IsLive σ M' τ.y M'.history.val := (hlive _ _).mpr (Or.inr rfl)
  have hq : ∃ Q ∈ (M'.learner L).quorums, ∀ p ∈ Q, ⟪finalWorld M' p⟫ ⊨[M'] σ.live := by
    refine ⟨Live, ?_, fun p hp => (hlive p _).mpr hp⟩
    rw [hTM']
    exact Or.inl ⟨Or.inl rfl, Or.inr rfl⟩
  have hd0M' : d0 ∈ M'.history.val := hsub d0 ((hH0 d0).mpr (Or.inl hd0))
  have hocc : Occurs M' (σ.deliver L v0) := ⟨d0, hd0M', ofEvent_transfer hdel0 hd0M'⟩
  -- Liveness 2: `x` delivers `v₀`
  obtain ⟨e, he, hex, hdele⟩ := hCascade M' hM' henv' hfair v0
    (fun p => correlated_of_top hκM' _ L L) hq hocc τ.x hxlive
  -- forget the hidden events
  have hdown : ∀ t ∈ M'.history.val, (t ∈ H0.val → t ∈ Vis) →
      ∀ u ∈ World.time t, (u ∈ H0.val → u ∈ Vis) := by
    intro t ht hPt u hu huH
    by_cases htH : t ∈ H0.val
    · exact hvisdown t htH (hPt htH) u hu
    · exact (hnew t ht htH).2 u hu huH
  let N := filterHist M'.history (fun t => t ∈ H0.val → t ∈ Vis) hdown
  have hN : ∀ t, t ∈ N.val ↔ t ∈ M'.history.val ∧ (t ∈ H0.val → t ∈ Vis) :=
    fun _ => mem_filterHist
  -- and add `C₁`
  let F := unionHist N C1
  have hF : ∀ t, t ∈ F.val ↔ t ∈ N.val ∨ t ∈ C1.val := fun _ => mem_unionHist
  let NoLive : Set P := fun _ => False
  have hexecF : τ.model σ F NoLive ∈ Proto.executions := by
    apply Proto.local_closure
    intro w hw _ _
    rcases (hF w).mp hw with h | h
    · exact ⟨M', hM', hTM', hκM'.trans (τ.model_corr F NoLive).symm, ((hN w).mp h).1⟩
    · exact ⟨M1, hM1, hT1, hκ1.trans (τ.model_corr F NoLive).symm, hC1M w h⟩
  have sxF : isSequential (Event := S.EventType) τ.x F.val := by
    refine isSequential_of_events_in (H' := M'.history.val) ?_
      (Proto.fair_sequential M' hfair τ.x hxlive)
    intro t ht hp
    rcases (hF t).mp ht with h | h
    · exact ((hN t).mp h).1
    · exact absurd hp (ha1 t h)
  have syF : isSequential (Event := S.EventType) τ.y F.val := by
    refine isSequential_of_events_in (H' := M'.history.val) ?_
      (Proto.fair_sequential M' hfair τ.y hylive)
    intro t ht hp
    rcases (hF t).mp ht with h | h
    · exact ((hN t).mp h).1
    · exact hsub t ((hH0 t).mpr (Or.inr (mem_belowHist.mpr ⟨h, Or.inl hp⟩)))
  have szF : isSequential (Event := S.EventType) τ.z F.val := by
    refine isSequential_of_events_in (H' := C1.val) ?_ hz1
    intro t ht hp
    rcases (hF t).mp ht with h | h
    · obtain ⟨hM, hPr⟩ := (hN t).mp h
      by_cases htH : t ∈ H0.val
      · rcases hPr htH with hv | hv
        · exact absurd hp (hX0nz t hv)
        · exact absurd hp (hY1nz t hv)
      · rcases (hnew t hM htH).1 with h1 | h1
        · exact absurd (hp.symm.trans h1) τ.hxz
        · exact absurd (hp.symm.trans h1) τ.hyz
    · exact h
  have henvF : Proto.env (τ.model σ F NoLive) :=
    henv _ rfl (τ.envOK_of rfl sxF syF szF) (τ.model_corr F NoLive)
  have heN : e ∈ N.val :=
    (hN e).mpr ⟨he, fun heH => Or.inl (mem_belowHist.mpr ⟨hxC0 e heH hex, Or.inl hex⟩)⟩
  have heF : e ∈ F.val := (hF e).mpr (Or.inl heN)
  have hd1F : d1 ∈ F.val := (hF d1).mpr (Or.inr hd1)
  exact hAgree _ hexecF henvF L L v0 v1
    (fun p => correlated_of_top (τ.model_corr F NoLive) _ L L)
    ⟨e, heF, ofEvent_transfer hdele heF⟩ ⟨d1, hd1F, ofEvent_transfer hdel1 hd1F⟩

/-- **One round of acceptors is not enough.** On the three-acceptor topology, a
correct protocol with the scheduling property cannot have, for two different
values, an honest delivery `d₀` of `v₀` whose cone avoids `y` and in which `x`
acted without having heard from `z`, and an honest delivery `d₁` of `v₁` whose
cone avoids `x` and in which `y` acted without having heard from `z`. -/
theorem one_round_impossible_of (Proto : Protocol S P σ) (hAgree : Proto.Agreement)
    {L : S.Value} (hCascade : Proto.SelfCascade L)
    (hHide : Proto.HidingCompletion) (τ : Tri P)
    (henv : ∀ M : Model S P, M.learner = (fun _ => τ.sys) → EnvOK σ M → corrOf σ M = κTop →
      Proto.env M)
    {M0 M1 : Model S P} (hM0 : M0 ∈ Proto.executions) (hM1 : M1 ∈ Proto.executions)
    (hT0 : M0.learner = fun _ => τ.sys) (hT1 : M1.learner = fun _ => τ.sys)
    (hκ0 : corrOf σ M0 = κTop) (hκ1 : corrOf σ M1 = κTop)
    {d0 d1 : World P S.EventType} (hd0 : d0 ∈ M0.history.val) (hd1 : d1 ∈ M1.history.val)
    {v0 v1 : S.Value} (hdel0 : ⟪d0⟫ ⊨[M0] σ.deliver L v0) (hdel1 : ⟪d1⟫ ⊨[M1] σ.deliver L v1)
    (hHon0 : HonestCone d0) (hHon1 : HonestCone d1)
    (ha0 : ∀ t ∈ cone d0, t.place ≠ τ.y)
    (hb0 : ∀ e ∈ cone d0, e.place = τ.x → ∀ u, u ≪ e → u.place ≠ τ.z)
    (ha1 : ∀ t ∈ cone d1, t.place ≠ τ.x)
    (hb1 : ∀ e ∈ cone d1, e.place = τ.y → ∀ u, u ≪ e → u.place ≠ τ.z) :
    v0 = v1 := by
  have sub : ∀ (M : Model S P) (d : World P S.EventType) (hd : d ∈ M.history.val),
      ∀ t ∈ (coneHist M.history d hd).val, t ∈ M.history.val := by
    intro M d hd t ht
    rcases mem_cone.mp ht with h | h
    · rw [h]; exact hd
    · exact M.history.time_subset hd t h
  exact one_round_core Proto hAgree hCascade hHide τ henv hM0 hM1 hT0 hT1 hκ0 hκ1
    (coneHist M0.history d0 hd0) (coneHist M1.history d1 hd1)
    (sub M0 d0 hd0) (sub M1 d1 hd1)
    (mem_cone.mpr (Or.inl rfl)) (mem_cone.mpr (Or.inl rfl)) hdel0 hdel1
    (hHon0 τ.x) (hHon0 τ.z) (hHon1 τ.y) (hHon1 τ.z) ha0 hb0 ha1 hb1

/-- **Depth form.** On the three-acceptor topology, where no correlation row ever
changes (`D = 0`), a correct protocol with the scheduling property cannot deliver
two different values both within depth `3`: one of the two deliveries has depth at
least `4`, which is HBB4's `D + 4` at `D = 0` (propose, echo, vote, deliver).

The deliveries are as in `one_round_impossible`: `d₀` is backed by `x` and `z`
(its cone avoids `y`), `d₁` by `y` and `z`. The shape hypotheses of that theorem
are replaced by: the deliverer is not the side acceptor (`x`, respectively `y`),
and `z` does not act first (its events have depth at least `2`, e.g. because
they follow a proposal). -/
theorem one_round_depth_of (Proto : Protocol S P σ) (hAgree : Proto.Agreement)
    {L : S.Value} (hCascade : Proto.SelfCascade L)
    (hHide : Proto.HidingCompletion) (τ : Tri P)
    (henv : ∀ M : Model S P, M.learner = (fun _ => τ.sys) → EnvOK σ M → corrOf σ M = κTop →
      Proto.env M)
    {M0 M1 : Model S P} (hM0 : M0 ∈ Proto.executions) (hM1 : M1 ∈ Proto.executions)
    (hT0 : M0.learner = fun _ => τ.sys) (hT1 : M1.learner = fun _ => τ.sys)
    (hκ0 : corrOf σ M0 = κTop) (hκ1 : corrOf σ M1 = κTop)
    {d0 d1 : World P S.EventType} (hd0 : d0 ∈ M0.history.val) (hd1 : d1 ∈ M1.history.val)
    {v0 v1 : S.Value} (hdel0 : ⟪d0⟫ ⊨[M0] σ.deliver L v0) (hdel1 : ⟪d1⟫ ⊨[M1] σ.deliver L v1)
    (hv : v0 ≠ v1)
    (hHon0 : HonestCone d0) (hHon1 : HonestCone d1)
    (ha0 : ∀ t ∈ cone d0, t.place ≠ τ.y) (ha1 : ∀ t ∈ cone d1, t.place ≠ τ.x)
    (hp0 : d0.place ≠ τ.x) (hp1 : d1.place ≠ τ.y)
    (hz0 : ∀ u ∈ cone d0, u.place = τ.z → 2 ≤ worldDepth u)
    (hz1 : ∀ u ∈ cone d1, u.place = τ.z → 2 ≤ worldDepth u) :
    4 ≤ worldDepth d0 ∨ 4 ≤ worldDepth d1 := by
  by_cases h0 : 4 ≤ worldDepth d0
  · exact Or.inl h0
  by_cases h1 : 4 ≤ worldDepth d1
  · exact Or.inr h1
  exfalso
  apply hv
  -- within depth `3`, the side acceptor cannot have heard from `z`
  have shape : ∀ (M : Model S P) (d : World P S.EventType), d ∈ M.history.val →
      ∀ a : P, d.place ≠ a → (∀ u ∈ cone d, u.place = τ.z → 2 ≤ worldDepth u) →
      ¬ 4 ≤ worldDepth d →
      ∀ e ∈ cone d, e.place = a → ∀ u, u ≪ e → u.place ≠ τ.z := by
    intro M d hd a hpa hz hdepth e he hea u hu huz
    rcases mem_cone.mp he with h | h
    · exact hpa (by rw [← h]; exact hea)
    · have hud : u ≪ d := accessible_trans (H := M.history) (M.time_le_of_mem hd) hu h
      have h2 := hz u (mem_cone.mpr (Or.inr hud)) huz
      have h3 := worldDepth_lt_of_accessible hu
      have h4 := worldDepth_lt_of_accessible h
      omega
  exact one_round_impossible_of Proto hAgree hCascade hHide τ henv hM0 hM1 hT0 hT1 hκ0 hκ1 hd0 hd1
    hdel0 hdel1 hHon0 hHon1 ha0 (shape M0 d0 hd0 τ.x hp0 hz0 h0)
    ha1 (shape M1 d1 hd1 τ.y hp1 hz1 h1)

/-- `one_round_impossible_of` for a protocol that is correct for every learner. -/
theorem one_round_impossible (Proto : Protocol S P σ) (hProto : Proto.Correct)
    (hHide : Proto.HidingCompletion) (τ : Tri P)
    (henv : ∀ M : Model S P, M.learner = (fun _ => τ.sys) → EnvOK σ M → corrOf σ M = κTop →
      Proto.env M)
    {M0 M1 : Model S P} (hM0 : M0 ∈ Proto.executions) (hM1 : M1 ∈ Proto.executions)
    (hT0 : M0.learner = fun _ => τ.sys) (hT1 : M1.learner = fun _ => τ.sys)
    (hκ0 : corrOf σ M0 = κTop) (hκ1 : corrOf σ M1 = κTop)
    {d0 d1 : World P S.EventType} (hd0 : d0 ∈ M0.history.val) (hd1 : d1 ∈ M1.history.val)
    {L v0 v1 : S.Value} (hdel0 : ⟪d0⟫ ⊨[M0] σ.deliver L v0) (hdel1 : ⟪d1⟫ ⊨[M1] σ.deliver L v1)
    (hHon0 : HonestCone d0) (hHon1 : HonestCone d1)
    (ha0 : ∀ t ∈ cone d0, t.place ≠ τ.y)
    (hb0 : ∀ e ∈ cone d0, e.place = τ.x → ∀ u, u ≪ e → u.place ≠ τ.z)
    (ha1 : ∀ t ∈ cone d1, t.place ≠ τ.x)
    (hb1 : ∀ e ∈ cone d1, e.place = τ.y → ∀ u, u ≪ e → u.place ≠ τ.z) :
    v0 = v1 :=
  one_round_impossible_of Proto hProto.1 (hProto.selfCascade L) hHide τ henv hM0 hM1
    hT0 hT1 hκ0 hκ1 hd0 hd1 hdel0 hdel1 hHon0 hHon1 ha0 hb0 ha1 hb1

/-- `one_round_depth_of` for a protocol that is correct for every learner. -/
theorem one_round_depth (Proto : Protocol S P σ) (hProto : Proto.Correct)
    (hHide : Proto.HidingCompletion) (τ : Tri P)
    (henv : ∀ M : Model S P, M.learner = (fun _ => τ.sys) → EnvOK σ M → corrOf σ M = κTop →
      Proto.env M)
    {M0 M1 : Model S P} (hM0 : M0 ∈ Proto.executions) (hM1 : M1 ∈ Proto.executions)
    (hT0 : M0.learner = fun _ => τ.sys) (hT1 : M1.learner = fun _ => τ.sys)
    (hκ0 : corrOf σ M0 = κTop) (hκ1 : corrOf σ M1 = κTop)
    {d0 d1 : World P S.EventType} (hd0 : d0 ∈ M0.history.val) (hd1 : d1 ∈ M1.history.val)
    {L v0 v1 : S.Value} (hdel0 : ⟪d0⟫ ⊨[M0] σ.deliver L v0) (hdel1 : ⟪d1⟫ ⊨[M1] σ.deliver L v1)
    (hv : v0 ≠ v1)
    (hHon0 : HonestCone d0) (hHon1 : HonestCone d1)
    (ha0 : ∀ t ∈ cone d0, t.place ≠ τ.y) (ha1 : ∀ t ∈ cone d1, t.place ≠ τ.x)
    (hp0 : d0.place ≠ τ.x) (hp1 : d1.place ≠ τ.y)
    (hz0 : ∀ u ∈ cone d0, u.place = τ.z → 2 ≤ worldDepth u)
    (hz1 : ∀ u ∈ cone d1, u.place = τ.z → 2 ≤ worldDepth u) :
    4 ≤ worldDepth d0 ∨ 4 ≤ worldDepth d1 :=
  one_round_depth_of Proto hProto.1 (hProto.selfCascade L) hHide τ henv hM0 hM1
    hT0 hT1 hκ0 hκ1 hd0 hd1 hdel0 hdel1 hv hHon0 hHon1 ha0 ha1 hp0 hp1 hz0 hz1

end ModalDistribution.LowerBound
