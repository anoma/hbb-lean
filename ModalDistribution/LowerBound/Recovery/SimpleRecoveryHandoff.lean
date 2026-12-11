import ModalDistribution.LowerBound.Recovery.SimpleRecoveryProtocol

/-!
# `Handoff(l, v)` as a formula

`SimpleRecoveryProtocol.lean` defines `handoff` through a set of seals: some
set `R` of seals of `l` in view covers a quorum of a learner in the row of `l`
and nominates `v`. This file writes the same condition as a formula of the
logic, with no set:

* at a seal, `Rep_High(l, v)` and `Rep_Direct(l, v)`: the seal reports a high,
  or a direct, vote for `v` (`repF`);
* at a seal, `NoHigh(l)`: the seal reports no high vote (`noHighF`);
* `Nom_High(l, v)`: a quorum of seals of `l` is in view, and a seal in view
  reports a high vote for `v` (`nomHighF`);
* `Nom_Direct(l, v)`: a quorum of seals of `l` that report no high vote is in
  view, and one such seal in view reports a direct vote for `v` (`nomDirectF`);
* `Handoff(l, v) = Nom_High(l, v) ∨ Nom_Direct(l, v)` (`handoffF`).

`handoff_iff` proves that, in models of the backward and environment rules,
the formula holds at a world exactly when `handoff` does. In the formula a
seal's row of `l` is read at the seal; in `handoff` it is read by whoever sees
the seal. The two agree because a seal freezes the row (`frozen`).
-/

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Simple

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open FrozenRecovery (Row Band)
open FrozenRecovery.Concrete (Matches signs echoRoot safeSymbols safeModel)
open HeterogeneousRecovery.Concrete (Support)
open scoped Formula PreHistory

variable {P L X : Type} [Nonempty P]

/-! ## Quantifiers over learners and over values -/

/-- `∃ k : L. ψ k`, as a formula. -/
def exL (ψ : L → Formula (Sig L X)) : Formula (Sig L X) :=
  Formula.exists_ (Sum.elim ψ (fun _ => Formula.bot))

/-- `∀ k : L. ψ k`, as a formula. -/
def allL (ψ : L → Formula (Sig L X)) : Formula (Sig L X) :=
  Formula.forall (Sum.elim ψ (fun _ => Formula.top))

/-- `∀ u : X. ψ u`, as a formula. -/
def allX (ψ : X → Formula (Sig L X)) : Formula (Sig L X) :=
  Formula.forall (Sum.elim (fun _ => Formula.top) ψ)

section quantifiers

variable {M : Model (Sig L X) P} {w : World P (Sig L X).EventType}

theorem sat_exL {ψ : L → Formula (Sig L X)} :
    (⟪w⟫ ⊨[M] exL ψ) ↔ ∃ k : L, ⟪w⟫ ⊨[M] ψ k := by
  refine (Sat.exists_iff (M := M) w (Sum.elim ψ fun _ => Formula.bot)).trans ?_
  constructor
  · rintro ⟨a,h⟩
    cases a with
    | inl k => exact ⟨k,h⟩
    | inr x => simp [Sat] at h
  · rintro ⟨k,h⟩
    exact ⟨.inl k,h⟩

theorem sat_allL {ψ : L → Formula (Sig L X)} :
    (⟪w⟫ ⊨[M] allL ψ) ↔ ∀ k : L, ⟪w⟫ ⊨[M] ψ k := by
  constructor
  · intro h k
    exact Sat.forall_elim M w _ (.inl k) h
  · intro h
    refine Sat.forall_intro M w _ fun a => ?_
    cases a with
    | inl k => exact h k
    | inr x => exact Sat.top M w

theorem sat_allX {ψ : X → Formula (Sig L X)} :
    (⟪w⟫ ⊨[M] allX ψ) ↔ ∀ u : X, ⟪w⟫ ⊨[M] ψ u := by
  constructor
  · intro h u
    exact Sat.forall_elim M w _ (.inr u) h
  · intro h
    refine Sat.forall_intro M w _ fun a => ?_
    cases a with
    | inl k => exact Sat.top M w
    | inr x => exact h x

end quantifiers

/-! ## The formulas -/

/-- `Seal(l)`. -/
def sealF (r : Nat) (l : L) : Formula (Sig L X) :=
  Formula.ofEvent ((Action.seal l : Action L X r).atom)

/-- `High(a, v)` and `Direct(a, v)`. -/
def bandF (B : L → Nat) (r : Nat) : Band → L → X → Formula (Sig L X)
  | .high, a, v => (symbols r).vote (.inl a) (.inr v) (rk B a + 1)
  | .direct, a, v => (symbols r).vote (.inl a) (.inr v) (rk B a) ∧ᶠ
      (symbols r).echoCertificate (.inl a) (.inr v)

/-- `Rep_d(l, v)`, at a seal: this is a seal of `l`, and its author cast a vote
of band `d` for `v` before it, for a learner in the row of `l`. -/
def repF (B : L → Nat) (r : Nat) (d : Band) (l : L) (v : X) : Formula (Sig L X) :=
  sealF r l ∧ᶠ exL (fun a =>
    (symbols r).correlation (.inl l) (.inl a) ∧ᶠ ↓ᶠ (bandF B r d a v))

/-- `NoHigh(l)`, at a seal: this is a seal of `l`, and its author cast no high
vote before it for a learner in the row of `l`. -/
def noHighF (B : L → Nat) (r : Nat) (l : L) : Formula (Sig L X) :=
  sealF r l ∧ᶠ allL (fun a => allX (fun u =>
    (symbols r).correlation (.inl l) (.inl a) ⇒ᶠ ¬ᶠ ↓ᶠ (bandF B r .high a u)))

/-- `Nom_High(l, v)`: a quorum of seals of `l`, of a learner in the row of `l`,
is in view, and a seal in view reports a high vote for `v`. -/
def nomHighF (B : L → Nat) (r : Nat) (l : L) (v : X) : Formula (Sig L X) :=
  exL (fun k => (symbols r).correlation (.inl l) (.inl k) ∧ᶠ □ᶠ↓[[.inl k]] (sealF r l)) ∧ᶠ
    ♢ᶠ↓[[]] (repF B r .high l v)

/-- `Nom_Direct(l, v)`: a quorum of seals of `l` that report no high vote is in
view, and one such seal in view reports a direct vote for `v`. -/
def nomDirectF (B : L → Nat) (r : Nat) (l : L) (v : X) : Formula (Sig L X) :=
  exL (fun k => (symbols r).correlation (.inl l) (.inl k) ∧ᶠ □ᶠ↓[[.inl k]] (noHighF B r l)) ∧ᶠ
    ♢ᶠ↓[[]] (noHighF B r l ∧ᶠ repF B r .direct l v)

/-- `Handoff(l, v)`. -/
def handoffF (B : L → Nat) (r : Nat) (l : L) (v : X) : Formula (Sig L X) :=
  nomHighF B r l v ∨ᶠ nomDirectF B r l v

/-! ## The set of seals can be eliminated -/

/-- The seal `t` reports a vote of band `d` for `v`, with the row of `l` read in `x`. -/
def RepAt (T : Topology (Sig L X) P) (B : L → Nat) (x : View P (Val L X)) (l : L)
    (t : World P (Sig L X).EventType) (d : Band) (v : X) : Prop :=
  ∃ e, e ≪ t ∧ e.place = t.place ∧
    ∃ a : L, x.row (.inl l) (.inl a) ∧ Support T (vrk B) d (.inl a) (.inr v) e

omit [Nonempty P] in
/-- `handoff` without the set: take all seals in view, or all those that
report no high vote. -/
theorem handoff_iff_seals {T : Topology (Sig L X) P} {B : L → Nat} {r : Nat}
    {x : View P (Val L X)} {l : L} {v : X} :
    handoff T B r x l v ↔
      ((∃ k : L, x.row (.inl l) (.inl k) ∧
          Cert T x (.inl k) ((Action.seal l : Action L X r).atom)) ∧
        ∃ t, t ∈ x.evidence ∧ Matches ((Action.seal l : Action L X r).atom) t ∧
          RepAt T B x l t .high v) ∨
      ((∃ k : L, x.row (.inl l) (.inl k) ∧ signs T (.inl k) (fun t =>
          t ∈ x.evidence ∧ Matches ((Action.seal l : Action L X r).atom) t ∧
            ∀ u, ¬ RepAt T B x l t .high u)) ∧
        ∃ t, t ∈ x.evidence ∧ Matches ((Action.seal l : Action L X r).atom) t ∧
          (∀ u, ¬ RepAt T B x l t .high u) ∧ RepAt T B x l t .direct v) := by
  constructor
  · rintro ⟨R,hR,⟨k,hk,Q,hQ,sg⟩,nom⟩
    rcases nom with ⟨t,ht,rep⟩ | ⟨hno,t,ht,rep⟩
    · refine Or.inl ⟨⟨k,hk,Q,hQ,fun q hq => ?_⟩,t,(hR t ht).1,(hR t ht).2,rep⟩
      obtain ⟨s,hsq,hs⟩ := sg q hq
      exact ⟨s,hsq,(hR s hs).1,(hR s hs).2⟩
    · refine Or.inr ⟨⟨k,hk,Q,hQ,fun q hq => ?_⟩,t,(hR t ht).1,(hR t ht).2,
        fun u h => hno u ⟨t,ht,h⟩,rep⟩
      obtain ⟨s,hsq,hs⟩ := sg q hq
      exact ⟨s,hsq,(hR s hs).1,(hR s hs).2,fun u h => hno u ⟨s,hs,h⟩⟩
  · rintro (⟨⟨k,hk,cert⟩,t,ht,hE,rep⟩ | ⟨⟨k,hk,sg⟩,t,ht,hE,hno,rep⟩)
    · exact ⟨fun t => t ∈ x.evidence ∧ Matches ((Action.seal l : Action L X r).atom) t,
        fun _ h => h,⟨k,hk,cert⟩,Or.inl ⟨t,⟨ht,hE⟩,rep⟩⟩
    · exact ⟨fun t => t ∈ x.evidence ∧ Matches ((Action.seal l : Action L X r).atom) t ∧
          ∀ u, ¬ RepAt T B x l t .high u,
        fun _ h => ⟨h.1,h.2.1⟩,⟨k,hk,sg⟩,
        Or.inr ⟨fun u ⟨s,hs,h⟩ => hs.2.2 u h,t,⟨ht,hE,hno⟩,rep⟩⟩

/-! ## The formulas at a seal -/

section atSeal

variable {B : L → Nat} {r : Nat} {M : Model (Sig L X) P}
variable {w t : World P (Sig L X).EventType}

/-- A vote of band `d`, as a formula and as `Support`. -/
theorem band_iff {e : World P (Sig L X).EventType} (heM : e ∈ M.history.val)
    {d : Band} {a : L} {v : X} :
    (⟪e⟫ ⊨[M] bandF B r d a v) ↔ Support M.learner (vrk B) d (.inl a) (.inr v) e := by
  cases d with
  | high =>
    constructor
    · intro h; exact (ofEvent_iff.mp h).1
    · intro h; exact ofEvent_iff.mpr ⟨h,heM⟩
  | direct =>
    constructor
    · intro h
      obtain ⟨hv,hc⟩ := (Sat.and M e _ _).mp h
      obtain ⟨U,hU,hh⟩ := (HBB4.cert_iff (M.time_le_of_mem heM) _ _).mp hc
      exact ⟨(ofEvent_iff.mp hv).1,U,hU,fun q hq => by
        obtain ⟨f,hf,hfp,hfE⟩ := hh q hq
        exact ⟨f,hfp,hf,hfE⟩⟩
    · rintro ⟨hE,U,hU,hh⟩
      refine (Sat.and M e _ _).mpr ⟨ofEvent_iff.mpr ⟨hE,heM⟩,?_⟩
      exact (HBB4.cert_iff (M.time_le_of_mem heM) _ _).mpr ⟨U,hU,fun q hq => by
        obtain ⟨f,hfp,hf,hfE⟩ := hh q hq
        exact ⟨f,hf,hfp,hfE⟩⟩

/-- The row of `l` at a seal of `l` is the row seen by whoever sees the seal. -/
theorem seal_row (hb : Executions B r M) (he : Env (budgetSymbols B r) M)
    (hw : w.time ⪯ M.history.val) (htw : t ≪ w) {l : L}
    (hE : Matches ((Action.seal l : Action L X r).atom) t) (b : Val L X) :
    (⟪t⟫ ⊨[M] (symbols r).correlation (.inl l) b) ↔ (ctx r M w).row (.inl l) b := by
  have htM := past_mem hw htw
  have fr := frozen hb he htM hE hw htw (seal_self hb he htM hE)
  have h1 : (⟪t⟫ ⊨[M] (symbols r).correlation (.inl l) b) ↔ (ctx r M t).row (.inl l) b := Iff.rfl
  have h2 : Row (safeModel r M) (safeSymbols r M) w (.inl l) b ↔
      Row (safeModel r M) (safeSymbols r M) t (.inl l) b := by rw [fr]
  exact h1.trans ((row_iff (w := t)).symm.trans (h2.symm.trans row_iff))

/-- `Rep_d(l, v)` at a seal in view. -/
theorem rep_iff (hb : Executions B r M) (he : Env (budgetSymbols B r) M)
    (hw : w.time ⪯ M.history.val) (htw : t ≪ w) {d : Band} {l : L} {v : X} :
    (⟪t⟫ ⊨[M] repF B r d l v) ↔
      Matches ((Action.seal l : Action L X r).atom) t ∧
        RepAt M.learner B (ctx r M w) l t d v := by
  have htM := past_mem hw htw
  constructor
  · intro h
    obtain ⟨hs,hex⟩ := (Sat.and M t _ _).mp h
    have hE := (ofEvent_iff.mp hs).1
    obtain ⟨a,ha⟩ := sat_exL.mp hex
    obtain ⟨hc,hp⟩ := (Sat.and M t _ _).mp ha
    obtain ⟨e,het,hep,hband⟩ := (Sat.past M t _).mp hp
    exact ⟨hE,e,het,hep,a,(seal_row hb he hw htw hE _).mp hc,
      (band_iff (M.history.time_subset htM e het)).mp hband⟩
  · rintro ⟨hE,e,het,hep,a,hrow,hsup⟩
    refine (Sat.and M t _ _).mpr ⟨ofEvent_iff.mpr ⟨hE,htM⟩,sat_exL.mpr ⟨a,?_⟩⟩
    exact (Sat.and M t _ _).mpr ⟨(seal_row hb he hw htw hE _).mpr hrow,
      (Sat.past M t _).mpr ⟨e,het,hep,(band_iff (M.history.time_subset htM e het)).mpr hsup⟩⟩

/-- `NoHigh(l)` at a seal in view. -/
theorem noHigh_iff (hb : Executions B r M) (he : Env (budgetSymbols B r) M)
    (hw : w.time ⪯ M.history.val) (htw : t ≪ w) {l : L} :
    (⟪t⟫ ⊨[M] noHighF B r l) ↔
      Matches ((Action.seal l : Action L X r).atom) t ∧
        ∀ u, ¬ RepAt M.learner B (ctx r M w) l t .high u := by
  have htM := past_mem hw htw
  constructor
  · intro h
    obtain ⟨hs,hall⟩ := (Sat.and M t _ _).mp h
    have hE := (ofEvent_iff.mp hs).1
    refine ⟨hE,?_⟩
    rintro u ⟨e,het,hep,a,hrow,hsup⟩
    have himp := sat_allX.mp (sat_allL.mp hall a) u
    have hneg := (Sat.imp M t _ _).mp himp ((seal_row hb he hw htw hE _).mpr hrow)
    exact (Sat.not M t _).mp hneg ((Sat.past M t _).mpr
      ⟨e,het,hep,(band_iff (M.history.time_subset htM e het)).mpr hsup⟩)
  · rintro ⟨hE,hno⟩
    refine (Sat.and M t _ _).mpr ⟨ofEvent_iff.mpr ⟨hE,htM⟩,sat_allL.mpr fun a =>
      sat_allX.mpr fun u => (Sat.imp M t _ _).mpr fun hc => (Sat.not M t _).mpr fun hp => ?_⟩
    obtain ⟨e,het,hep,hband⟩ := (Sat.past M t _).mp hp
    exact hno u ⟨e,het,hep,a,(seal_row hb he hw htw hE _).mp hc,
      (band_iff (M.history.time_subset htM e het)).mp hband⟩

end atSeal

/-! ## The equivalence -/

section equivalence

variable {B : L → Nat} {r : Nat} {M : Model (Sig L X) P}
variable {w : World P (Sig L X).EventType}

/-- **`Handoff(l, v)` is `handoff`.** In models of the backward and environment
rules, the formula holds at a world exactly when some set of seals of `l` in
view there is a report set and nominates `v`. -/
theorem handoff_iff (hb : Executions B r M) (he : Env (budgetSymbols B r) M)
    (hw : w.time ⪯ M.history.val) {l : L} {v : X} :
    handoff M.learner B r (ctx r M w) l v ↔ (⟪w⟫ ⊨[M] handoffF B r l v) := by
  have ev {t : World P (Sig L X).EventType} (htw : t ≪ w)
      (hE : Matches ((Action.seal l : Action L X r).atom) t) : t ∈ (ctx r M w).evidence :=
    ⟨htw,fun hn => nomatch hn.symm.trans hE⟩
  rw [handoff_iff_seals]
  unfold handoffF nomHighF nomDirectF
  rw [Sat.or,Sat.and,Sat.and,sat_exL,sat_exL]
  apply or_congr
  · apply and_congr
    · apply exists_congr
      intro k
      rw [Sat.and]
      apply and_congr Iff.rfl
      exact cert_iff_has.trans (HBB4.cert_iff hw _ _).symm
    · constructor
      · rintro ⟨t,ht,hE,rep⟩
        exact observedAt_iff.mp ⟨t,ht.1,(rep_iff hb he hw ht.1).mpr ⟨hE,rep⟩⟩
      · intro h
        obtain ⟨t,htw,hsat⟩ := observedAt_iff.mpr h
        obtain ⟨hE,rep⟩ := (rep_iff hb he hw htw).mp hsat
        exact ⟨t,ev htw hE,hE,rep⟩
  · apply and_congr
    · apply exists_congr
      intro k
      rw [Sat.and]
      apply and_congr Iff.rfl
      rw [quorum_exists_iff]
      constructor
      · rintro ⟨Q,hQ,h⟩
        refine ⟨Q,hQ,fun q hq => ?_⟩
        obtain ⟨t,htq,ht,hE,hno⟩ := h q hq
        exact ⟨t,ht.1,htq,(noHigh_iff hb he hw ht.1).mpr ⟨hE,hno⟩⟩
      · rintro ⟨Q,hQ,h⟩
        refine ⟨Q,hQ,fun q hq => ?_⟩
        obtain ⟨t,htw,htq,hsat⟩ := h q hq
        obtain ⟨hE,hno⟩ := (noHigh_iff hb he hw htw).mp hsat
        exact ⟨t,htq,ev htw hE,hE,hno⟩
    · constructor
      · rintro ⟨t,ht,hE,hno,rep⟩
        exact observedAt_iff.mp ⟨t,ht.1,(Sat.and M t _ _).mpr
          ⟨(noHigh_iff hb he hw ht.1).mpr ⟨hE,hno⟩,(rep_iff hb he hw ht.1).mpr ⟨hE,rep⟩⟩⟩
      · intro h
        obtain ⟨t,htw,hsat⟩ := observedAt_iff.mpr h
        obtain ⟨h1,h2⟩ := (Sat.and M t _ _).mp hsat
        obtain ⟨hE,hno⟩ := (noHigh_iff hb he hw htw).mp h1
        exact ⟨t,ev htw hE,hE,hno,((rep_iff hb he hw htw).mp h2).2⟩

/-- `handoff` persists along a participant's events: rows are frozen once a
seal of `l` is in view. -/
theorem handoff_mono (hb : Executions B r M) (he : Env (budgetSymbols B r) M)
    {u t : World P (Sig L X).EventType} (hu : u ∈ M.history.val) (ht : t.time ⪯ M.history.val)
    (hut : u ≪ t) {l : L} {v : X} (h : handoff M.learner B r (ctx r M u) l v) :
    handoff M.learner B r (ctx r M t) l v := by
  obtain ⟨R,hR,⟨k,hk,Q,hQ,sg⟩,nom⟩ := h
  obtain ⟨q,hq,_⟩ := (M.learner (.inl k)).pairwiseInter hQ hQ
  obtain ⟨s,_,hsR⟩ := sg q hq
  have hsu := (hR s hsR).1.1
  have hsE := (hR s hsR).2
  have hsM := M.history.time_subset hu s hsu
  have hu' := M.time_le_of_mem hu
  have ru := frozen hb he hsM hsE hu' hsu (seal_self hb he hsM hsE)
  have rt := frozen hb he hsM hsE ht (accessible_trans ht hsu hut) (seal_self hb he hsM hsE)
  have same (a : L) : (ctx r M u).row (.inl l) (.inl a) ↔ (ctx r M t).row (.inl l) (.inl a) := by
    have e : Row (safeModel r M) (safeSymbols r M) u (.inl l) (.inl a) ↔
        Row (safeModel r M) (safeSymbols r M) t (.inl l) (.inl a) := by rw [ru,rt]
    exact row_iff.symm.trans (e.trans row_iff)
  refine ⟨R,fun t' ht' => ⟨⟨accessible_trans ht (hR t' ht').1.1 hut,(hR t' ht').1.2⟩,(hR t' ht').2⟩,
    ⟨k,(same k).mp hk,Q,hQ,sg⟩,?_⟩
  rcases nom with h | ⟨hno,h⟩
  · exact Or.inl ((reports_congr same).mp h)
  · exact Or.inr ⟨fun x hx => hno x ((reports_congr same).mpr hx),(reports_congr same).mp h⟩

end equivalence

end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Simple
