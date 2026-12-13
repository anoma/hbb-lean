import ModalDistribution.LowerBound.Recovery.SimpleRecoveryRecovery
import ModalDistribution.LowerBound.Recovery.SimpleRecoveryHandoff
import ModalDistribution.LowerBound.HBB4Analysis.LocalModal

/-!
# The forward rules of the simplified recovery protocol, stated with `↕` and `⇕`

`SimpleRecoveryProtocol.lean` asks the obligations at a participant's last
event (`Fair`). This file states them without mentioning a last event, using
`↕` (at some tuple of mine), `⇕` (at every tuple of mine), `♢↓` and `□↓`.

Each atom of a permission is read over everything the participant ever sees
and does:

* "I have seen `E`" becomes `↕♢↓E`, and "I have seen a `k`-quorum of `E`"
  becomes `↕□↓[k]E`;
* "`l ⋈ l'`" becomes `⇕(l ⋈ l')`;
* "I have done `E`" becomes `↕E`;
* "`Handoff(l, v)`", a formula by `SimpleRecoveryHandoff.lean`, becomes `↕Handoff(l, v)`.

`ModalForward` is the resulting set of rules. `modal_iff` proves that, in
models of `ThyLive` and the environment rules, they say exactly that at every
last tuple of a live participant, null or not, every enabled action has been
done. The liveness theorems are then proved from the modal rules, and every
fair execution of the protocol is shown to satisfy them.
-/

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Simple.Modal

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open FrozenRecovery (Band)
open FrozenRecovery.Concrete (Matches signs echoRoot)
open HeterogeneousRecovery.Concrete (Support)
open HeterogeneousRecovery.Concrete.Progress (Live live_signer)
open FrozenRecovery (Row)
open FrozenRecovery.Concrete (safeSymbols safeModel GoodCase)
open HeterogeneousRecovery.Concrete (rankCeiling LocalEnvStable)
open scoped Formula PreHistory

variable {P L X : Type} [Nonempty P] {B : L → Nat} {r : Nat} {M : Model (Sig L X) P}

/-! ## The rules -/

/-- `Free_n(l, v)` over everything the participant ever sees and does:
`VoteNE` and `VoteSeal` permit it to cast `Vote_n(l, v)`. -/
def FreeEver (r : Nat) (M : Model (Sig L X) P) (w : World P (Sig L X).EventType)
    (l : L) (v : X) (n : Nat) : Prop :=
  (∀ (b : L) (u : X), (⟪w⟫ ⊨[M] ↕ᶠ ((symbols r).vote (.inl b) (.inr u) n)) →
    (⟪w⟫ ⊨[M] ⇕ᶠ ((symbols r).correlation (.inl l) (.inl b))) → u ≠ v →
    ∃ (c : L) (m : Nat), n < m ∧ (⟪w⟫ ⊨[M] ⇕ᶠ ((symbols r).correlation (.inl l) (.inl c))) ∧
      (⟪w⟫ ⊨[M] ↕ᶠ (♢ᶠ↓[[]] ((symbols r).vote (.inl c) (.inr v) m)))) ∧
  ∀ c : L, (⟪w⟫ ⊨[M] ⇕ᶠ ((symbols r).correlation (.inl l) (.inl c))) →
    ¬ (⟪w⟫ ⊨[M] ↕ᶠ (Formula.ofEvent ((Action.seal c : Action L X r).atom)))

/-- `Conflict(l)` over everything the participant ever sees. -/
def ConflictEver (B : L → Nat) (r : Nat) (M : Model (Sig L X) P)
    (w : World P (Sig L X).EventType) (l : L) : Prop :=
  ∃ (b c : L) (v u : X) (n m : Nat),
    (⟪w⟫ ⊨[M] ⇕ᶠ ((symbols r).correlation (.inl l) (.inl b))) ∧
    (⟪w⟫ ⊨[M] ⇕ᶠ ((symbols r).correlation (.inl l) (.inl c))) ∧ v ≠ u ∧
    rk B l ≤ n ∧ rk B l ≤ m ∧
    (⟪w⟫ ⊨[M] ↕ᶠ (♢ᶠ↓[[]] ((symbols r).vote (.inl b) (.inr v) n))) ∧
    (⟪w⟫ ⊨[M] ↕ᶠ (♢ᶠ↓[[]] ((symbols r).vote (.inl c) (.inr u) m)))

/-- The forward rules, with `↕` and `⇕` only. Each is asserted of a participant
that is live at some tuple. No rule mentions a last tuple or the end of time. -/
structure ModalForward (B : L → Nat) (r : Nat) (M : Model (Sig L X) P) : Prop where
  /-- `Echo!`: `↕♢↓Propose(v) ⇒ ∃ v'. ↕Echo(v')`. -/
  echo! : ∀ {w}, w.time ⪯ M.history.val → (⟪w⟫ ⊨[M] ↕ᶠ (symbols r).live) → ∀ {v : X},
    (⟪w⟫ ⊨[M] ↕ᶠ (♢ᶠ↓[[]] ((symbols r).propose (.inr v)))) →
    ∃ u : X, ⟪w⟫ ⊨[M] ↕ᶠ ((symbols r).echo (.inr u))
  /-- `Vote0!`:
  `(↕□↓[l]Echo(v) ∨ ∃ l' m. ⇕(l ⋈ l') ∧ ↕♢↓Vote_m(l', v)) ⇒ FreeEver_0(l, v) ⇒ ↕Vote_0(l, v)`. -/
  vote0! : ∀ {w}, w.time ⪯ M.history.val → (⟪w⟫ ⊨[M] ↕ᶠ (symbols r).live) → ∀ {l : L} {v : X},
    ((⟪w⟫ ⊨[M] ↕ᶠ ((symbols r).echoCertificate (.inl l) (.inr v))) ∨
      ∃ (b : L) (m : Nat), (⟪w⟫ ⊨[M] ⇕ᶠ ((symbols r).correlation (.inl l) (.inl b))) ∧
        (⟪w⟫ ⊨[M] ↕ᶠ (♢ᶠ↓[[]] ((symbols r).vote (.inl b) (.inr v) m)))) →
    FreeEver r M w l v 0 → (⟪w⟫ ⊨[M] ↕ᶠ ((symbols r).vote (.inl l) (.inr v) 0))
  /-- `VoteN!`, for `n ≤ r`:
  `↕□↓[l]Vote_n(l, v) ⇒ FreeEver_{n+1}(l, v) ⇒ ↕Vote_{n+1}(l, v)`. -/
  voteN! : ∀ {w}, w.time ⪯ M.history.val → (⟪w⟫ ⊨[M] ↕ᶠ (symbols r).live) →
    ∀ {l : L} {v : X} {n : Nat}, n ≤ r →
    (⟪w⟫ ⊨[M] ↕ᶠ ((symbols r).voteCertificate (.inl l) (.inr v) n)) →
    FreeEver r M w l v (n+1) → (⟪w⟫ ⊨[M] ↕ᶠ ((symbols r).vote (.inl l) (.inr v) (n+1)))
  /-- `Seal!`: `ConflictEver(l) ⇒ ↕Seal(l)`. -/
  seal! : ∀ {w}, w.time ⪯ M.history.val → (⟪w⟫ ⊨[M] ↕ᶠ (symbols r).live) → ∀ {l : L},
    ConflictEver B r M w l →
    (⟪w⟫ ⊨[M] ↕ᶠ (Formula.ofEvent ((Action.seal l : Action L X r).atom)))
  /-- `EchoR!`:
  `↕Handoff(l, v) ⇒ (∀ l' v'. ⇕(l ⋈ l') ⇒ ↕EchoR(l', v') ⇒ v = v') ⇒ ∃ v'. ↕EchoR(l, v')`. -/
  echoR! : ∀ {w}, w.time ⪯ M.history.val → (⟪w⟫ ⊨[M] ↕ᶠ (symbols r).live) → ∀ {l : L} {v : X},
    (⟪w⟫ ⊨[M] ↕ᶠ (handoffF B r l v)) →
    (∀ (c : L) (u : X), (⟪w⟫ ⊨[M] ⇕ᶠ ((symbols r).correlation (.inl l) (.inl c))) →
      (⟪w⟫ ⊨[M] ↕ᶠ (Formula.ofEvent ((Action.echoR c u : Action L X r).atom))) → v = u) →
    ∃ u : X, ⟪w⟫ ⊨[M] ↕ᶠ (Formula.ofEvent ((Action.echoR l u : Action L X r).atom))
  /-- `ReadyR!`: `⇕(l ⋈ l') ⇒ ↕□↓[l']EchoR(l, v) ⇒ ↕ReadyR(l, v)`. -/
  readyR! : ∀ {w}, w.time ⪯ M.history.val → (⟪w⟫ ⊨[M] ↕ᶠ (symbols r).live) → ∀ {l k : L} {v : X},
    (⟪w⟫ ⊨[M] ⇕ᶠ ((symbols r).correlation (.inl l) (.inl k))) →
    (⟪w⟫ ⊨[M] ↕ᶠ (□ᶠ↓[[.inl k]] (Formula.ofEvent ((Action.echoR l v : Action L X r).atom)))) →
    (⟪w⟫ ⊨[M] ↕ᶠ (Formula.ofEvent ((Action.readyR l v : Action L X r).atom)))
  /-- `DeliverSlow!`, from a quorum of direct votes. -/
  deliverDirect! : ∀ {w}, w.time ⪯ M.history.val → (⟪w⟫ ⊨[M] ↕ᶠ (symbols r).live) →
    ∀ {l : L} {v : X},
    (⟪w⟫ ⊨[M] ↕ᶠ (□ᶠ↓[[.inl l]] ((symbols r).vote (.inl l) (.inr v) (rk B l) ∧ᶠ
      (symbols r).echoCertificate (.inl l) (.inr v)))) →
    (⟪w⟫ ⊨[M] ↕ᶠ ((symbols r).deliverSlow (.inl l) (.inr v)))
  /-- `DeliverSlow!`, from a quorum of high votes. -/
  deliverHigh! : ∀ {w}, w.time ⪯ M.history.val → (⟪w⟫ ⊨[M] ↕ᶠ (symbols r).live) →
    ∀ {l : L} {v : X},
    (⟪w⟫ ⊨[M] ↕ᶠ ((symbols r).voteCertificate (.inl l) (.inr v) (rk B l+1))) →
    (⟪w⟫ ⊨[M] ↕ᶠ ((symbols r).deliverSlow (.inl l) (.inr v)))
  /-- `DeliverSlow!`, from a quorum of recovery readies:
  `⇕(l ⋈ l') ⇒ ⇕(l ⋈ l'') ⇒ ↕□↓[l'']ReadyR(l', v) ⇒ ↕DeliverSlow(l, v)`. -/
  deliverRecovery! : ∀ {w}, w.time ⪯ M.history.val → (⟪w⟫ ⊨[M] ↕ᶠ (symbols r).live) →
    ∀ {l c k : L} {v : X},
    (⟪w⟫ ⊨[M] ⇕ᶠ ((symbols r).correlation (.inl l) (.inl c))) →
    (⟪w⟫ ⊨[M] ⇕ᶠ ((symbols r).correlation (.inl l) (.inl k))) →
    (⟪w⟫ ⊨[M] ↕ᶠ (□ᶠ↓[[.inl k]] (Formula.ofEvent ((Action.readyR c v : Action L X r).atom)))) →
    (⟪w⟫ ⊨[M] ↕ᶠ ((symbols r).deliverSlow (.inl l) (.inr v)))
  /-- `DeliverFast!`: `↕□[](seq ⇒ ↓Echo(v)) ⇒ ↕DeliverFast(l, v)`. -/
  deliverFast! : ∀ {w}, w.time ⪯ M.history.val → (⟪w⟫ ⊨[M] ↕ᶠ (symbols r).live) →
    ∀ {l : L} {v : X}, (⟪w⟫ ⊨[M] ↕ᶠ ((symbols r).seqEchoes (.inr v))) →
    (⟪w⟫ ⊨[M] ↕ᶠ ((symbols r).deliverFast (.inl l) (.inr v)))

/-- The obligations at a last tuple, null or not: every action enabled there
has been done, where the participant's own actions are all it has ever done. -/
def LastForward (B : L → Nat) (r : Nat) (M : Model (Sig L X) P) : Prop :=
  ∀ t, Local.Terminal M t → (⟪t⟫ ⊨[M] (symbols r).live) → ∀ a : Action L X r,
    EnabledBy M.learner B (Did M.history t.place)
      (view (corrOf (symbols r).toBase M) t.place t.time) a → Present M.history t.place a

/-! ## The atoms at a last tuple -/

section atoms

variable {t w : World P (Sig L X).EventType}

theorem row_atom (he : Env (budgetSymbols B r) M) (ht : Local.Terminal M t)
    (hw : w.place = t.place) {a b : Val L X} :
    (⟪w⟫ ⊨[M] ⇕ᶠ ((symbols r).correlation a b)) ↔
      (view (corrOf (symbols r).toBase M) t.place t.time).row a b :=
  Local.everytime_correlation_iff (σ := budgetSymbols B r) he.1 ht hw

theorem seen_atom (ht : Local.Terminal M t) (hw : w.place = t.place)
    {E : (Sig L X).EventType} :
    (⟪w⟫ ⊨[M] ↕ᶠ (♢ᶠ↓[[]] (Formula.ofEvent E))) ↔
      Seen (view (corrOf (symbols r).toBase M) t.place t.time) E := by
  rw [Local.sometime_observed_iff ht hw]
  constructor
  · rintro ⟨e,he,hE⟩
    exact seen_iff.mpr ⟨e,he,(ofEvent_iff.mp hE).1⟩
  · intro h
    obtain ⟨e,he,hE⟩ := seen_iff.mp h
    exact ⟨e,he,ofEvent_iff.mpr ⟨hE,M.history.time_subset ht.1 e he⟩⟩

theorem box_atom (ht : Local.Terminal M t) (hw : w.place = t.place)
    {a : Val L X} {φ : Formula (Sig L X)} :
    (⟪w⟫ ⊨[M] ↕ᶠ (□ᶠ↓[[a]] φ)) ↔ (⟪t⟫ ⊨[M] □ᶠ↓[[a]] φ) := by
  constructor
  · intro h
    obtain ⟨u,hu,hup,hc⟩ := (Sat.sometime M w _).mp h
    exact Local.certificate_at_terminal ht.1 (ht.2 u hu (hup.trans hw)) hc
  · intro h
    exact (Sat.sometime M w _).mpr ⟨t,ht.1,hw.symm,h⟩

theorem cert_atom (ht : Local.Terminal M t) (hw : w.place = t.place)
    {a : Val L X} {E : (Sig L X).EventType} :
    (⟪w⟫ ⊨[M] ↕ᶠ (□ᶠ↓[[a]] (Formula.ofEvent E))) ↔
      Cert M.learner (view (corrOf (symbols r).toBase M) t.place t.time) a E := by
  rw [box_atom ht hw,HBB4.cert_iff (M.time_le_of_mem ht.1) a E]
  exact cert_iff_has.symm

theorem did_atom (hw : w.place = t.place) {E : (Sig L X).EventType} :
    (⟪w⟫ ⊨[M] ↕ᶠ (Formula.ofEvent E)) ↔ Did M.history t.place E := by
  rw [Sat.sometime]
  constructor
  · rintro ⟨u,hu,hup,hE⟩
    exact ⟨u,hu,hup.trans hw,(ofEvent_iff.mp hE).1⟩
  · rintro ⟨e,he,hp,hE⟩
    exact ⟨e,he,hp.trans hw.symm,ofEvent_iff.mpr ⟨hE,he⟩⟩

theorem fast_atom (ht : Local.Terminal M t) (hw : w.place = t.place) {v : Val L X} :
    (⟪w⟫ ⊨[M] ↕ᶠ ((symbols r).seqEchoes v)) ↔
      ∀ q, (view (corrOf (symbols r).toBase M) t.place t.time).sequential q →
        Own (view (corrOf (symbols r).toBase M) t.place t.time) q ⟨.echo,[v]⟩ := by
  constructor
  · intro h q hq
    obtain ⟨u,hu,hup,hE⟩ := (Sat.sometime M w _).mp h
    have hterm : SequentialEchoes M (symbols r) t v := by
      rcases ht.2 u hu (hup.trans hw) with hlt | rfl
      · exact sequentialEchoes_lift (M.time_le_of_mem ht.1) hlt (sequentialEchoes_iff.mp hE)
      · exact sequentialEchoes_iff.mp hE
    obtain ⟨e,he',heq,hEe⟩ := hterm q hq
    exact own_iff.mpr ⟨e,he',heq,(ofEvent_iff.mp hEe).1⟩
  · intro h
    refine (Sat.sometime M w _).mpr ⟨t,ht.1,hw.symm,sequentialEchoes_iff.mpr fun q hq => ?_⟩
    obtain ⟨e,he',heq,hE⟩ := own_iff.mp (h q hq)
    exact ⟨e,he',heq,ofEvent_iff.mpr ⟨hE,M.history.time_subset ht.1 e he'⟩⟩

theorem direct_atom (ht : Local.Terminal M t) (hw : w.place = t.place) {l : L} {v : X} :
    (⟪w⟫ ⊨[M] ↕ᶠ (□ᶠ↓[[.inl l]] ((symbols r).vote (.inl l) (.inr v) (rk B l) ∧ᶠ
        (symbols r).echoCertificate (.inl l) (.inr v)))) ↔
      signs M.learner (.inl l) (fun e =>
        e ∈ (view (corrOf (symbols r).toBase M) t.place t.time).evidence ∧
          Support M.learner (vrk B) .direct (.inl l) (.inr v) e) := by
  rw [box_atom ht hw,quorum_exists_iff]
  constructor
  · rintro ⟨Q,hQ,h⟩
    refine ⟨Q,hQ,fun p hp => ?_⟩
    obtain ⟨u,hu,hup,hs⟩ := h p hp
    obtain ⟨hv,hc⟩ := (Sat.and M u _ _).mp hs
    have huM := M.history.time_subset ht.1 u hu
    obtain ⟨hE,_⟩ := ofEvent_iff.mp hv
    refine ⟨u,hup,⟨hu,fun hn => nomatch hn.symm.trans hE⟩,hE,?_⟩
    obtain ⟨U,hU,hh⟩ := (HBB4.cert_iff (M.time_le_of_mem huM) _ _).mp hc
    exact ⟨U,hU,fun q hq => by
      obtain ⟨e,he,hep,heE⟩ := hh q hq
      exact ⟨e,hep,he,heE⟩⟩
  · rintro ⟨Q,hQ,h⟩
    refine ⟨Q,hQ,fun p hp => ?_⟩
    obtain ⟨u,hup,hu,hE,U,hU,hh⟩ := h p hp
    have huM := M.history.time_subset ht.1 u hu.1
    refine ⟨u,hu.1,hup,Sat.and_intro M u (ofEvent_iff.mpr ⟨hE,huM⟩) ?_⟩
    exact (HBB4.cert_iff (M.time_le_of_mem huM) _ _).mpr ⟨U,hU,fun q hq => by
      obtain ⟨e,hep,he,heE⟩ := hh q hq
      exact ⟨e,he,hep,heE⟩⟩

/-- `↕Handoff(l, v)` is `handoff` at the last tuple. -/
theorem handoff_atom (hb : Executions B r M) (he : Env (budgetSymbols B r) M)
    (ht : Local.Terminal M t) (hw : w.place = t.place) {l : L} {v : X} :
    (⟪w⟫ ⊨[M] ↕ᶠ (handoffF B r l v)) ↔
      handoff M.learner B r (view (corrOf (symbols r).toBase M) t.place t.time) l v := by
  have htle := M.time_le_of_mem ht.1
  constructor
  · intro h
    obtain ⟨u,hu,hup,hs⟩ := (Sat.sometime M w _).mp h
    have hu' := (handoff_iff hb he (M.time_le_of_mem hu)).mpr hs
    rcases ht.2 u hu (hup.trans hw) with hlt | rfl
    · exact handoff_mono hb he hu htle hlt hu'
    · exact hu'
  · intro h
    exact (Sat.sometime M w _).mpr ⟨t,ht.1,hw.symm,(handoff_iff hb he htle).mp h⟩

theorem free_atom (he : Env (budgetSymbols B r) M) (ht : Local.Terminal M t)
    (hw : w.place = t.place) {l : L} {v : X} {n : Nat} :
    FreeEver r M w l v n ↔
      ((∀ (b : L) (u : X), Did M.history t.place ⟨.vote n,[.inl b,.inr u]⟩ →
          (view (corrOf (symbols r).toBase M) t.place t.time).row (.inl l) (.inl b) → u ≠ v →
          ∃ (c : L) (m : Nat), n < m ∧
            (view (corrOf (symbols r).toBase M) t.place t.time).row (.inl l) (.inl c) ∧
            Seen (view (corrOf (symbols r).toBase M) t.place t.time) ⟨.vote m,[.inl c,.inr v]⟩) ∧
        ∀ c : L, (view (corrOf (symbols r).toBase M) t.place t.time).row (.inl l) (.inl c) →
          ¬ Did M.history t.place ((Action.seal c : Action L X r).atom)) := by
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨fun b u hd hr hne => ?_,
      fun c hr hd => h2 c ((row_atom he ht hw).mpr hr) ((did_atom hw).mpr hd)⟩
    obtain ⟨c,m,hm,hc,hs⟩ := h1 b u ((did_atom hw).mpr hd) ((row_atom he ht hw).mpr hr) hne
    exact ⟨c,m,hm,(row_atom he ht hw).mp hc,(seen_atom ht hw).mp hs⟩
  · rintro ⟨h1,h2⟩
    refine ⟨fun b u hd hr hne => ?_,
      fun c hr hd => h2 c ((row_atom he ht hw).mp hr) ((did_atom hw).mp hd)⟩
    obtain ⟨c,m,hm,hc,hs⟩ := h1 b u ((did_atom hw).mp hd) ((row_atom he ht hw).mp hr) hne
    exact ⟨c,m,hm,(row_atom he ht hw).mpr hc,(seen_atom ht hw).mpr hs⟩

end atoms

/-! ## Equivalence with the obligations at a last tuple -/

/-- A participant that is live at some tuple has a last tuple, and is live there. -/
theorem terminal_of_live (hLive : M ⊨ᵀ ThyLive (symbols r).liveSymb)
    {w : World P (Sig L X).EventType} (hs : ⟪w⟫ ⊨[M] ↕ᶠ (symbols r).live) :
    ∃ t, Local.Terminal M t ∧ w.place = t.place ∧ (⟪t⟫ ⊨[M] (symbols r).live) := by
  obtain ⟨t₀,ht₀,htp,hl⟩ := (Sat.sometime M w _).mp hs
  obtain ⟨_,t,_,hterm,hp,_,hlt⟩ := Local.terminal_of_sometime_live (σ := symbols r)
    (φ := (symbols r).live) hLive
    ((Sat.sometime M w _).mpr ⟨t₀,ht₀,htp,Sat.and_intro M t₀ hl hl⟩)
  exact ⟨t,hterm,hp,hlt⟩

/-- **The modal rules are the obligations at the last tuple.** In models of
`ThyLive` and the environment rules, the rules stated with `↕` and `⇕` hold
exactly when, at every last tuple of a live participant, every enabled action
has been done. -/
theorem modal_iff (hb : Executions B r M) (hLive : M ⊨ᵀ ThyLive (symbols r).liveSymb)
    (he : Env (budgetSymbols B r) M) : ModalForward B r M ↔ LastForward B r M := by
  constructor
  · intro h t ht hlive a hen
    have hw := M.time_le_of_mem ht.1
    have hl : ⟪t⟫ ⊨[M] ↕ᶠ (symbols r).live := (Sat.sometime M t _).mpr ⟨t,ht.1,rfl,hlive⟩
    have eq : t.place = t.place := rfl
    cases a with
    | echo v =>
      obtain ⟨⟨hseen,_⟩,hnone⟩ := hen
      obtain ⟨u,hu⟩ := h.echo! hw hl ((seen_atom ht eq).mpr hseen)
      exact (hnone u ((did_atom eq).mp hu)).elim
    | vote l v n =>
      obtain ⟨k,hk⟩ := n
      obtain ⟨⟨base,free⟩,_⟩ := hen
      cases k with
      | zero =>
        refine (did_atom eq).mp (h.vote0! hw hl ?_ ((free_atom he ht eq).mpr free))
        rcases base with c | ⟨b,m,hb,hs⟩
        · exact Or.inl ((cert_atom ht eq).mpr c)
        · exact Or.inr ⟨b,m,(row_atom he ht eq).mpr hb,(seen_atom ht eq).mpr hs⟩
      | succ k =>
        exact (did_atom eq).mp (h.voteN! hw hl (by omega) ((cert_atom ht eq).mpr base)
          ((free_atom he ht eq).mpr free))
    | «seal» l =>
      obtain ⟨⟨b,c,v,u,n,m,hb,hc,hne,hn,hm,hv,hu⟩,_⟩ := hen
      exact (did_atom eq).mp (h.seal! hw hl ⟨b,c,v,u,n,m,(row_atom he ht eq).mpr hb,
        (row_atom he ht eq).mpr hc,hne,hn,hm,(seen_atom ht eq).mpr hv,(seen_atom ht eq).mpr hu⟩)
    | echoR l v =>
      obtain ⟨⟨hh,hex⟩,hnone⟩ := hen
      obtain ⟨u,hu⟩ := h.echoR! hw hl ((handoff_atom hb he ht eq).mpr hh)
        (fun c u hr hd => hex c u ((row_atom he ht eq).mp hr) ((did_atom eq).mp hd))
      exact (hnone u ((did_atom eq).mp hu)).elim
    | readyR l v =>
      obtain ⟨⟨k,hk,hc⟩,_⟩ := hen
      exact (did_atom eq).mp (h.readyR! hw hl ((row_atom he ht eq).mpr hk)
        ((cert_atom ht eq).mpr hc))
    | fast l v =>
      exact (did_atom eq).mp (h.deliverFast! hw hl ((fast_atom ht eq).mpr hen.1))
    | deliver l v =>
      obtain ⟨hperm,_⟩ := hen
      rcases hperm with ⟨d,hs⟩ | ⟨c,k,hc,hk,hcert⟩
      · cases d with
        | direct => exact (did_atom eq).mp (h.deliverDirect! hw hl ((direct_atom ht eq).mpr hs))
        | high => exact (did_atom eq).mp (h.deliverHigh! hw hl ((cert_atom ht eq).mpr hs))
      · exact (did_atom eq).mp (h.deliverRecovery! hw hl ((row_atom he ht eq).mpr hc)
          ((row_atom he ht eq).mpr hk) ((cert_atom ht eq).mpr hcert))
  · intro h
    constructor
    · intro w _ hl v hs
      obtain ⟨t,ht,hw,hlt⟩ := terminal_of_live hLive hl
      by_cases had : ∃ u : X, Did M.history t.place ⟨.echo,[.inr u]⟩
      · obtain ⟨u,hu⟩ := had
        exact ⟨u,(did_atom hw).mpr hu⟩
      · exact ⟨v,(did_atom hw).mpr (h t ht hlt (.echo v)
          ⟨⟨(seen_atom ht hw).mp hs,fun u hu => (had ⟨u,hu⟩).elim⟩,fun u hu => had ⟨u,hu⟩⟩)⟩
    · intro w _ hl l v base free
      obtain ⟨t,ht,hw,hlt⟩ := terminal_of_live hLive hl
      refine (did_atom hw).mpr (h t ht hlt (.vote l v ⟨0,by omega⟩)
        ⟨⟨?_,(free_atom he ht hw).mp free⟩,trivial⟩)
      rcases base with c | ⟨b,m,hb,hs⟩
      · exact Or.inl ((cert_atom ht hw).mp c)
      · exact Or.inr ⟨b,m,(row_atom he ht hw).mp hb,(seen_atom ht hw).mp hs⟩
    · intro w _ hl l v n hn cert free
      obtain ⟨t,ht,hw,hlt⟩ := terminal_of_live hLive hl
      exact (did_atom hw).mpr (h t ht hlt (.vote l v ⟨n+1,by omega⟩)
        ⟨⟨(cert_atom ht hw).mp cert,(free_atom he ht hw).mp free⟩,trivial⟩)
    · rintro w _ hl l ⟨b,c,v,u,n,m,hb,hc,hne,hn,hm,hv,hu⟩
      obtain ⟨t,ht,hw,hlt⟩ := terminal_of_live hLive hl
      exact (did_atom hw).mpr (h t ht hlt (.seal l) ⟨⟨b,c,v,u,n,m,(row_atom he ht hw).mp hb,
        (row_atom he ht hw).mp hc,hne,hn,hm,(seen_atom ht hw).mp hv,(seen_atom ht hw).mp hu⟩,trivial⟩)
    · intro w _ hl l v hh hex
      obtain ⟨t,ht,hw,hlt⟩ := terminal_of_live hLive hl
      by_cases had : ∃ u : X, Did M.history t.place ((Action.echoR l u : Action L X r).atom)
      · obtain ⟨u,hu⟩ := had
        exact ⟨u,(did_atom hw).mpr hu⟩
      · exact ⟨v,(did_atom hw).mpr (h t ht hlt (.echoR l v)
          ⟨⟨(handoff_atom hb he ht hw).mp hh,
            fun c u hr hd => hex c u ((row_atom he ht hw).mpr hr) ((did_atom hw).mpr hd)⟩,
            fun u hu => had ⟨u,hu⟩⟩)⟩
    · intro w _ hl l k v hk hc
      obtain ⟨t,ht,hw,hlt⟩ := terminal_of_live hLive hl
      exact (did_atom hw).mpr (h t ht hlt (.readyR l v)
        ⟨⟨k,(row_atom he ht hw).mp hk,(cert_atom ht hw).mp hc⟩,trivial⟩)
    · intro w _ hl l v hs
      obtain ⟨t,ht,hw,hlt⟩ := terminal_of_live hLive hl
      exact (did_atom hw).mpr (h t ht hlt (.deliver l v)
        ⟨Or.inl ⟨.direct,(direct_atom ht hw).mp hs⟩,trivial⟩)
    · intro w _ hl l v hs
      obtain ⟨t,ht,hw,hlt⟩ := terminal_of_live hLive hl
      exact (did_atom hw).mpr (h t ht hlt (.deliver l v)
        ⟨Or.inl ⟨.high,(cert_atom ht hw).mp hs⟩,trivial⟩)
    · intro w _ hl l c k v hc hk hcert
      obtain ⟨t,ht,hw,hlt⟩ := terminal_of_live hLive hl
      exact (did_atom hw).mpr (h t ht hlt (.deliver l v)
        ⟨Or.inr ⟨c,k,(row_atom he ht hw).mp hc,(row_atom he ht hw).mp hk,
          (cert_atom ht hw).mp hcert⟩,trivial⟩)
    · intro w _ hl l v hs
      obtain ⟨t,ht,hw,hlt⟩ := terminal_of_live hLive hl
      exact (did_atom hw).mpr (h t ht hlt (.fast l v) ⟨(fast_atom ht hw).mp hs,trivial⟩)

/-! ## From the modal rules to the liveness theorems -/

/-- The obligations at last tuples, for participants that have a tuple at all. -/
theorem saturated_of_last (hLive : M ⊨ᵀ ThyLive (symbols r).liveSymb) (h : LastForward B r M)
    (hev : ∀ p, Live r M p → ∃ e ∈ M.history.val, e.place = p) : Saturated B r M := by
  refine ⟨hLive,fun p hp => ?_⟩
  obtain ⟨e,he,hep⟩ := hev p hp
  obtain ⟨t,ht,htp,_⟩ := Local.exists_terminal
    (Local.sequential_of_live (σ := symbols r) hLive hp) he hep
  subst htp
  exact ⟨t,ht.1,rfl,ht.2,h t ht (live_at_event hLive hp ht.1 rfl)⟩

/-- A participant has at most one last tuple. -/
theorem last_unique {t t' : World P (Sig L X).EventType} (ht : Local.Terminal M t)
    (ht' : t' ∈ M.history.val) (hp : t'.place = t.place)
    (hmax : ∀ u ∈ M.history.val, u.place = t.place → u ≪ t' ∨ u = t') : t' = t := by
  rcases ht.2 t' ht' hp with h1 | h1
  · rcases hmax t ht.1 rfl with h2 | h2
    · exact absurd (PreHistory.height_lt_of_accessible h1)
        (Nat.lt_asymm (PreHistory.height_lt_of_accessible h2))
    · exact h2.symm
  · exact h1

theorem last_of_saturated (hs : Saturated B r M) : LastForward B r M := by
  intro t ht hlive a hen
  have hEnd := Sat.iff_mp M t (thyLive_liveAlways hs.1 (M.time_le_of_mem ht.1)) hlive
  have hp : Live r M t.place := (Sat.atEnd M t _).mp hEnd
  obtain ⟨t',ht'M,ht'p,hmax,hob⟩ := hs.2 t.place hp
  have e := last_unique ht ht'M ht'p hmax
  subst e
  exact hob a hen

/-- **Fair executions satisfy the modal rules.** -/
theorem modal_of_fair (hb : Executions B r M) (hf : Fair B r M) (he : Env (budgetSymbols B r) M) :
    ModalForward B r M :=
  (modal_iff hb hf.1 he).mpr (last_of_saturated (Fair.saturated hf))

/-- If a live participant has seen `E`, every live participant has a tuple. -/
theorem event_of_seen (hLive : M ⊨ᵀ ThyLive (symbols r).liveSymb) {E : (Sig L X).EventType}
    (h : ∃ e ∈ M.history.val, (⟪e⟫ ⊨[M] (symbols r).live) ∧ ObservedAt M e (Formula.ofEvent E))
    {p : P} (hp : Live r M p) : ∃ t ∈ M.history.val, t.place = p := by
  obtain ⟨e,he,hl,ho⟩ := h
  have evt : ⟪finalWorld M p⟫ ⊨[M] ♢ᶠ↓[[]] ((symbols r).live ∧ᶠ ♢ᶠ↓[[]] (Formula.ofEvent E)) :=
    observedAt_iff.mp ⟨e,he,Sat.and_intro M e hl (observedAt_iff.mp ho)⟩
  have hk := knowledgeDiamond_sometime_at_end_formula (M := M) (hTheory := hLive)
    (hAllowed := .known _) (hLive := hp) (hEvent := evt)
  obtain ⟨t,ht,htp,_⟩ := (Sat.sometime ..).mp hk
  exact ⟨t,ht,htp⟩

/-- If a live participant has done `E`, every live participant has a tuple. -/
theorem event_of_occurs (hLive : M ⊨ᵀ ThyLive (symbols r).liveSymb) {q : P} (hq : Live r M q)
    {E : (Sig L X).EventType} (hE : OccursAt M q (Formula.ofEvent E))
    {p : P} (hp : Live r M p) : ∃ t ∈ M.history.val, t.place = p := by
  obtain ⟨s,hs,hsq,hsE⟩ := hE
  have evt : ⟪finalWorld M p⟫ ⊨[M] ♢ᶠ↓[[]] ((symbols r).live ∧ᶠ Formula.ofEvent E) :=
    observedAt_iff.mp ⟨s,hs,Sat.and_intro M s (live_at_event hLive hq hs hsq) hsE⟩
  have hk := knowledgeDiamond_sometime_at_end (M := M) (hTheory := hLive) (hLive := hp)
    (hEvent := evt)
  obtain ⟨t,ht,htp,_⟩ := (Sat.sometime ..).mp hk
  exact ⟨t,ht,htp⟩

/-- **Liveness 1 from the modal rules.** -/
theorem livenessOne (bound : ∀ b, rk B b ≤ r) (hb : Executions B r M)
    (he : Env (budgetSymbols B r) M) (hLive : M ⊨ᵀ ThyLive (symbols r).liveSymb)
    (hm : ModalForward B r M)
    {b : L} {v : X} (hQ : ∃ Q ∈ (M.learner (.inl b)).quorums, ∀ q ∈ Q, Live r M q)
    (hunique : UniqueOccurrence M (symbols r).propose)
    (hseen : ∃ e ∈ M.history.val, (⟪e⟫ ⊨[M] (symbols r).live) ∧
      ObservedAt M e ((symbols r).propose (.inr v)))
    {p : P} (hp : Live r M p) : OccursAt M p ((symbols r).deliverSlow (.inl b) (.inr v)) :=
  Progress.livenessOne bound hb he
    (saturated_of_last hLive ((modal_iff hb hLive he).mp hm) (fun _ hq => event_of_seen hLive hseen hq))
    hQ hunique hseen hp

/-- A delivery, and a live quorum of a learner correlated with the delivering
one, give a live participant that has done something. -/
theorem live_event_of_delivery (hb : Executions B r M) (he : Env (budgetSymbols B r) M)
    {a b : L} {v : X}
    (corr : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) (.inl a) (.inl b))
    (hQ : ∃ Q ∈ (M.learner (.inl b)).quorums, ∀ q ∈ Q, Live r M q)
    (hdel : Occurs M ((symbols r).deliverSlow (.inl a) (.inr v))) :
    ∃ q, Live r M q ∧ ∃ E : (Sig L X).EventType, OccursAt M q (Formula.ofEvent E) := by
  obtain ⟨Q,hQ,hl⟩ := hQ
  obtain ⟨d,hd,hE⟩ := hdel
  have vm := safetyVM hb he
  have fin (z : P) : (finalWorld M z).time ⪯ M.history.val := PreHistory.happensBeforeEq_refl _
  have fab (z : P) : Row (safeModel r M) (safeSymbols r M) (finalWorld M z) (.inl a) (.inl b) :=
    (stripLive_correlated M _ _ _ _).mpr (corr z)
  rcases permitted_of_matches (hb d hd) (a := .deliver a v) (ofEvent_iff.mp hE).1 with
    ⟨band,U,hU,hsg⟩ | ⟨c,k,hc,hk,U,hU,hsg⟩
  · have ss : ∃ n, signs M.learner (.inl a)
        (fun e => e ∈ M.history.val ∧ Matches ⟨.vote n,[.inl a,.inr v]⟩ e) := by
      cases band with
      | high =>
        refine ⟨rk B a+1,U,hU,fun q hq => ?_⟩
        obtain ⟨u,hp,hu,hs⟩ := hsg q hq
        exact ⟨u,hp,M.history.time_subset hd u hu.1,hs⟩
      | direct =>
        refine ⟨rk B a,U,hU,fun q hq => ?_⟩
        obtain ⟨u,hp,hu,hs⟩ := hsg q hq
        exact ⟨u,hp,M.history.time_subset hd u hu.1,hs.1⟩
    obtain ⟨n,ss⟩ := ss
    obtain ⟨q,hq,hvote⟩ := live_signer he corr hQ hl ss
    exact ⟨q,hq,_,hvote⟩
  · obtain ⟨q0,hq0,_⟩ := (M.learner (.inl k)).pairwiseInter hU hU
    obtain ⟨e0,_,he0,he0E⟩ := hsg q0 hq0
    have he0M := M.history.time_subset hd e0 he0.1
    obtain ⟨s,hs,hsE⟩ := readyR_seal hb he0M he0E
    have hsM := M.history.time_subset he0M s hs
    have hd' := M.time_le_of_mem hd
    have hsd : s ≪ d := accessible_trans hd' hs he0.1
    have cls (z : P) := row_final hb he hsM hsE z hd' (Or.inl hsd)
    have dca : Row (safeModel r M) (safeSymbols r M) d (.inl c) (.inl a) :=
      vm.correlationSymm hd' (row_iff.mpr hc)
    have hca (z : P) : Row (safeModel r M) (safeSymbols r M) (finalWorld M z) (.inl c) (.inl a) :=
      cls z ▸ dca
    have hck (z : P) : Row (safeModel r M) (safeSymbols r M) (finalWorld M z) (.inl c) (.inl k) :=
      cls z ▸ vm.correlationTrans hd' dca (row_iff.mpr hk)
    have hcb (z : P) : Row (safeModel r M) (safeSymbols r M) (finalWorld M z) (.inl c) (.inl b) :=
      vm.correlationTrans (fin z) (hca z) (fab z)
    have kb (z : P) : Correlated M (symbols r).correlationSymb (finalWorld M z) (.inl k) (.inl b) :=
      (stripLive_correlated M _ _ _ _).mp (final_pair hb he hsM hsE z _ (hck z) _ (hcb z))
    have ss : signs M.learner (.inl k) (fun u => u ∈ M.history.val ∧
        Matches ((Action.readyR c v : Action L X r).atom) u) := by
      refine ⟨U,hU,fun q hq => ?_⟩
      obtain ⟨u,hp,hu,hs⟩ := hsg q hq
      exact ⟨u,hp,M.history.time_subset hd u hu.1,hs⟩
    obtain ⟨q,hq,hready⟩ := live_signer he kb hQ hl ss
    exact ⟨q,hq,_,hready⟩

/-- **Liveness 2 from the modal rules.** -/
theorem livenessTwo (bound : ∀ b, rk B b ≤ r) (hb : Executions B r M)
    (he : Env (budgetSymbols B r) M) (hLive : M ⊨ᵀ ThyLive (symbols r).liveSymb)
    (hm : ModalForward B r M) {a b : L} {v : X}
    (corr : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) (.inl a) (.inl b))
    (hQ : ∃ Q ∈ (M.learner (.inl b)).quorums, ∀ q ∈ Q, Live r M q)
    (hdel : Occurs M ((symbols r).deliverSlow (.inl a) (.inr v)))
    {p} (hp : Live r M p) : OccursAt M p ((symbols r).deliverSlow (.inl b) (.inr v)) := by
  obtain ⟨q,hq,E,hE⟩ := live_event_of_delivery hb he corr hQ hdel
  exact Progress.livenessTwo bound hb he
    (saturated_of_last hLive ((modal_iff hb hLive he).mp hm) (fun _ hz => event_of_occurs hLive hq hE hz))
    corr hQ hdel hp

/-- The fast-delivery obligation, from the modal rules. -/
theorem fast_forward (hLive : M ⊨ᵀ ThyLive (symbols r).liveSymb) (hm : ModalForward B r M)
    {p : P} (hp : Live r M p) {t : World P (Sig L X).EventType} (ht : t ∈ M.history.val)
    (htp : t.place = p) {a : L} {v : X} (hE : ⟪t⟫ ⊨[M] (symbols r).seqEchoes (.inr v)) :
    OccursAt M p ((symbols r).deliverFast (.inl a) (.inr v)) := by
  have hl : ⟪t⟫ ⊨[M] ↕ᶠ (symbols r).live :=
    (Sat.sometime M t _).mpr ⟨t,ht,rfl,live_at_event hLive hp ht htp⟩
  obtain ⟨u,hu,hup,hD⟩ := (Sat.sometime M t _).mp (hm.deliverFast! (M.time_le_of_mem ht) hl (l := a)
    ((Sat.sometime M t _).mpr ⟨t,ht,rfl,hE⟩))
  exact ⟨u,hu,hup.trans htp,hD⟩

/-- A fast delivery reaches every live quorum, from the modal rules. -/
theorem livenessTwoFast (hb : Executions B r M) (he : Env (budgetSymbols B r) M)
    (hLive : M ⊨ᵀ ThyLive (symbols r).liveSymb) (hm : ModalForward B r M)
    (bound : ∀ b, rk B b ≤ r) {a : Val L X} {b : L} {v : X}
    (hc : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a (.inl b))
    (hsafe : ⊨[M] (symbols r).seqQuorum a)
    (hQ : ∃ Q ∈ (M.learner (.inl b)).quorums, ∀ q ∈ Q, Live r M q)
    (hv : Occurs M ((symbols r).deliverFast a (.inr v)))
    {p : P} (hp : Live r M p) : OccursAt M p ((symbols r).deliverSlow (.inl b) (.inr v)) := by
  refine Simple.livenessTwoFast hb he
    (saturated_of_last hLive ((modal_iff hb hLive he).mp hm) (fun z hz => ?_)) bound hc hsafe hQ hv hp
  obtain ⟨e,he',heq,_⟩ := fast_echoes_final hb hv z z
    (Local.sequential_of_live (σ := symbols r) hLive hz)
  exact ⟨e,he',heq⟩

/-- All live, one proposal: everyone echoes it, from `Echo!`. -/
theorem everyone_echoes (hb : Executions B r M)
    (hLive : M ⊨ᵀ ThyLive (symbols r).liveSymb) (hm : ModalForward B r M)
    (hAll : ∀ p : P, Live r M p) {v : X}
    (hUnique : UniqueOccurrence M (symbols r).propose)
    (hProposed : Occurs M ((symbols r).propose (.inr v))) (q : P) :
    OccursAt M q (Formula.ofEvent ⟨.echo,[.inr v]⟩) := by
  obtain ⟨_,_,hu⟩ := hUnique
  have hv := hu (.inr v) hProposed
  obtain ⟨s,hs,hS⟩ := hProposed
  have evt : ⟪finalWorld M q⟫ ⊨[M] ♢ᶠ↓[[]] ((symbols r).live ∧ᶠ (symbols r).propose (.inr v)) :=
    observedAt_iff.mp ⟨s,hs,Sat.and_intro M s (live_at_event hLive (hAll s.place) hs rfl) hS⟩
  have hk := knowledgeDiamond_sometime_at_end (M := M) (hTheory := hLive) (hLive := hAll q)
    (hEvent := evt)
  obtain ⟨t,ht,htp,_⟩ := (Sat.sometime ..).mp hk
  have hl : ⟪finalWorld M q⟫ ⊨[M] ↕ᶠ (symbols r).live :=
    (Sat.sometime ..).mpr ⟨t,ht,htp,live_at_event hLive (hAll q) ht htp⟩
  obtain ⟨u,hu'⟩ := hm.echo! (PreHistory.happensBeforeEq_refl _) hl hk
  obtain ⟨e,heM,heq,hE⟩ := (Sat.sometime ..).mp hu'
  have prem := permitted_of_matches (hb e heM) (a := .echo u) (ofEvent_iff.mp hE).1
  obtain ⟨z,hz,hZ⟩ := seen_iff.mp prem.1
  have hzM := M.history.time_subset heM z hz
  have huv : u = v := Sum.inr.inj
    ((hu (.inr u) ⟨z,hzM,ofEvent_iff.mpr ⟨hZ,hzM⟩⟩).trans hv.symm)
  exact huv ▸ ⟨e,heM,heq,hE⟩

/-- All live, one proposal: everyone delivers fast, from the modal rules. -/
theorem livenessFast (hb : Executions B r M)
    (hLive : M ⊨ᵀ ThyLive (symbols r).liveSymb) (hm : ModalForward B r M)
    (hAll : ∀ p : P, Live r M p) {a : L} {v : X}
    (hUnique : UniqueOccurrence M (symbols r).propose)
    (hProposed : Occurs M ((symbols r).propose (.inr v))) (p : P) :
    OccursAt M p ((symbols r).deliverFast (.inl a) (.inr v)) := by
  have hbox : ⊨[M] □ᶠ↓[[]] ((symbols r).live ∧ᶠ (symbols r).echo (.inr v)) := by
    intro z
    apply (Sat.boxEmpty M _ _).mpr
    intro q
    obtain ⟨e,he',heq,hE⟩ := everyone_echoes hb hLive hm hAll hUnique hProposed q
    exact (Sat.past M _ _).mpr
      ⟨e,he',heq,Sat.and_intro M e (live_at_event hLive (hAll q) he' heq) hE⟩
  have hax := thyLive_knowledgeBox hLive [] ((symbols r).echo (.inr v)) (KnowledgeBody.event _)
    (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _)
  have known := Sat.imp_elim M _ (Sat.imp_elim M _ hax ((Sat.atEnd M _ _).mpr (hbox p))) (hAll p)
  obtain ⟨t,ht,htp,hAllEcho⟩ := (Sat.sometime M _ _).mp known
  apply fast_forward hLive hm (hAll p) ht htp
  apply sequentialEchoes_iff.mpr
  intro q _
  exact (Sat.past M _ _).mp ((Sat.boxEmpty M t _).mp hAllEcho q)

/-! ## The protocol whose fairness is the modal rules -/

/-- The simplified recovery protocol with its fair executions given by `ThyLive`
and the modal forward rules. Executions and environment are unchanged. -/
def protocol (B : L → Nat) (T : Topology (Sig L X) P) (κ : Correlation (Sig L X) P) (r : Nat)
    (hstable : Run.ExecutionStable B T κ r) (htick : Local.Hiding.TickInvariant κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (learners : List L) (hlearners : ∀ a : L, a ∈ learners) :
    Protocol (Sig L X) P (symbols r).toBase where
  executions := Executions B r
  env := Run.Environment (vB B) T κ r
  fair := fun M => (M ⊨ᵀ ThyLive (symbols r).liveSymb) ∧ ModalForward B r M
  fair_sequential := by
    intro M hf p hp
    exact thyLive_liveSeq hf.1 (t := finalWorld M p)
      (PreHistory.happensBeforeEq_refl _) hp
  fair_observes := by
    intro M hf p hp w hw E hE hlw
    have hax := thyLive_knowledgeDiamond hf.1 [] (Formula.ofEvent E) (KnowledgeBody.event E)
      (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _)
    have hprem : ⟪finalWorld M p⟫ ⊨[M]
        ⤒ᶠ (♢ᶠ↓[[]] ((symbols r).live ∧ᶠ Formula.ofEvent E)) := by
      apply (Sat.atEnd M _ _).mpr
      exact observedAt_iff.mp
        ⟨w, hw, Sat.and_intro M w hlw (ofEvent_iff.mpr ⟨hE, hw⟩)⟩
    obtain ⟨t, ht, htp, hs⟩ := (Sat.sometime M _ _).mp
      (Sat.imp_elim M _ (Sat.imp_elim M _ hax hprem) hp)
    exact ⟨t, ht, htp, observedAt_iff.mpr hs⟩
  local_closure := (Run.protocolOfExecutionStable B T κ r hstable htick participants
    hparticipants learners hlearners).local_closure
  propose_free := (Run.protocolOfExecutionStable B T κ r hstable htick participants
    hparticipants learners hlearners).propose_free
  fair_completion := by
    intro M hb he Live hlive
    obtain ⟨N,hN,hf,heN,rest⟩ := (Run.protocolOfExecutionStable B T κ r hstable htick participants
      hparticipants learners hlearners).fair_completion M hb he Live hlive
    exact ⟨N,hN,⟨hf.1,modal_of_fair hN hf heN.1⟩,heN,rest⟩

/-- Agreement, Liveness 1 and Liveness 2 for the protocol of the modal rules. -/
theorem correct (B : L → Nat) (T : Topology (Sig L X) P) (κ : Correlation (Sig L X) P)
    (r : Nat) (bound : ∀ a, rk B a ≤ r) (stable : Run.ExecutionStable B T κ r)
    (tick : Local.Hiding.TickInvariant κ)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (ls : List L) (cover : ∀ a : L, a ∈ ls) :
    Run.Correct (protocol B T κ r stable tick participants allP ls cover) := by
  refine ⟨?_,?_,?_⟩
  · intro M hb he a b v u hc hv hu
    exact Simple.agreement hb he.1 hc hv hu
  · intro M hb he hf l v hQ hU hO p hp
    exact livenessOne bound hb he.1 hf.1 hf.2 hQ hU hO hp
  · intro M hb he hf a b v hc hQ hv p hp
    exact livenessTwo bound hb he.1 hf.1 hf.2 hc hQ hv hp

theorem fastGuarantees (B : L → Nat) (T : Topology (Sig L X) P) (κ : Correlation (Sig L X) P)
    (r : Nat) (bound : ∀ a, rk B a ≤ r) (stable : Run.ExecutionStable B T κ r)
    (tick : Local.Hiding.TickInvariant κ)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (ls : List L) (cover : ∀ a : L, a ∈ ls) :
    FastGuarantees (protocol B T κ r stable tick participants allP ls cover) := by
  constructor
  · intro N hb w hw a v hv
    obtain ⟨label,actual⟩ := ofEvent_iff.mp hv
    obtain ⟨l,x,rfl,rfl⟩ := fast_inv (hb w actual) label
    apply (seqEchoes_iff hw _).mpr
    intro q hq
    exact own_iff.mp ((permitted_of_matches (hb w actual) (a := .fast l x) label) q hq)
  · intro N hb he a b v u hc hsafe hv hu
    exact Simple.agreementFast hb he.1 hc hsafe hv hu
  · intro N hb he hf a b v hc hsafe hQ hv p hp
    exact livenessTwoFast hb he.1 hf.1 hf.2 bound hc hsafe hQ hv hp
  · intro N hf p hp t ht htp a v hE
    exact fast_forward hf.1 hf.2 hp ht htp hE
  · intro N hb hf hAll hU a v hV p
    exact livenessFast hb hf.1 hf.2 hAll hU hV p

theorem hidingCompletion (B : L → Nat) (T : Topology (Sig L X) P) (κ : Correlation (Sig L X) P)
    (r : Nat) (stable : Run.ExecutionStable B T κ r) (tick : Local.Hiding.TickInvariant κ)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (ls : List L) (cover : ∀ a : L, a ∈ ls) :
    (protocol B T κ r stable tick participants allP ls cover).HidingCompletion := by
  intro M hb he Live Vis hlive hdown hown
  obtain ⟨N,hN,hf,heN,rest⟩ := Run.hidingOfExecutionStable B T κ r stable tick participants allP
    ls cover M hb he Live Vis hlive hdown hown
  exact ⟨N,hN,⟨hf.1,modal_of_fair hN hf heN.1⟩,heN,rest⟩

/-- **The theory as a protocol.** Its executions are the models of the backward
rules, its environment is the environment rules of `ThyHBB4C`, and its fair
executions are the models of `ThyLive` and the modal forward rules. -/
noncomputable def theoryProtocol (T : Topology (Sig L X) P) (κ : Correlation (Sig L X) P)
    (B : L → Nat) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List L) (allL : ∀ a : L, a ∈ learners)
    (inv : FrozenRecovery.Concrete.DeliveryInvariant.Invariant κ)
    (stable : LocalEnvStable T κ (vB B)) (tick : Local.Hiding.TickInvariant κ) :
    Protocol (Sig L X) P (symbols 0).toBase :=
  protocol B T κ (rankCeiling B learners)
    (Run.executionStable_of_deliveryInvariant B inv stable) tick participants allP learners allL

theorem theoryProtocol_rules (T : Topology (Sig L X) P) (κ : Correlation (Sig L X) P)
    (B : L → Nat) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List L) (allL : ∀ a : L, a ∈ learners)
    (inv : FrozenRecovery.Concrete.DeliveryInvariant.Invariant κ)
    (stable : LocalEnvStable T κ (vB B)) (tick : Local.Hiding.TickInvariant κ) :
    (theoryProtocol T κ B participants allP learners allL inv stable tick).executions =
        Executions B (rankCeiling B learners) ∧
      (theoryProtocol T κ B participants allP learners allL inv stable tick).fair =
        (fun M => (M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
          ModalForward B (rankCeiling B learners) M) ∧
      (theoryProtocol T κ B participants allP learners allL inv stable tick).env =
        HeterogeneousRecovery.Concrete.Environment (vB B) T κ 0 :=
  ⟨rfl,rfl,rfl⟩

/-- **The guarantees, with the forward rules stated with `↕` and `⇕`.** -/
theorem theoryProtocol_guarantees (T : Topology (Sig L X) P) (κ : Correlation (Sig L X) P)
    (B : L → Nat) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List L) (allL : ∀ a : L, a ∈ learners)
    (inv : FrozenRecovery.Concrete.DeliveryInvariant.Invariant κ)
    (stable : LocalEnvStable T κ (vB B)) (tick : Local.Hiding.TickInvariant κ)
    (seed : ∃ M, HeterogeneousRecovery.Concrete.Environment (vB B) T κ 0 M) :
    Run.Correct (theoryProtocol T κ B participants allP learners allL inv stable tick) ∧
      FastGuarantees (theoryProtocol T κ B participants allP learners allL inv stable tick) ∧
      (theoryProtocol T κ B participants allP learners allL inv stable tick).HidingCompletion ∧
      ∀ (a : L) (v : X) Q, Q ∈ (T (.inl a)).quorums → ∀ p q, p ∈ Q → q ∈ Q → p ≠ q →
        GoodCase (r := B a-1)
          (theoryProtocol T κ B participants allP learners allL inv stable tick)
          T κ Q q (.inl a) (.inr v) := by
  have st := Run.executionStable_of_deliveryInvariant (r := rankCeiling B learners) B inv stable
  have bound := Run.local_bound B learners allL
  have fast := fastGuarantees B T κ _ bound st tick participants allP learners allL
  refine ⟨correct B T κ _ bound st tick participants allP learners allL,
    ⟨fast.backward,fast.agreement,fast.cascade,fast.forward,fast.happy⟩,
    hidingCompletion B T κ _ st tick participants allP learners allL,?_⟩
  intro a v Q hQ p q hp hq hne
  obtain ⟨M,hM,he,hf,rest⟩ := Run.goodCase T κ B participants allP learners allL st tick seed
    a v Q hQ p q hp hq hne
  exact ⟨M,hM,he,⟨hf.1,modal_of_fair hM hf he.1⟩,rest⟩

end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Simple.Modal
