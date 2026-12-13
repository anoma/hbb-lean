import ModalDistribution.LowerBound.BallotRecovery.BallotRecovery

/-!
# Ballot recovery with budget one: obligations, fairness, and liveness

`BallotRecovery.lean` states the backward rules of the BR protocol and proves
Agreement. This file adds what live participants are obliged to do, a notion of
a fair history, and proves the two liveness properties for fair histories.

## Obligations (`Forward`)

They are asked at a participant's last tuple, of what it sees there, and for the
learners of a set `Λ`: echo if a proposal is in view; cast `D(l, x)` on an echo
quorum unless another value has been promised; have as current promise the one
supported value; cast `T(l, x)`, on the promises in view, when the whole quorum
has current promise `x`; deliver on a certificate.

## Fairness (`Fair`)

Live participants are sequential, each has a last tuple, and the last tuple of a
live participant has in its past every tuple of a live participant that carries
an event. So a live participant ends with an observation (a tuple without an
event), and what it sees then includes everything the live participants did.
This is stronger than `Protocol.fair_observes`, which speaks of event types: the
liveness argument needs a participant to see the promises of the others
together with their pasts.

## Further assumptions on the environment (`EnvL`)

Two learners in the common row at a view share a participant that is sequential
in that view (the framework's `⋈seq` at every time), and the common row does not
change as long as no exposure shows.

## The argument

* `direct_of_sup`: behind every supported value there is a direct vote, hence an
  echo quorum of a learner that was in the common row.
* `sup_unique`: at most one value is supported in a view. If the view shows no
  exposure, two supported values would give two echo quorums sharing a
  participant that echoed once. If it shows one, every other participant is
  honest, and of two votes that are not dead the common member's promises kill
  one.
* `sup_of_delivered`: a delivered value is supported in the last view of every
  live participant; its votes cannot be dead, because nobody moved
  (`no_moverD`, `no_moverT`).
* So every live participant comes to promise the delivered value, the quorum
  casts decisive votes on those promises, and everybody delivers.
-/

namespace ModalDistribution.LowerBound.BR

open scoped PreHistory

set_option autoImplicit false

variable {S : Signature} {P : Type}

section Defs

variable (σ : Symbols S) (Q : S.Value → Set P)
  (row : PreHistory P S.EventType → S.Value → Prop)

/-- The last tuple of its participant. -/
def Terminal (H : History P S.EventType) (t : World P S.EventType) : Prop :=
  t ∈ H.val ∧ ∀ u : World P S.EventType, u ∈ H.val → u.place = t.place → u ≪ t ∨ u = t

/-- A tuple that carries an event. -/
def IsReal (t : World P S.EventType) : Prop :=
  ∃ E : S.EventType, t.event = MaybeEvent.some E

/-- A fair history, for a set of live participants. -/
structure Fair (H : History P S.EventType) (Live : Set P) : Prop where
  /-- Live participants are never exposed. -/
  seq : ∀ p, p ∈ Live → isSequential (Event := S.EventType) p H.val
  /-- A live participant has a last tuple. -/
  terminal : ∀ p, p ∈ Live → ∃ t : World P S.EventType, Terminal H t ∧ t.place = p
  /-- At its last tuple a live participant sees every tuple of a live participant
  that carries an event. -/
  sees : ∀ {t u : World P S.EventType}, Terminal H t → t.place ∈ Live → u ∈ H.val →
    u.place ∈ Live → IsReal u → u ≪ t

/-- What live participants are obliged to do, judged at their last tuple, for the
learners in `Λ`. -/
structure Forward (H : History P S.EventType) (Live : Set P) (Λ : Set S.Value) : Prop where
  /-- Echo, if a proposal is in view. -/
  echo! : ∀ {t : World P S.EventType}, Terminal H t → t.place ∈ Live → ∀ {x : S.Value},
    (∃ s : World P S.EventType, s ≪ t ∧ s.event = MaybeEvent.some (σ.propose x)) →
    ∃ y, Has H.val t.place (σ.echo y)
  /-- Cast `D(l, x)` on an echo quorum, unless another value has been promised. -/
  direct! : ∀ {t : World P S.EventType}, Terminal H t → t.place ∈ Live → ∀ {l x : S.Value},
    l ∈ Λ → t.place ∈ Q l → (∀ m, m ∈ Q l → Has t.time m (σ.echo x)) →
    (¬ ∃ y, y ≠ x ∧ Has t.time t.place (σ.promise y)) → Has H.val t.place (σ.direct l x)
  /-- Have as current promise the one supported value. -/
  promise! : ∀ {t : World P S.EventType}, Terminal H t → t.place ∈ Live → ∀ {x : S.Value},
    Sup σ Q row t.time x → (∀ y, Sup σ Q row t.time y → y = x) → Cur σ t.time t.place x
  /-- Cast `T(l, x)` on the promises in view, when the whole quorum has current
  promise `x`. -/
  decisive! : ∀ {t : World P S.EventType}, Terminal H t → t.place ∈ Live → ∀ {l x : S.Value},
    l ∈ Λ → t.place ∈ Q l → row t.time l →
    (∀ r, r ∈ Q l → isSequential (Event := S.EventType) r t.time ∧ Cur σ t.time r x) →
    ∃ e : World P S.EventType, e ≪ t ∧ e.place = t.place ∧
      e.event = MaybeEvent.some (σ.decisive l x) ∧
      ∀ r, r ∈ Q l → ∀ g : World P S.EventType, g ≪ t → g.place = r → IsPromise σ g → g ≪ e
  /-- Deliver on a certificate. -/
  deliver! : ∀ {t : World P S.EventType}, Terminal H t → t.place ∈ Live → ∀ {l x : S.Value},
    l ∈ Λ → Delivered σ Q t.time l x → Has H.val t.place (σ.deliver l x)

/-- Further assumptions on the environment, used for liveness. -/
structure EnvL (H : History P S.EventType) : Prop where
  /-- Learners in the common row at a view share a participant sequential in it. -/
  meetAt : ∀ {t : World P S.EventType}, t ∈ H.val → ∀ {a b : S.Value},
    row t.time a → row t.time b →
    ∃ k, k ∈ Q a ∧ k ∈ Q b ∧ isSequential (Event := S.EventType) k t.time
  /-- The common row does not change while no exposure shows. -/
  rowStable : ∀ {t : World P S.EventType}, t ∈ H.val → ¬ Shows t.time →
    ∀ {V : PreHistory P S.EventType} {l : S.Value}, V ⊆ t.time → row V l → row t.time l

end Defs

section Liveness

variable {σ : Symbols S} {Q : S.Value → Set P}
  {row : PreHistory P S.EventType → S.Value → Prop} {H : History P S.EventType}

/-! ### Behind a supported value -/

/-- Behind every supported value there is a direct vote for it, for a learner
that was in the common row when the vote was cast. -/
theorem direct_of_sup (hR : Rules σ Q row H) (hE : Env Q row H) :
    ∀ (n : Nat) {t : World P S.EventType}, PreHistory.height t.time < n → t ∈ H.val →
      ∀ {y : S.Value}, Sup σ Q row t.time y →
      ∃ (d : World P S.EventType) (l : S.Value), d ≪ t ∧
        d.event = MaybeEvent.some (σ.direct l y) ∧ row d.time l := by
  intro n
  induction n with
  | zero => intro t h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro t hlt ht y hsup
    obtain ⟨l, ⟨hrow, ⟨_, _, d, hd, _, hdev⟩, _⟩ | ⟨_, e, he, _, heev, _⟩⟩ := hsup
    · exact ⟨d, l, hd, hdev, hE.rowAnti (time_sub_of_acc ht hd) hrow⟩
    · have heH := mem_of_acc ht he
      obtain ⟨r, hr, _, _⟩ := hE.meet l l (Or.inl rfl)
      obtain ⟨g, hg, _, hgev, _⟩ := ((hR.decisive? heH heev).2.2 r hr).2
      have hgH := mem_of_acc heH hg
      have hlt' : PreHistory.height g.time < n :=
        Nat.lt_of_lt_of_le (Nat.lt_trans (PreHistory.height_lt_of_accessible hg)
          (PreHistory.height_lt_of_accessible he)) (Nat.le_of_lt_succ hlt)
      obtain ⟨d, l', hd, hdev, hrow'⟩ := ih hlt' hgH (hR.promise? hgH hgev).1
      exact ⟨d, l', acc_trans ht (acc_trans heH hd hg) he, hdev, hrow'⟩

/-- Two echoes of a participant that is sequential in a view containing both are
for the same value. -/
theorem echo_unique (hR : Rules σ Q row H) {V : PreHistory P S.EventType} (hV : V ⊆ H.val)
    {k : P} (hk : isSequential (Event := S.EventType) k V) {e₁ e₂ : World P S.EventType}
    (h₁ : e₁ ∈ V) (h₂ : e₂ ∈ V) (hp₁ : e₁.place = k) (hp₂ : e₂.place = k) {u y : S.Value}
    (hev₁ : e₁.event = MaybeEvent.some (σ.echo u))
    (hev₂ : e₂.event = MaybeEvent.some (σ.echo y)) : u = y := by
  rcases hk e₁ e₂ h₁ h₂ hp₁ hp₂ with h | h | h
  · exact (hR.echoNE (hV _ h₂) hev₂ h (hp₁.trans hp₂.symm) hev₁).symm
  · exact hR.echoNE (hV _ h₁) hev₁ h (hp₂.trans hp₁.symm) hev₂
  · exact σ.echo_inj (MaybeEvent.some.inj ((h ▸ hev₁).symm.trans hev₂))

/-- Two direct votes in a view, for learners whose quorums share a participant
sequential in the view, are for the same value. -/
theorem direct_unique (hR : Rules σ Q row H) {t : World P S.EventType} (ht : t ∈ H.val)
    {k : P} (hk : isSequential (Event := S.EventType) k t.time) {l₁ l₂ u y : S.Value}
    (hk₁ : k ∈ Q l₁) (hk₂ : k ∈ Q l₂) {d₁ d₂ : World P S.EventType} (hd₁ : d₁ ≪ t) (hd₂ : d₂ ≪ t)
    (hev₁ : d₁.event = MaybeEvent.some (σ.direct l₁ u))
    (hev₂ : d₂.event = MaybeEvent.some (σ.direct l₂ y)) : u = y := by
  obtain ⟨e₁, he₁, hp₁, hee₁⟩ := (hR.direct? (mem_of_acc ht hd₁) hev₁).2.1 k hk₁
  obtain ⟨e₂, he₂, hp₂, hee₂⟩ := (hR.direct? (mem_of_acc ht hd₂) hev₂).2.1 k hk₂
  exact echo_unique hR (time_sub ht) hk (acc_trans ht he₁ hd₁) (acc_trans ht he₂ hd₂) hp₁ hp₂
    hee₁ hee₂

/-! ### At most one supported value -/

/-- In a view that shows an exposure, a direct vote that is not dead and a
decisive vote are for the same value. -/
theorem dt_unique (hR : Rules σ Q row H) {t : World P S.EventType} (ht : t ∈ H.val)
    (hshows : Shows t.time) {k : P} (hk : isSequential (Event := S.EventType) k t.time)
    {l₁ l₂ u y : S.Value} (hk₁ : k ∈ Q l₁) (hk₂ : k ∈ Q l₂)
    (hnd : ¬ DeadD σ Q t.time l₁ u) {e : World P S.EventType} (he : e ≪ t)
    (heev : e.event = MaybeEvent.some (σ.decisive l₂ y)) : u = y := by
  refine Classical.byContradiction fun hne => hnd ?_
  obtain ⟨g, hg, hgp, hgev, _⟩ := ((hR.decisive? (mem_of_acc ht he) heev).2.2 k hk₂).2
  exact ⟨hshows, k, hk₁, hk, y, fun h => hne h.symm, g, acc_trans ht hg he, hgp, hgev⟩

/-- In a view that shows an exposure, of two decisive votes for different values
the one behind whose basis the common member promised first is dead. -/
theorem tt_dead {t : World P S.EventType}
    (hshows : Shows t.time) {k : P} (hk : isSequential (Event := S.EventType) k t.time)
    {l₁ : S.Value} (hk₁ : k ∈ Q l₁)
    {e₁ g₁ g₂ : World P S.EventType}
    (hlast : ∀ g' : World P S.EventType, g' ∈ e₁.time → g'.place = k → IsPromise σ g' →
      g' = g₁ ∨ g' ≪ g₁)
    (hg₂ : g₂ ≪ t) (hg₂p : g₂.place = k) (hg₂P : IsPromise σ g₂) (h₁₂ : g₁ ≪ g₂) :
    DeadT σ Q t.time e₁ l₁ := by
  refine ⟨hshows, k, hk₁, hk, g₂, hg₂, hg₂p, hg₂P, fun h => ?_⟩
  rcases hlast g₂ h hg₂p hg₂P with h' | h'
  · exact absurd (h' ▸ h₁₂) (PreHistory.accessible_irrefl _)
  · exact acc_asymm h₁₂ h'

/-- **At most one value is supported in a view.** -/
theorem sup_unique (hR : Rules σ Q row H) (hE : Env Q row H) (hEL : EnvL Q row H)
    {t : World P S.EventType} (ht : t ∈ H.val) {u y : S.Value}
    (hu : Sup σ Q row t.time u) (hy : Sup σ Q row t.time y) : u = y := by
  refine Classical.byCases (p := Shows t.time) (fun hshows => ?_) (fun hns => ?_)
  · -- an exposure shows: the common member is honest, and its promises decide
    obtain ⟨l₁, hX⟩ := hu
    obtain ⟨l₂, hY⟩ := hy
    have hrow₁ : row t.time l₁ := by rcases hX with h | h <;> exact h.1
    have hrow₂ : row t.time l₂ := by rcases hY with h | h <;> exact h.1
    obtain ⟨k, hk₁, hk₂, hk⟩ := hEL.meetAt ht hrow₁ hrow₂
    rcases hX with ⟨_, ⟨_, _, d₁, hd₁, _, hev₁⟩, hnd₁⟩ | ⟨_, e₁, he₁, _, hev₁, hnd₁⟩ <;>
      rcases hY with ⟨_, ⟨_, _, d₂, hd₂, _, hev₂⟩, hnd₂⟩ | ⟨_, e₂, he₂, _, hev₂, hnd₂⟩
    · exact direct_unique hR ht hk hk₁ hk₂ hd₁ hd₂ hev₁ hev₂
    · exact dt_unique hR ht hshows hk hk₁ hk₂ hnd₁ he₂ hev₂
    · exact (dt_unique hR ht hshows hk hk₂ hk₁ hnd₂ he₁ hev₁).symm
    · obtain ⟨g₁, hg₁, hg₁p, hg₁ev, hlast₁⟩ := ((hR.decisive? (mem_of_acc ht he₁) hev₁).2.2 k hk₁).2
      obtain ⟨g₂, hg₂, hg₂p, hg₂ev, hlast₂⟩ := ((hR.decisive? (mem_of_acc ht he₂) hev₂).2.2 k hk₂).2
      have hg₁t := acc_trans ht hg₁ he₁
      have hg₂t := acc_trans ht hg₂ he₂
      rcases hk g₁ g₂ hg₁t hg₂t hg₁p hg₂p with h | h | h
      · exact absurd (tt_dead hshows hk hk₁ hlast₁ hg₂t hg₂p ⟨y, hg₂ev⟩ h) hnd₁
      · exact absurd (tt_dead hshows hk hk₂ hlast₂ hg₁t hg₁p ⟨u, hg₁ev⟩ h) hnd₂
      · exact σ.promise_inj (MaybeEvent.some.inj ((h ▸ hg₁ev).symm.trans hg₂ev))
  · -- no exposure shows: two echo quorums share a participant that echoed once
    obtain ⟨d₁, l₁, hd₁, hev₁, hrow₁⟩ := direct_of_sup hR hE _ (Nat.lt_succ_self _) ht hu
    obtain ⟨d₂, l₂, hd₂, hev₂, hrow₂⟩ := direct_of_sup hR hE _ (Nat.lt_succ_self _) ht hy
    obtain ⟨k, hk₁, hk₂, hk⟩ := hEL.meetAt ht
      (hEL.rowStable ht hns (time_sub_of_acc ht hd₁) hrow₁)
      (hEL.rowStable ht hns (time_sub_of_acc ht hd₂) hrow₂)
    exact direct_unique hR ht hk hk₁ hk₂ hd₁ hd₂ hev₁ hev₂

/-! ### A delivered value is supported -/

/-- A delivered value, for a learner in the common row at the end, is supported
in the last view of every live participant, as soon as the delivering quorum has
a live member. -/
theorem sup_of_delivered (hR : Rules σ Q row H) (hE : Env Q row H) {Live : Set P}
    (hF : Fair H Live) {a u : S.Value} (hrow : row H.val a) (ha : Delivered σ Q H.val a u)
    {m : P} (hma : m ∈ Q a) (hmL : m ∈ Live) {t : World P S.EventType} (ht : Terminal H t)
    (htL : t.place ∈ Live) : Sup σ Q row t.time u := by
  have hsub := time_sub ht.1
  have hrowt : row t.time a := hE.rowAnti hsub hrow
  rcases ha with hD | ⟨e, he⟩
  · obtain ⟨d, hdH, hdp, hdev⟩ := hD m hma
    have hdt : d ≪ t := hF.sees ht htL hdH (hdp ▸ hmL) ⟨_, hdev⟩
    refine ⟨a, Or.inl ⟨hrowt, ⟨m, seq_mono hsub (hF.seq m hmL), d, hdt, hdp, hdev⟩, ?_⟩⟩
    rintro ⟨hshows, r, hrQ, hrseq, y, hy, g, hg, hgp, hgev⟩
    have hrH := honest_of_shows hE hsub hshows hrseq
    have hgH := mem_of_acc ht.1 hg
    exact no_moverD hR hE hD (g := g) ⟨hgH, hgp ▸ hrQ, hgp ▸ hrH, ⟨y, hy, hgev⟩,
      hE.rowAnti (time_sub hgH) hrow⟩
  · obtain ⟨hemH, hemp, hemev⟩ := he.mem m hma
    have hemt : e m ≪ t := hF.sees ht htL hemH (by rw [hemp]; exact hmL) ⟨_, hemev⟩
    refine ⟨a, Or.inr ⟨hrowt, e m, hemt, by rw [hemp]; exact seq_mono hsub (hF.seq m hmL), hemev, ?_⟩⟩
    rintro ⟨hshows, r, hrQ, hrseq, g, hg, hgp, hgP, hnot⟩
    have hrH := honest_of_shows hE hsub hshows hrseq
    have hgH := mem_of_acc ht.1 hg
    obtain ⟨herH, herp, herev⟩ := he.mem r hrQ
    have hnot' : ¬ g ≪ e r := fun h => hnot ((he.same m r r hma hrQ hrQ g hgp hgP).mpr h)
    have hafter : e r ≪ g := by
      rcases trichotomy hrH herH hgH herp hgp with h | h | h
      · exact h
      · exact absurd h hnot'
      · obtain ⟨z, hz⟩ := hgP
        exact absurd (MaybeEvent.some.inj ((h ▸ herev).symm.trans hz)) σ.decisive_ne_promise
    exact no_moverT hR hE he (g := g) ⟨hgH, hgp ▸ hrQ, hgp ▸ hrH, hgP, hgp ▸ hafter,
      hE.rowAnti (time_sub hgH) hrow⟩

/-! ### What live participants see of each other -/

/-- The current promise of a live participant at its own last tuple is its
current promise at the last tuple of every live participant. -/
theorem cur_transfer {Live : Set P} (hF : Fair H Live) {r : P} (hr : r ∈ Live)
    {tr : World P S.EventType} (htr : Terminal H tr) (htrp : tr.place = r) {x : S.Value}
    (hcur : Cur σ tr.time r x) {t : World P S.EventType} (ht : Terminal H t)
    (htL : t.place ∈ Live) : Cur σ t.time r x := by
  obtain ⟨g, hg, hgp, hgev, hlast⟩ := hcur
  have hgH := mem_of_acc htr.1 hg
  refine ⟨g, hF.sees ht htL hgH (hgp ▸ hr) ⟨_, hgev⟩, hgp, hgev, fun g' hg' hg'p hg'P => ?_⟩
  obtain ⟨z, hz⟩ := hg'P
  exact hlast g' (hF.sees htr (htrp ▸ hr) (mem_of_acc ht.1 hg') (hg'p ▸ hr) ⟨_, hz⟩) hg'p ⟨z, hz⟩

/-- A certificate at the end is a certificate in the last view of every live
participant, when the whole quorum is live. -/
theorem delivered_at_terminal {Live : Set P} (hF : Fair H Live) {a u : S.Value}
    (ha : Delivered σ Q H.val a u) (hlive : ∀ m, m ∈ Q a → m ∈ Live)
    {t : World P S.EventType} (ht : Terminal H t) (htL : t.place ∈ Live) :
    Delivered σ Q t.time a u := by
  rcases ha with hD | ⟨e, he⟩
  · refine Or.inl fun m hm => ?_
    obtain ⟨d, hdH, hdp, hdev⟩ := hD m hm
    exact ⟨d, hF.sees ht htL hdH (hdp ▸ hlive m hm) ⟨_, hdev⟩, hdp, hdev⟩
  · refine Or.inr ⟨e, ⟨fun m hm => ?_, he.same⟩⟩
    obtain ⟨hemH, hemp, hemev⟩ := he.mem m hm
    exact ⟨hF.sees ht htL hemH (by rw [hemp]; exact hlive m hm) ⟨_, hemev⟩, hemp, hemev⟩

/-! ### Liveness 2 -/

/-- **Liveness 2 (Cascade Termination).** In a fair history that satisfies the
rules and the obligations: if a learner has a certificate for `u`, then every
live participant delivers `u` for every learner of `Λ` that is correlated with
it at the end and whose quorum is live. -/
theorem livenessTwo (hR : Rules σ Q row H) (hE : Env Q row H) (hEL : EnvL Q row H)
    {Live : Set P} {Λ : Set S.Value} (hF : Fair H Live) (hFw : Forward σ Q row H Live Λ)
    {a b u : S.Value} (hcorr : a = b ∨ (row H.val a ∧ row H.val b))
    (ha : Delivered σ Q H.val a u) (hb : b ∈ Λ) (hlive : ∀ m, m ∈ Q b → m ∈ Live)
    {p : P} (hp : p ∈ Live) : Has H.val p (σ.deliver b u) := by
  obtain ⟨t, ht, htp⟩ := hF.terminal p hp
  have htL : t.place ∈ Live := htp ▸ hp
  refine htp ▸ hFw.deliver! ht htL hb ?_
  rcases hcorr with rfl | ⟨hrowa, hrowb⟩
  · exact delivered_at_terminal hF ha hlive ht htL
  · -- the common member is live and holds a vote of the certificate
    obtain ⟨m, hma, hmb, _⟩ := hE.meet a b (Or.inr ⟨hrowa, hrowb⟩)
    have hmL := hlive m hmb
    -- so every live participant comes to promise `u`
    have hcur : ∀ {t' : World P S.EventType}, Terminal H t' → t'.place ∈ Live →
        Cur σ t'.time t'.place u := fun ht' ht'L =>
      hFw.promise! ht' ht'L (sup_of_delivered hR hE hF hrowa ha hma hmL ht' ht'L)
        (fun y hy => sup_unique hR hE hEL ht'.1 hy
          (sup_of_delivered hR hE hF hrowa ha hma hmL ht' ht'L))
    have hcurAll : ∀ {t' : World P S.EventType}, Terminal H t' → t'.place ∈ Live →
        ∀ r, r ∈ Q b → isSequential (Event := S.EventType) r t'.time ∧ Cur σ t'.time r u := by
      intro t' ht' ht'L r hr
      obtain ⟨tr, htr, htrp⟩ := hF.terminal r (hlive r hr)
      exact ⟨seq_mono (time_sub ht'.1) (hF.seq r (hlive r hr)),
        cur_transfer hF (hlive r hr) htr htrp (htrp ▸ hcur htr (htrp ▸ hlive r hr)) ht' ht'L⟩
    -- and every member of the quorum of `b` casts a decisive vote on those promises
    have hvote : ∀ r : P, ∃ e : World P S.EventType, r ∈ Q b →
        e ∈ H.val ∧ e.place = r ∧ e.event = MaybeEvent.some (σ.decisive b u) ∧
        ∀ r', r' ∈ Q b → ∀ g : World P S.EventType, g ∈ H.val → g.place = r' →
          IsPromise σ g → g ≪ e := by
      intro r
      refine Classical.byCases (p := r ∈ Q b) (fun hr => ?_) (fun hr => ⟨t, fun h => absurd h hr⟩)
      obtain ⟨tr, htr, htrp⟩ := hF.terminal r (hlive r hr)
      have htrL : tr.place ∈ Live := htrp ▸ hlive r hr
      obtain ⟨e, he, hep, heev, hfresh⟩ := hFw.decisive! htr htrL hb (htrp ▸ hr)
        (hE.rowAnti (time_sub htr.1) hrowb) (hcurAll htr htrL)
      refine ⟨e, fun _ => ⟨mem_of_acc htr.1 he, hep.trans htrp, heev, fun r' hr' g hgH hgp hgP => ?_⟩⟩
      obtain ⟨z, hz⟩ := hgP
      exact hfresh r' hr' g (hF.sees htr htrL hgH (hgp ▸ hlive r' hr') ⟨_, hz⟩) hgp ⟨z, hz⟩
    refine Or.inr ⟨fun r => Classical.choose (hvote r), ⟨fun r hr => ?_, fun r r' r'' hr hr' hr'' g hgp hgP => ?_⟩⟩
    · obtain ⟨heH, hep, heev, _⟩ := Classical.choose_spec (hvote r) hr
      exact ⟨hF.sees ht htL heH (by rw [hep]; exact hlive r hr) ⟨_, heev⟩, hep, heev⟩
    · obtain ⟨heH, _, _, hfresh⟩ := Classical.choose_spec (hvote r) hr
      obtain ⟨heH', _, _, hfresh'⟩ := Classical.choose_spec (hvote r') hr'
      exact ⟨fun h => hfresh' r'' hr'' g (mem_of_acc heH h) hgp hgP,
        fun h => hfresh r'' hr'' g (mem_of_acc heH' h) hgp hgP⟩

/-! ### Liveness 1 -/

/-- Every promise is for a proposed value. -/
theorem proposed_of_promise (hR : Rules σ Q row H) (hE : Env Q row H)
    (hecho : ∀ {t : World P S.EventType} {x : S.Value}, t ∈ H.val →
      t.event = MaybeEvent.some (σ.echo x) →
      ∃ s : World P S.EventType, s ≪ t ∧ s.event = MaybeEvent.some (σ.propose x))
    {g : World P S.EventType} (hg : g ∈ H.val) {y : S.Value}
    (hgev : g.event = MaybeEvent.some (σ.promise y)) :
    ∃ s : World P S.EventType, s ∈ H.val ∧ s.event = MaybeEvent.some (σ.propose y) := by
  obtain ⟨d, l, hd, hdev, _⟩ :=
    direct_of_sup hR hE _ (Nat.lt_succ_self _) hg (hR.promise? hg hgev).1
  have hdH := mem_of_acc hg hd
  obtain ⟨r, hr, _, _⟩ := hE.meet l l (Or.inl rfl)
  obtain ⟨ε, hε, _, hεev⟩ := (hR.direct? hdH hdev).2.1 r hr
  have hεH := mem_of_acc hdH hε
  obtain ⟨s, hs, hsev⟩ := hecho hεH hεev
  exact ⟨s, mem_of_acc hεH hs, hsev⟩

/-- **Liveness 1 (Happy Termination).** In a fair history that satisfies the
rules and the obligations: if only `x` is proposed and some live participant has
a tuple with the proposal in its past, then every live participant delivers `x`
for every learner of `Λ` whose quorum is live. -/
theorem livenessOne (hR : Rules σ Q row H) (hE : Env Q row H)
    (hecho : ∀ {t : World P S.EventType} {x : S.Value}, t ∈ H.val →
      t.event = MaybeEvent.some (σ.echo x) →
      ∃ s : World P S.EventType, s ≪ t ∧ s.event = MaybeEvent.some (σ.propose x))
    {Live : Set P} {Λ : Set S.Value} (hF : Fair H Live) (hFw : Forward σ Q row H Live Λ)
    {x : S.Value}
    (huniq : ∀ {s : World P S.EventType} {y : S.Value}, s ∈ H.val →
      s.event = MaybeEvent.some (σ.propose y) → y = x)
    (hobs : ∃ e s : World P S.EventType, e ∈ H.val ∧ e.place ∈ Live ∧ s ≪ e ∧
      s.event = MaybeEvent.some (σ.propose x))
    {l : S.Value} (hl : l ∈ Λ) (hlive : ∀ m, m ∈ Q l → m ∈ Live)
    {p : P} (hp : p ∈ Live) : Has H.val p (σ.deliver l x) := by
  -- a live participant that sees a proposal echoes `x`
  have hechoes : ∀ {t : World P S.EventType}, Terminal H t → t.place ∈ Live →
      (∃ s : World P S.EventType, s ≪ t ∧ ∃ y, s.event = MaybeEvent.some (σ.propose y)) →
      Has H.val t.place (σ.echo x) := by
    rintro t ht htL ⟨s, hs, y, hsev⟩
    obtain ⟨y', ε, hεH, hεp, hεev⟩ := hFw.echo! ht htL ⟨s, hs, hsev⟩
    obtain ⟨s', hs', hs'ev⟩ := hecho hεH hεev
    exact ⟨ε, hεH, hεp, huniq (mem_of_acc hεH hs') hs'ev ▸ hεev⟩
  -- the observer echoes, and so everybody sees a proposal and echoes
  obtain ⟨e₀, s₀, he₀H, he₀L, hs₀, hs₀ev⟩ := hobs
  obtain ⟨t₀, ht₀, ht₀p⟩ := hF.terminal e₀.place he₀L
  have hs₀t : s₀ ≪ t₀ := by
    rcases ht₀.2 e₀ he₀H ht₀p.symm with h | h
    · exact acc_trans ht₀.1 hs₀ h
    · exact h ▸ hs₀
  obtain ⟨ε₀, hε₀H, hε₀p, hε₀ev⟩ := hechoes ht₀ (ht₀p ▸ he₀L) ⟨s₀, hs₀t, x, hs₀ev⟩
  obtain ⟨s₁, hs₁, hs₁ev⟩ := hecho hε₀H hε₀ev
  have hechoAll : ∀ q, q ∈ Live → ∃ ε : World P S.EventType, ε ∈ H.val ∧ ε.place = q ∧
      ε.event = MaybeEvent.some (σ.echo x) := by
    intro q hq
    obtain ⟨tq, htq, htqp⟩ := hF.terminal q hq
    have hε₀t : ε₀ ≪ tq := hF.sees htq (htqp ▸ hq) hε₀H (hε₀p ▸ ht₀p ▸ he₀L) ⟨_, hε₀ev⟩
    exact htqp ▸ hechoes htq (htqp ▸ hq) ⟨s₁, acc_trans htq.1 hs₁ hε₀t, x, hs₁ev⟩
  -- so the quorum of `l` casts direct votes, and everybody sees them
  have hdirect : ∀ m, m ∈ Q l → Has H.val m (σ.direct l x) := by
    intro m hm
    obtain ⟨tm, htm, htmp⟩ := hF.terminal m (hlive m hm)
    have htmL : tm.place ∈ Live := htmp ▸ hlive m hm
    refine htmp ▸ hFw.direct! htm htmL hl (htmp ▸ hm) (fun m' hm' => ?_) ?_
    · obtain ⟨ε, hεH, hεp, hεev⟩ := hechoAll m' (hlive m' hm')
      exact ⟨ε, hF.sees htm htmL hεH (hεp ▸ hlive m' hm') ⟨_, hεev⟩, hεp, hεev⟩
    · rintro ⟨y, hy, g, hg, _, hgev⟩
      obtain ⟨s, hsH, hsev⟩ := proposed_of_promise hR hE hecho (mem_of_acc htm.1 hg) hgev
      exact hy (huniq hsH hsev)
  obtain ⟨t, ht, htp⟩ := hF.terminal p hp
  have htL : t.place ∈ Live := htp ▸ hp
  exact htp ▸ hFw.deliver! ht htL hl (delivered_at_terminal hF (Or.inl hdirect) hlive ht htL)

end Liveness

end ModalDistribution.LowerBound.BR
