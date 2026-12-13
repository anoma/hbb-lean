import ModalDistribution.LowerBound.BallotRecovery.BallotRecoveryLiveness

/-!
# Ballot recovery with exposures that change no row: the rules, and Agreement

`BallotRecovery.lean` treats topologies in which at most one participant is ever
exposed. Here any number of participants may be exposed, as long as **the common
row changes at most once**: every view has either the row of the end or the
largest row there is (`EnvF.two`). Exposures that change no row are free.

The rules are those of `docs/depth-gap.md`, Section 11.10, which the bounded
checker passed on topologies with such an exposure (`brk.py --slow 2 --ddeath
cert`), for one quorum per learner. They differ from the BR rules in two places.

* **Two recovery rounds.** Besides the promise there is a *preliminary vote*
  `S₁(l, x)`, cast when every member of the quorum of `l` is sequential in the
  view and has current promise `x`. The *decisive vote* `S₂(l, x)` needs in
  addition a preliminary vote from every member that has every promise of the
  quorum in view in its past (`Fresh`).
* **A direct vote dies on a certificate.** A direct vote for `x` is dead in a
  view when a participant that is sequential in it has a recovery vote, of
  either round, for another value and for a learner in the common row. One
  member's word is replaced by the promises of a whole quorum.

The fast path is unchanged: echo, direct vote, delivery, depth `4`.

## Why this is enough

The BR argument uses "a view that shows an exposure shows the only one, so
everybody else is honest". Here a participant can be sequential in a view and
exposed later: it says one thing in view and does another on a hidden branch.
Two facts replace the old one.

* In a view with the largest row, any two learners in a row meet in a
  participant that is sequential in the view, and it echoed once. So all direct
  votes there, hence all promises and recovery votes, are for one value.
* In a view with the row of the end, two learners in the row are in the row at
  the end, and their quorums share a participant that is never exposed.

The second recovery round does the rest: a decisive vote has a preliminary vote
of every member in its past, so a member that is sequential in a view containing
the decisive vote and a later promise of its own made that promise *after* its
preliminary vote, on the branch the view shows (`stepS`).

The definitions of `BR` that do not depend on the rules are reused: `Has`,
`Cur`, `Shows`, the death of a decisive vote `DeadT`, `AliveT`, the certificates
`DQuorum`, `TData`, `Delivered`, and the movers `MoverD`, `MoverT`.
-/

namespace ModalDistribution.LowerBound.BRF

open ModalDistribution.LowerBound.BR
  (Symbols Has IsPromise Cur Shows DeadT AliveT DQuorum TData TQuorum Delivered MoverD MoverT
    time_sub mem_of_acc acc_trans time_sub_of_acc acc_asymm seq_mono trichotomy tt_dead)
open scoped PreHistory

set_option autoImplicit false

variable {S : Signature} {P : Type}

/-! ## Vocabulary -/

/-- The preliminary vote `S₁(l, x)`. -/
def prelim (ρ : S.EventSymb) (l x : S.Value) : S.EventType := ⟨ρ, [l, x]⟩

theorem prelim_ne_promise {σ : Symbols S} {ρ : S.EventSymb} {l x y : S.Value} :
    prelim ρ l x ≠ σ.promise y := by
  intro h
  have := congrArg (fun e => e.args.length) h
  simp [prelim, BR.Symbols.promise] at this

section Defs

variable (σ : Symbols S) (ρ : S.EventSymb) (Q : S.Value → Set P)
  (row : PreHistory P S.EventType → S.Value → Prop)

/-- The tuple is a recovery vote, preliminary or decisive, for `(c, y)`. -/
def IsRecovery (e : World P S.EventType) (c y : S.Value) : Prop :=
  e.event = MaybeEvent.some (prelim ρ c y) ∨ e.event = MaybeEvent.some (σ.decisive c y)

/-- A direct vote for `x` is dead in the view: somebody sequential in it has a
recovery vote for another value, for a learner in the common row. -/
def DeadD (V : PreHistory P S.EventType) (x : S.Value) : Prop :=
  ∃ c y, y ≠ x ∧ row V c ∧ ∃ e : World P S.EventType, e ∈ V ∧
    isSequential (Event := S.EventType) e.place V ∧ IsRecovery σ ρ e c y

/-- Some direct vote for `(l, x)`, `l` in the common row, is not dead. -/
def AliveD (V : PreHistory P S.EventType) (l x : S.Value) : Prop :=
  row V l ∧ (∃ q, isSequential (Event := S.EventType) q V ∧ Has V q (σ.direct l x)) ∧
    ¬ DeadD σ ρ row V x

/-- `x` is supported in the view. -/
def Sup (V : PreHistory P S.EventType) (x : S.Value) : Prop :=
  ∃ l, AliveD σ ρ row V l x ∨ AliveT σ Q row V l x

/-- The tuple `e` has in its past every promise in the view by a member of the
quorum of `l`. -/
def Fresh (V : PreHistory P S.EventType) (l : S.Value) (e : World P S.EventType) : Prop :=
  ∀ r, r ∈ Q l → ∀ g : World P S.EventType, g ∈ V → g.place = r → IsPromise σ g → g ≪ e

/-- The backward rules. -/
structure Rules (H : History P S.EventType) : Prop where
  /-- A participant does not echo a second value after a first. -/
  echoNE : ∀ {t u : World P S.EventType} {x y : S.Value}, t ∈ H.val →
    t.event = MaybeEvent.some (σ.echo x) → u ≪ t → u.place = t.place →
    u.event = MaybeEvent.some (σ.echo y) → x = y
  /-- `D(l, x)`: by a member of the quorum, on an echo quorum of `l` for `x`, never
  after a promise of another value. -/
  direct? : ∀ {t : World P S.EventType} {l x : S.Value}, t ∈ H.val →
    t.event = MaybeEvent.some (σ.direct l x) →
    t.place ∈ Q l ∧ (∀ m, m ∈ Q l → Has t.time m (σ.echo x)) ∧
      ¬ ∃ y, y ≠ x ∧ Has t.time t.place (σ.promise y)
  /-- `R(x)`: `x` is the one supported value, and not the current promise. -/
  promise? : ∀ {t : World P S.EventType} {x : S.Value}, t ∈ H.val →
    t.event = MaybeEvent.some (σ.promise x) →
    Sup σ ρ Q row t.time x ∧ (∀ y, Sup σ ρ Q row t.time y → y = x) ∧
      ¬ Cur σ t.time t.place x
  /-- `S₁(l, x)`: by a member of the quorum, `l` in the common row, every member of
  the quorum sequential in the view and with current promise `x`. -/
  prelim? : ∀ {t : World P S.EventType} {l x : S.Value}, t ∈ H.val →
    t.event = MaybeEvent.some (prelim ρ l x) →
    t.place ∈ Q l ∧ row t.time l ∧
      ∀ r, r ∈ Q l → isSequential (Event := S.EventType) r t.time ∧ Cur σ t.time r x
  /-- `S₂(l, x)`: as `S₁`, and every member of the quorum has a preliminary vote
  with every promise of the quorum in view in its past. -/
  decisive? : ∀ {t : World P S.EventType} {l x : S.Value}, t ∈ H.val →
    t.event = MaybeEvent.some (σ.decisive l x) →
    t.place ∈ Q l ∧ row t.time l ∧
      ∀ r, r ∈ Q l → isSequential (Event := S.EventType) r t.time ∧ Cur σ t.time r x ∧
        ∃ s : World P S.EventType, s ≪ t ∧ s.place = r ∧
          s.event = MaybeEvent.some (prelim ρ l x) ∧ Fresh σ Q t.time l s
  /-- A delivery has a certificate in its past. -/
  deliver? : ∀ {t : World P S.EventType} {l x : S.Value}, t ∈ H.val →
    t.event = MaybeEvent.some (σ.deliver l x) → Delivered σ Q t.time l x

/-- The assumptions on the environment. Any number of participants may be
exposed; the common row changes at most once. -/
structure EnvF (H : History P S.EventType) : Prop where
  /-- Every quorum has a member that is never exposed. -/
  self : ∀ a, ∃ n, n ∈ Q a ∧ isSequential (Event := S.EventType) n H.val
  /-- In a view that exposes nobody beyond those exposed in the history, learners
  in the common row share a participant sequential in the view. -/
  meetS : ∀ {V : PreHistory P S.EventType} {a b : S.Value},
    (∀ p, isSequential (Event := S.EventType) p H.val → isSequential (Event := S.EventType) p V) →
    row V a → row V b → ∃ k, k ∈ Q a ∧ k ∈ Q b ∧ isSequential (Event := S.EventType) k V
  /-- The common row depends only on who is exposed, and shrinks with exposures. -/
  rowExp : ∀ {V V' : PreHistory P S.EventType} {l : S.Value},
    (∀ p, isSequential (Event := S.EventType) p V → isSequential (Event := S.EventType) p V') →
    row V l → row V' l
  /-- The row changes at most once: such a view has the row of the end, or the
  largest row there is. -/
  two : ∀ {V : PreHistory P S.EventType},
    (∀ p, isSequential (Event := S.EventType) p H.val → isSequential (Event := S.EventType) p V) →
    (∀ l, row V l → row H.val l) ∨ (∀ (V' : PreHistory P S.EventType) (l : S.Value), row V' l → row V l)

end Defs

section Basic

variable {σ : Symbols S} {ρ : S.EventSymb} {Q : S.Value → Set P}
  {row : PreHistory P S.EventType → S.Value → Prop} {H : History P S.EventType}

/-- Learners correlated at the end share a participant that is never exposed. -/
theorem EnvF.meet (h : EnvF Q row H) (a b : S.Value)
    (hab : a = b ∨ (row H.val a ∧ row H.val b)) :
    ∃ n, n ∈ Q a ∧ n ∈ Q b ∧ isSequential (Event := S.EventType) n H.val := by
  rcases hab with hab | ⟨ha, hb⟩
  · obtain ⟨n, hn, hs⟩ := h.self a
    exact ⟨n, hn, hab ▸ hn, hs⟩
  · exact h.meetS (fun _ hp => hp) ha hb

/-- The common row only shrinks. -/
theorem EnvF.rowAnti (h : EnvF Q row H) {V V' : PreHistory P S.EventType} {l : S.Value}
    (hsub : V ⊆ V') (hr : row V' l) : row V l :=
  h.rowExp (fun _ hs => seq_mono hsub hs) hr

/-- A view that shows no exposure has the largest row. -/
theorem EnvF.full_of_not_shows (h : EnvF Q row H) {V : PreHistory P S.EventType}
    (hns : ¬ Shows V) {V' : PreHistory P S.EventType} {l : S.Value} (hr : row V' l) : row V l :=
  h.rowExp (fun p _ => Classical.byContradiction fun hn => hns ⟨p, hn⟩) hr

theorem seq_of_mem {t : World P S.EventType} (ht : t ∈ H.val) (p : P)
    (hp : isSequential (Event := S.EventType) p H.val) :
    isSequential (Event := S.EventType) p t.time :=
  seq_mono (time_sub ht) hp

/-- Behind every supported value there is a direct vote for it, for a learner
that was in the common row when the vote was cast. -/
theorem direct_of_sup (hR : Rules σ ρ Q row H) (hE : EnvF Q row H) :
    ∀ (n : Nat) {t : World P S.EventType}, PreHistory.height t.time < n → t ∈ H.val →
      ∀ {y : S.Value}, Sup σ ρ Q row t.time y →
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
      obtain ⟨hpl, _, hall⟩ := hR.decisive? heH heev
      obtain ⟨g, hg, _, hgev, _⟩ := (hall e.place hpl).2.1
      have hgH := mem_of_acc heH hg
      have hlt' : PreHistory.height g.time < n :=
        Nat.lt_of_lt_of_le (Nat.lt_trans (PreHistory.height_lt_of_accessible hg)
          (PreHistory.height_lt_of_accessible he)) (Nat.le_of_lt_succ hlt)
      obtain ⟨d, l', hd, hdev, hrow'⟩ := ih hlt' hgH (hR.promise? hgH hgev).1
      exact ⟨d, l', acc_trans ht (acc_trans heH hd hg) he, hdev, hrow'⟩

/-- Two echoes of a participant that is sequential in a view containing both are
for the same value. -/
theorem echo_unique (hR : Rules σ ρ Q row H) {V : PreHistory P S.EventType} (hV : V ⊆ H.val)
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
theorem direct_unique (hR : Rules σ ρ Q row H) {t : World P S.EventType} (ht : t ∈ H.val)
    {k : P} (hk : isSequential (Event := S.EventType) k t.time) {l₁ l₂ u y : S.Value}
    (hk₁ : k ∈ Q l₁) (hk₂ : k ∈ Q l₂) {d₁ d₂ : World P S.EventType} (hd₁ : d₁ ≪ t) (hd₂ : d₂ ≪ t)
    (hev₁ : d₁.event = MaybeEvent.some (σ.direct l₁ u))
    (hev₂ : d₂.event = MaybeEvent.some (σ.direct l₂ y)) : u = y := by
  obtain ⟨e₁, he₁, hp₁, hee₁⟩ := (hR.direct? (mem_of_acc ht hd₁) hev₁).2.1 k hk₁
  obtain ⟨e₂, he₂, hp₂, hee₂⟩ := (hR.direct? (mem_of_acc ht hd₂) hev₂).2.1 k hk₂
  exact echo_unique hR (time_sub ht) hk (acc_trans ht he₁ hd₁) (acc_trans ht he₂ hd₂) hp₁ hp₂
    hee₁ hee₂

/-- **One value in a view with the largest row.** Two values that are each
supported somewhere in the past of such a view are equal. -/
theorem full_unique (hR : Rules σ ρ Q row H) (hE : EnvF Q row H) {t : World P S.EventType}
    (ht : t ∈ H.val)
    (hfull : ∀ (V' : PreHistory P S.EventType) (l : S.Value), row V' l → row t.time l)
    {d₁ d₂ : World P S.EventType} {l₁ l₂ u y : S.Value} (hd₁ : d₁ ≪ t) (hd₂ : d₂ ≪ t)
    (hev₁ : d₁.event = MaybeEvent.some (σ.direct l₁ u)) (hrow₁ : row d₁.time l₁)
    (hev₂ : d₂.event = MaybeEvent.some (σ.direct l₂ y)) (hrow₂ : row d₂.time l₂) : u = y := by
  obtain ⟨k, hk₁, hk₂, hk⟩ := hE.meetS (seq_of_mem ht) (hfull _ l₁ hrow₁) (hfull _ l₂ hrow₂)
  exact direct_unique hR ht hk hk₁ hk₂ hd₁ hd₂ hev₁ hev₂

/-- Behind a recovery vote there is a preliminary vote. -/
theorem prelim_of_recovery (hR : Rules σ ρ Q row H) {w e : World P S.EventType}
    (hw : w ∈ H.val) (he : e ≪ w) {c y : S.Value} (hrec : IsRecovery σ ρ e c y) :
    ∃ s : World P S.EventType, s ≪ w ∧ s.event = MaybeEvent.some (prelim ρ c y) := by
  rcases hrec with h | h
  · exact ⟨e, he, h⟩
  · obtain ⟨hpl, _, hall⟩ := hR.decisive? (mem_of_acc hw he) h
    obtain ⟨s, hs, _, hsev, _⟩ := (hall e.place hpl).2.2
    exact ⟨s, acc_trans hw hs he, hsev⟩

end Basic

/-! ## Agreement -/

section Agreement

variable {σ : Symbols S} {ρ : S.EventSymb} {Q : S.Value → Set P}
  {row : PreHistory P S.EventType → S.Value → Prop} {H : History P S.EventType}

/-! ### Movers after a delivery from direct votes -/

/-- **If a direct vote for `(a, u)` is dead in a view where `a` is in the row,
somebody honest in the quorum of `a` promised another value there.** In a view
with the largest row the certificate that kills the vote cannot exist. In a view
with the row of the end, the learner of the certificate stays, so its quorum
shares an honest member with the quorum of `a`, and that member promised. -/
theorem stepD (hR : Rules σ ρ Q row H) (hE : EnvF Q row H) {a u : S.Value}
    {w : World P S.EventType} (hw : w ∈ H.val) (hrow : row w.time a)
    {d : World P S.EventType} (hd : d ≪ w) (hdev : d.event = MaybeEvent.some (σ.direct a u))
    (hdead : DeadD σ ρ row w.time u) :
    ∃ g, MoverD σ Q row H a u g ∧ g ≪ w := by
  obtain ⟨c, y, hyu, hrowc, e, he, _, hrec⟩ := hdead
  obtain ⟨s, hs, hsev⟩ := prelim_of_recovery hR hw he hrec
  have hsH := mem_of_acc hw hs
  obtain ⟨hsQ, _, hcur⟩ := hR.prelim? hsH hsev
  rcases hE.two (seq_of_mem hw) with hfin | hfull
  · obtain ⟨k, hka, hkc, hk⟩ := hE.meet a c (Or.inr ⟨hfin a hrow, hfin c hrowc⟩)
    obtain ⟨g, hg, hgp, hgev, _⟩ := (hcur k hkc).2
    have hgw : g ≪ w := acc_trans hw hg hs
    exact ⟨g, ⟨mem_of_acc hw hgw, hgp ▸ hka, hgp ▸ hk, ⟨y, hyu, hgev⟩,
      hE.rowAnti (time_sub_of_acc hw hgw) hrow⟩, hgw⟩
  · exfalso
    obtain ⟨g, hg, _, hgev, _⟩ := (hcur s.place hsQ).2
    have hgH := mem_of_acc hsH hg
    obtain ⟨d', l', hd', hd'ev, hrow'⟩ :=
      direct_of_sup hR hE _ (Nat.lt_succ_self _) hgH (hR.promise? hgH hgev).1
    have hd'w : d' ≪ w := acc_trans hw (acc_trans hsH hd' hg) hs
    exact hyu (full_unique hR hE hw hfull hd hd'w hdev
      (hE.rowAnti (time_sub_of_acc hw hd) hrow) hd'ev hrow').symm

/-- After a delivery from direct votes nobody moves. -/
theorem no_moverD (hR : Rules σ ρ Q row H) (hE : EnvF Q row H) {a u : S.Value}
    (hD : DQuorum σ Q H.val a u) {g : World P S.EventType} (hg : MoverD σ Q row H a u g) :
    False := by
  have key : ∀ n : Nat, ∀ g : World P S.EventType, PreHistory.height g.time < n →
      MoverD σ Q row H a u g → False := by
    intro n
    induction n with
    | zero => intro g h _; exact Nat.not_lt_zero _ h
    | succ n ih =>
      intro g hlt hg
      obtain ⟨hgH, hgQ, hgseq, ⟨y, hyu, hgev⟩, hrow⟩ := hg
      obtain ⟨_, huniq, _⟩ := hR.promise? hgH hgev
      have hnosup : ¬ Sup σ ρ Q row g.time u := fun h => hyu (huniq u h).symm
      -- the mover's own direct vote lies in its past
      obtain ⟨d, hdH, hdp, hdev⟩ := hD g.place hgQ
      have hdg : d ≪ g := by
        rcases trichotomy hgseq hdH hgH hdp rfl with h | h | h
        · exact h
        · exact absurd ⟨y, hyu, ⟨g, h, hdp.symm, hgev⟩⟩ (hR.direct? hdH hdev).2.2
        · exact absurd (MaybeEvent.some.inj ((h ▸ hdev).symm.trans hgev)) σ.direct_ne_promise
      -- so that vote is dead in the mover's view
      have hdead : DeadD σ ρ row g.time u := by
        refine Classical.byContradiction fun hnd =>
          hnosup ⟨a, Or.inl ⟨hrow, ⟨g.place, ?_, ?_⟩, hnd⟩⟩
        · exact seq_mono (time_sub hgH) hgseq
        · exact ⟨d, hdg, hdp, hdev⟩
      obtain ⟨g', hg', hacc⟩ := stepD hR hE hgH hrow hdg hdev hdead
      exact ih g' (Nat.lt_of_lt_of_le (PreHistory.height_lt_of_accessible hacc)
        (Nat.le_of_lt_succ hlt)) hg'
  exact key _ g (Nat.lt_succ_self _) hg

/-! ### Movers after a delivery from decisive votes -/

/-- **If a decisive vote of the certificate for `(a, u)` is dead in a view where
`a` is in the row, somebody honest in the quorum of `a` promised after its own
decisive vote, in that view.** The member whose promise kills the vote is only
known to be sequential in the view. Its preliminary vote is in the past of the
dead vote, so its later promises lie after that preliminary vote on the branch
the view shows. The first of them needs another value to be supported. Direct
votes for that value are dead by the preliminary vote, so the support is a
decisive vote for a learner in the row. In a view with the largest row that is
impossible; in a view with the row of the end, the two quorums share an honest
member, which is the mover. -/
theorem stepS (hR : Rules σ ρ Q row H) (hE : EnvF Q row H) {a u : S.Value}
    {e : P → World P S.EventType} (he : TData σ Q H.val e a u)
    {w : World P S.EventType} (hw : w ∈ H.val) (hrow : row w.time a) {r : P} (hr : r ∈ Q a)
    (herw : e r ≪ w) (hdead : DeadT σ Q w.time (e r) a) :
    ∃ g, MoverT σ Q row H e a g ∧ g ≪ w := by
  obtain ⟨_, r', hr'Q, hr'seq, g', hg'w, hg'p, hg'P, hg'not⟩ := hdead
  obtain ⟨herH, _, herev⟩ := he.mem r hr
  obtain ⟨_, _, hall⟩ := hR.decisive? herH herev
  -- the preliminary vote of `r'` behind the decisive vote of `r`
  obtain ⟨s', hs'er, hs'p, hs'ev, hfresh⟩ := (hall r' hr'Q).2.2
  have hs'w : s' ≪ w := acc_trans hw hs'er herw
  have hs'H := mem_of_acc hw hs'w
  -- `r'` promised after it, in view
  have hs'g' : s' ≪ g' := by
    rcases hr'seq s' g' hs'w hg'w hs'p hg'p with h | h | h
    · exact h
    · exact absurd (acc_trans herH h hs'er) hg'not
    · obtain ⟨z, hz⟩ := hg'P
      exact absurd (MaybeEvent.some.inj ((h ▸ hs'ev).symm.trans hz)) prelim_ne_promise
  obtain ⟨_, _, hcurs'⟩ := hR.prelim? hs'H hs'ev
  obtain ⟨ω, hω, hωp, hωev, hωlast⟩ := (hcurs' r' hr'Q).2
  have hωH := mem_of_acc hs'H hω
  have key : ∀ n : Nat, ∀ g₁ : World P S.EventType, PreHistory.height g₁.time < n → g₁ ≪ w →
      g₁.place = r' → IsPromise σ g₁ → s' ≪ g₁ → ∃ g, MoverT σ Q row H e a g ∧ g ≪ w := by
    intro n
    induction n with
    | zero => intro g₁ h; exact absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro g₁ hlt hg₁w hg₁p hg₁P hs'g₁
      have hg₁H := mem_of_acc hw hg₁w
      -- take the first promise of `r'` after its preliminary vote
      refine Classical.byCases (p := ∃ g₂ : World P S.EventType, g₂ ≪ g₁ ∧ g₂.place = r' ∧
          IsPromise σ g₂ ∧ s' ≪ g₂) ?_ ?_
      · rintro ⟨g₂, hg₂g₁, hg₂p, hg₂P, hs'g₂⟩
        exact ih g₂ (Nat.lt_of_lt_of_le (PreHistory.height_lt_of_accessible hg₂g₁)
          (Nat.le_of_lt_succ hlt)) (acc_trans hw hg₂g₁ hg₁w) hg₂p hg₂P hs'g₂
      · intro hfirst
        -- before it, the current promise of `r'` is still `u`
        have hcur : Cur σ g₁.time r' u := by
          refine ⟨ω, acc_trans hg₁H hω hs'g₁, hωp, hωev, fun g₂ hg₂ hg₂p hg₂P => ?_⟩
          rcases hr'seq g₂ s' (acc_trans hw hg₂ hg₁w) hs'w hg₂p hs'p with h | h | h
          · exact hωlast g₂ h hg₂p hg₂P
          · exact absurd ⟨g₂, hg₂, hg₂p, hg₂P, h⟩ hfirst
          · obtain ⟨z, hz⟩ := hg₂P
            exact absurd (MaybeEvent.some.inj ((h ▸ hz).symm.trans hs'ev)).symm prelim_ne_promise
        obtain ⟨y₁, hg₁ev⟩ := hg₁P
        obtain ⟨hsup, _, hncur⟩ := hR.promise? hg₁H hg₁ev
        have hy₁u : y₁ ≠ u := fun h => hncur (by rw [hg₁p, h]; exact hcur)
        have hsubW : g₁.time ⊆ w.time := time_sub_of_acc hw hg₁w
        have hrowW : row g₁.time a := hE.rowAnti hsubW hrow
        have hr'seqW : isSequential (Event := S.EventType) r' g₁.time := seq_mono hsubW hr'seq
        -- the support of the new value is a decisive vote
        have hsup' := hsup
        obtain ⟨c, hA | ⟨hrowc, ec, hec, _, hecev, hecalive⟩⟩ := hsup
        · exact absurd ⟨a, u, fun h => hy₁u h.symm, hrowW, s', hs'g₁,
            by rw [hs'p]; exact hr'seqW, Or.inl hs'ev⟩ hA.2.2
        · refine Classical.byCases (p := ∀ (V' : PreHistory P S.EventType) (l : S.Value),
            row V' l → row g₁.time l) (fun hfull => ?_) (fun hnfull => ?_)
          · -- the largest row: one value
            exfalso
            obtain ⟨d₁, l₁, hd₁, hd₁ev, hrow₁⟩ :=
              direct_of_sup hR hE _ (Nat.lt_succ_self _) hωH (hR.promise? hωH hωev).1
            obtain ⟨d₂, l₂, hd₂, hd₂ev, hrow₂⟩ :=
              direct_of_sup hR hE _ (Nat.lt_succ_self _) hg₁H hsup'
            have hd₁g₁ : d₁ ≪ g₁ := acc_trans hg₁H (acc_trans hs'H hd₁ hω) hs'g₁
            exact hy₁u (full_unique hR hE hg₁H hfull hd₁g₁ hd₂ hd₁ev hrow₁ hd₂ev hrow₂).symm
          · -- the row of the end, and an exposure shows
            have hfin : ∀ l, row g₁.time l → row H.val l :=
              (hE.two (seq_of_mem hg₁H)).resolve_right hnfull
            have hshowsW : Shows g₁.time := Classical.byContradiction fun hns =>
              hnfull (fun V' l hr' => hE.full_of_not_shows hns hr')
            obtain ⟨k, hka, hkc, hk⟩ := hE.meet a c (Or.inr ⟨hfin a hrowW, hfin c hrowc⟩)
            have hkW : isSequential (Event := S.EventType) k g₁.time := seq_of_mem hg₁H k hk
            have hecH := mem_of_acc hg₁H hec
            -- the promise of `k` behind the decisive vote for `c`
            obtain ⟨py, hpy, hpyp, hpyev, hpylast⟩ := ((hR.decisive? hecH hecev).2.2 k hkc).2.1
            -- the promise of `k` behind the decisive vote of `r`
            obtain ⟨pu, hpu, hpup, hpuev, hpulast⟩ := (hall k hka).2.1
            have hpus' : pu ≪ s' := hfresh k hka pu hpu hpup ⟨u, hpuev⟩
            have hpuW : pu ≪ g₁ := acc_trans hg₁H hpus' hs'g₁
            -- the vote for `c` is not dead, so it has that promise in its past
            have hpuec : pu ≪ ec := Classical.byContradiction fun hno =>
              hecalive ⟨hshowsW, k, hkc, hkW, pu, hpuW, hpup, ⟨u, hpuev⟩, hno⟩
            have hpupy : pu ≪ py := by
              rcases hpylast pu hpuec hpup ⟨u, hpuev⟩ with h | h
              · exact absurd (σ.promise_inj
                  (MaybeEvent.some.inj ((h ▸ hpuev).symm.trans hpyev))).symm hy₁u
              · exact h
            -- so the later promise of `k` is outside the basis
            obtain ⟨hekH, hekp, hekev⟩ := he.mem k hka
            have hnot : ¬ py ≪ e k := by
              intro h
              have h' : py ≪ e r := (he.same k r k hka hr hka py hpyp ⟨y₁, hpyev⟩).mp h
              rcases hpulast py h' hpyp ⟨y₁, hpyev⟩ with h'' | h''
              · exact absurd (h'' ▸ hpupy) (PreHistory.accessible_irrefl _)
              · exact acc_asymm hpupy h''
            have hpyH := mem_of_acc hecH hpy
            have hafter : e k ≪ py := by
              rcases trichotomy hk hekH hpyH hekp hpyp with h | h | h
              · exact h
              · exact absurd h hnot
              · exact absurd (MaybeEvent.some.inj ((h ▸ hekev).symm.trans hpyev))
                  σ.decisive_ne_promise
            have hpyw : py ≪ w := acc_trans hw (acc_trans hg₁H hpy hec) hg₁w
            exact ⟨py, ⟨hpyH, hpyp ▸ hka, hpyp ▸ hk, ⟨y₁, hpyev⟩, hpyp ▸ hafter,
              hE.rowAnti (time_sub_of_acc hw hpyw) hrow⟩, hpyw⟩
  exact key _ g' (Nat.lt_succ_self _) hg'w hg'p hg'P hs'g'

/-- After a delivery from decisive votes on one basis, a mover has a mover in
its past. -/
theorem stepT (hR : Rules σ ρ Q row H) (hE : EnvF Q row H) {a u : S.Value}
    {e : P → World P S.EventType} (he : TData σ Q H.val e a u)
    {g : World P S.EventType} (hg : MoverT σ Q row H e a g) :
    ∃ g', MoverT σ Q row H e a g' ∧ g' ≪ g := by
  obtain ⟨hgH, hgQ, hgseq, hgP, heg, hrow⟩ := hg
  obtain ⟨hemH, hemp, hemev⟩ := he.mem g.place hgQ
  -- either the mover has an earlier promise after its vote, or this is the first
  refine Classical.byCases (p := ∃ g' : World P S.EventType, g' ≪ g ∧ g'.place = g.place ∧
      IsPromise σ g' ∧ e g.place ≪ g') ?_ ?_
  · rintro ⟨g', hg'g, hg'p, hg'P, heg'⟩
    exact ⟨g', ⟨mem_of_acc hgH hg'g, hg'p ▸ hgQ, hg'p ▸ hgseq, hg'P, hg'p ▸ heg',
      hE.rowAnti (time_sub_of_acc hgH hg'g) hrow⟩, hg'g⟩
  · intro hfirst
    -- the current promise in the mover's view is still the one of the basis
    obtain ⟨_, _, hcurAll⟩ := hR.decisive? hemH hemev
    obtain ⟨g₀, hg₀mem, hg₀p, hg₀ev, hg₀last⟩ := (hcurAll g.place hgQ).2.1
    have hcur : Cur σ g.time g.place u := by
      refine ⟨g₀, acc_trans hgH hg₀mem heg, hg₀p, hg₀ev, fun g'' hg''mem hg''p hg''P => ?_⟩
      rcases trichotomy hgseq (mem_of_acc hgH hg''mem) hemH hg''p hemp with h | h | h
      · exact hg₀last g'' h hg''p hg''P
      · exact absurd ⟨g'', hg''mem, hg''p, hg''P, h⟩ hfirst
      · obtain ⟨z, hz⟩ := hg''P
        exact absurd (MaybeEvent.some.inj ((h ▸ hz).symm.trans hemev)).symm σ.decisive_ne_promise
    obtain ⟨y, hgev⟩ := hgP
    obtain ⟨_, huniq, hncur⟩ := hR.promise? hgH hgev
    have hyu : y ≠ u := fun h => hncur (h ▸ hcur)
    have hnosup : ¬ Sup σ ρ Q row g.time u := fun h => hyu (huniq u h).symm
    -- so the mover's decisive vote is dead in its view
    have hdead : DeadT σ Q g.time (e g.place) a := by
      refine Classical.byContradiction fun hnd =>
        hnosup ⟨a, Or.inr ⟨hrow, e g.place, heg, ?_, hemev, hnd⟩⟩
      exact hemp.symm ▸ seq_mono (time_sub hgH) hgseq
    exact stepS hR hE he hgH hrow hgQ heg hdead

/-- After a delivery from decisive votes on one basis nobody moves. -/
theorem no_moverT (hR : Rules σ ρ Q row H) (hE : EnvF Q row H) {a u : S.Value}
    {e : P → World P S.EventType} (he : TData σ Q H.val e a u)
    {g : World P S.EventType} (hg : MoverT σ Q row H e a g) : False := by
  have key : ∀ n : Nat, ∀ g : World P S.EventType, PreHistory.height g.time < n →
      MoverT σ Q row H e a g → False := by
    intro n
    induction n with
    | zero => intro g h _; exact Nat.not_lt_zero _ h
    | succ n ih =>
      intro g hlt hg
      obtain ⟨g', hg', hacc⟩ := stepT hR hE he hg
      exact ih g' (Nat.lt_of_lt_of_le (PreHistory.height_lt_of_accessible hacc)
        (Nat.le_of_lt_succ hlt)) hg'
  exact key _ g (Nat.lt_succ_self _) hg

/-! ### The three cases -/

/-- If `a` is correlated with `b` at the end, `a` is in the common row at
everything in the past of a decisive vote for `b`. -/
theorem row_of_corr (hR : Rules σ ρ Q row H) (hE : EnvF Q row H) {a b x : S.Value}
    (hcorr : a = b ∨ (row H.val a ∧ row H.val b))
    {t g : World P S.EventType} (ht : t ∈ H.val)
    (htev : t.event = MaybeEvent.some (σ.decisive b x)) (hg : g ≪ t) : row g.time a := by
  rcases hcorr with rfl | ⟨ha, _⟩
  · exact hE.rowAnti (time_sub_of_acc ht hg) (hR.decisive? ht htev).2.1
  · exact hE.rowAnti (fun s hs => mem_of_acc (mem_of_acc ht hg) hs) ha

/-- A delivery from direct votes and a delivery from decisive votes agree. -/
theorem agree_DT (hR : Rules σ ρ Q row H) (hE : EnvF Q row H) {a b u u' : S.Value}
    (hcorr : a = b ∨ (row H.val a ∧ row H.val b))
    (hD : DQuorum σ Q H.val a u) (hT : TQuorum σ Q H.val b u') : u = u' := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨n, hna, hnb, hn⟩ := hE.meet a b hcorr
  obtain ⟨e, he⟩ := hT
  obtain ⟨henH, henp, henev⟩ := he.mem n hnb
  -- the promise on which `n` cast its decisive vote
  obtain ⟨g, hgmem, hgp, hgev, _⟩ := ((hR.decisive? henH henev).2.2 n hnb).2.1
  have hgH := mem_of_acc henH hgmem
  exact no_moverD hR hE hD (g := g) ⟨hgH, hgp ▸ hna, hgp ▸ hn, ⟨u', fun h => hne h.symm, hgev⟩,
    row_of_corr hR hE hcorr henH henev hgmem⟩

/-- Two deliveries from decisive votes: the common member's promise behind the
first cannot be earlier than its promise behind the second. -/
theorem agree_TT_aux (hR : Rules σ ρ Q row H) (hE : EnvF Q row H) {a b u u' : S.Value}
    (hcorr : a = b ∨ (row H.val a ∧ row H.val b))
    {ea eb : P → World P S.EventType} (hea : TData σ Q H.val ea a u)
    (heb : TData σ Q H.val eb b u') {n : P} (hna : n ∈ Q a) (hnb : n ∈ Q b)
    (hn : isSequential (Event := S.EventType) n H.val)
    {g₁ g₂ : World P S.EventType}
    (hg₁last : ∀ g' : World P S.EventType, g' ∈ (ea n).time → g'.place = n → IsPromise σ g' →
      g' = g₁ ∨ g' ≪ g₁)
    (hg₂mem : g₂ ≪ eb n) (hg₂p : g₂.place = n)
    (hg₂ev : g₂.event = MaybeEvent.some (σ.promise u')) (h₁₂ : g₁ ≪ g₂) : False := by
  obtain ⟨heaH, heap, heaev⟩ := hea.mem n hna
  obtain ⟨hebH, _, hebev⟩ := heb.mem n hnb
  have hg₂H := mem_of_acc hebH hg₂mem
  -- the later promise comes after the first decisive vote
  have hafter : ea n ≪ g₂ := by
    rcases trichotomy hn heaH hg₂H heap hg₂p with h | h | h
    · exact h
    · rcases hg₁last g₂ h hg₂p ⟨u', hg₂ev⟩ with h' | h'
      · exact absurd (h' ▸ h₁₂) (PreHistory.accessible_irrefl _)
      · exact (acc_asymm h₁₂ h').elim
    · exact absurd (MaybeEvent.some.inj ((h ▸ heaev).symm.trans hg₂ev)) σ.decisive_ne_promise
  exact no_moverT hR hE hea (g := g₂) ⟨hg₂H, hg₂p ▸ hna, hg₂p ▸ hn, ⟨u', hg₂ev⟩, hg₂p ▸ hafter,
    row_of_corr hR hE hcorr hebH hebev hg₂mem⟩

/-- **Agreement.** Under the rules and the assumptions on the environment, two
learners that are correlated at the end (equal, or both in the common row) do
not have certificates for different values. -/
theorem agreement (hR : Rules σ ρ Q row H) (hE : EnvF Q row H) {a b u u' : S.Value}
    (hcorr : a = b ∨ (row H.val a ∧ row H.val b))
    (ha : Delivered σ Q H.val a u) (hb : Delivered σ Q H.val b u') : u = u' := by
  have hcorr' : b = a ∨ (row H.val b ∧ row H.val a) := by
    rcases hcorr with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.2, h.1⟩
  rcases ha with hDa | hTa <;> rcases hb with hDb | hTb
  · -- two deliveries from direct votes: the common member echoed once
    obtain ⟨n, hna, hnb, hn⟩ := hE.meet a b hcorr
    obtain ⟨d₁, hd₁H, hd₁p, hd₁ev⟩ := hDa n hna
    obtain ⟨d₂, hd₂H, hd₂p, hd₂ev⟩ := hDb n hnb
    obtain ⟨e₁, he₁mem, he₁p, he₁ev⟩ := (hR.direct? hd₁H hd₁ev).2.1 n hna
    obtain ⟨e₂, he₂mem, he₂p, he₂ev⟩ := (hR.direct? hd₂H hd₂ev).2.1 n hnb
    exact echo_unique hR (fun _ h => h) hn (mem_of_acc hd₁H he₁mem) (mem_of_acc hd₂H he₂mem)
      he₁p he₂p he₁ev he₂ev
  · exact agree_DT hR hE hcorr hDa hTb
  · exact (agree_DT hR hE hcorr' hDb hTa).symm
  · -- two deliveries from decisive votes: compare the promises of the common member
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨n, hna, hnb, hn⟩ := hE.meet a b hcorr
    obtain ⟨ea, hea⟩ := hTa
    obtain ⟨eb, heb⟩ := hTb
    obtain ⟨heaH, _, heaev⟩ := hea.mem n hna
    obtain ⟨hebH, _, hebev⟩ := heb.mem n hnb
    obtain ⟨g₁, hg₁mem, hg₁p, hg₁ev, hg₁last⟩ := ((hR.decisive? heaH heaev).2.2 n hna).2.1
    obtain ⟨g₂, hg₂mem, hg₂p, hg₂ev, hg₂last⟩ := ((hR.decisive? hebH hebev).2.2 n hnb).2.1
    rcases trichotomy hn (mem_of_acc heaH hg₁mem) (mem_of_acc hebH hg₂mem) hg₁p hg₂p with h | h | h
    · exact agree_TT_aux hR hE hcorr hea heb hna hnb hn hg₁last hg₂mem hg₂p hg₂ev h
    · exact agree_TT_aux hR hE hcorr' heb hea hnb hna hn hg₂last hg₁mem hg₁p hg₁ev h
    · exact hne (σ.promise_inj (MaybeEvent.some.inj ((h ▸ hg₁ev).symm.trans hg₂ev)))

/-- **Agreement for delivery events.** Two deliveries for learners correlated at
the end carry the same value. -/
theorem agreement_events (hR : Rules σ ρ Q row H) (hE : EnvF Q row H) {a b u u' : S.Value}
    (hcorr : a = b ∨ (row H.val a ∧ row H.val b))
    {t t' : World P S.EventType} (ht : t ∈ H.val) (ht' : t' ∈ H.val)
    (hev : t.event = MaybeEvent.some (σ.deliver a u))
    (hev' : t'.event = MaybeEvent.some (σ.deliver b u')) : u = u' :=
  agreement hR hE hcorr ((hR.deliver? ht hev).mono (time_sub ht))
    ((hR.deliver? ht' hev').mono (time_sub ht'))

/-! ## At most one supported value -/

/-- **At most one value is supported in a view.** A decisive vote for a learner
in the row kills every direct vote for another value. Two direct votes, or two
decisive votes in a view that shows an exposure, are compared through the
participant common to the two quorums and sequential in the view. Two decisive
votes in a view that shows no exposure go back to direct votes. -/
theorem sup_unique (hR : Rules σ ρ Q row H) (hE : EnvF Q row H) {t : World P S.EventType}
    (ht : t ∈ H.val) {u y : S.Value} (hu : Sup σ ρ Q row t.time u)
    (hy : Sup σ ρ Q row t.time y) : u = y := by
  refine Classical.byContradiction fun hne => ?_
  have hu' := hu
  have hy' := hy
  obtain ⟨l₁, hX⟩ := hu
  obtain ⟨l₂, hY⟩ := hy
  have hrow₁ : row t.time l₁ := by rcases hX with h | h <;> exact h.1
  have hrow₂ : row t.time l₂ := by rcases hY with h | h <;> exact h.1
  obtain ⟨k, hk₁, hk₂, hk⟩ := hE.meetS (seq_of_mem ht) hrow₁ hrow₂
  rcases hX with ⟨_, ⟨_, _, d₁, hd₁, _, hev₁⟩, hnd₁⟩ | ⟨_, e₁, he₁, hs₁, hev₁, hnd₁⟩ <;>
    rcases hY with ⟨_, ⟨_, _, d₂, hd₂, _, hev₂⟩, hnd₂⟩ | ⟨_, e₂, he₂, hs₂, hev₂, hnd₂⟩
  · exact hne (direct_unique hR ht hk hk₁ hk₂ hd₁ hd₂ hev₁ hev₂)
  · exact hnd₁ ⟨l₂, y, fun h => hne h.symm, hrow₂, e₂, he₂, hs₂, Or.inr hev₂⟩
  · exact hnd₂ ⟨l₁, u, hne, hrow₁, e₁, he₁, hs₁, Or.inr hev₁⟩
  · refine Classical.byCases (p := Shows t.time) (fun hshows => ?_) (fun hns => ?_)
    · obtain ⟨g₁, hg₁, hg₁p, hg₁ev, hlast₁⟩ :=
        ((hR.decisive? (mem_of_acc ht he₁) hev₁).2.2 k hk₁).2.1
      obtain ⟨g₂, hg₂, hg₂p, hg₂ev, hlast₂⟩ :=
        ((hR.decisive? (mem_of_acc ht he₂) hev₂).2.2 k hk₂).2.1
      have hg₁t := acc_trans ht hg₁ he₁
      have hg₂t := acc_trans ht hg₂ he₂
      rcases hk g₁ g₂ hg₁t hg₂t hg₁p hg₂p with h | h | h
      · exact absurd (tt_dead hshows hk hk₁ hlast₁ hg₂t hg₂p ⟨y, hg₂ev⟩ h) hnd₁
      · exact absurd (tt_dead hshows hk hk₂ hlast₂ hg₁t hg₁p ⟨u, hg₁ev⟩ h) hnd₂
      · exact hne (σ.promise_inj (MaybeEvent.some.inj ((h ▸ hg₁ev).symm.trans hg₂ev)))
    · obtain ⟨d₁, l₁', hd₁, hd₁ev, hr₁⟩ := direct_of_sup hR hE _ (Nat.lt_succ_self _) ht hu'
      obtain ⟨d₂, l₂', hd₂, hd₂ev, hr₂⟩ := direct_of_sup hR hE _ (Nat.lt_succ_self _) ht hy'
      exact hne (full_unique hR hE ht (fun V' l hr => hE.full_of_not_shows hns hr)
        hd₁ hd₂ hd₁ev hr₁ hd₂ev hr₂)

end Agreement

end ModalDistribution.LowerBound.BRF
