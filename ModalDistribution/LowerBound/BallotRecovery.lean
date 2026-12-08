import ModalDistribution.Core.Model

/-!
# Ballot recovery with budget one: the rules, and Agreement

The BR rules of `docs/depth-gap.md`, Section 11.9: a broadcast protocol for
topologies in which at most one participant is ever exposed, with a fast path
of depth `4` and a recovery path in which nobody is told in what order to act.
This file states the rules and proves **Agreement**. Liveness, fair completion
and hiding completion are not treated here.

Everything is stated on a history, a quorum for each learner, and a predicate
saying which learners are in the common row at a view. Nothing depends on the
interpretation of predicates in a model.

## The rules

Besides echoing, a participant has three kinds of event.

* `D(l, x)`, a *direct vote*: it sees an echo of `x` from every member of the
  quorum of `l`, and has never promised another value.
* `R(x)`, a *promise*. A participant's *current* promise is its latest. The
  causal order of its own promises plays the part of a ballot number.
* `T(l, x)`, a *decisive vote*, for `l` in the common row: every member of the
  quorum of `l` is sequential in the voter's view and has current promise `x`.
  The promises in the voter's past are the *basis* of the vote.

`l` *delivers* `x` from direct votes of its whole quorum, or from decisive votes
of its whole quorum cast on the same basis.

In a view that shows an exposure, a direct vote for `(l, x)` is *dead* when a
member of the quorum that is sequential in the view has promised another value,
and a decisive vote is dead when such a member has a promise that is not in the
past of the vote. A value is *supported* in a view when some participant that is
sequential in it has a direct or decisive vote for that value, for a learner in
the common row, that is not dead. A participant promises `x` only when `x` is
the one supported value in its view and its current promise is not `x`.

## The assumptions (`Env`)

* at most one participant is ever exposed;
* learners that are correlated at the end (equal, or both in the common row)
  have a participant in both quorums that is never exposed;
* a learner in the common row at a view is in the common row at every smaller
  view.

## The argument

Call a member of a delivering quorum a *mover* if, after its part in the
delivery, it makes a further promise. A mover needs its own vote to be dead in
its view, and the evidence for that is a promise of another member, which is
then a mover that moved causally earlier (`stepD`, `stepT`). So there is no
mover (`no_moverD`, `no_moverT`). A participant in both quorums of two
deliveries of different values would be one.
-/

namespace ModalDistribution.LowerBound.BR

open scoped PreHistory

set_option autoImplicit false

variable {S : Signature} {P : Type}

/-! ## Histories -/

section Histories

variable {H : History P S.EventType}

theorem time_sub {t : World P S.EventType} (ht : t ∈ H.val) : t.time ⊆ H.val :=
  History.subset_of_happensBefore (H := H) (History.happensBefore_of_mem ht)

theorem mem_of_acc {t u : World P S.EventType} (ht : t ∈ H.val) (hu : u ≪ t) : u ∈ H.val :=
  time_sub ht u hu

theorem acc_trans {t u v : World P S.EventType} (ht : t ∈ H.val) (huv : u ≪ v) (hvt : v ≪ t) :
    u ≪ t :=
  accessible_trans (H := H) (Or.inl (History.happensBefore_of_mem ht)) huv hvt

/-- The past of an earlier tuple is part of the past of a later one. -/
theorem time_sub_of_acc {t u : World P S.EventType} (ht : t ∈ H.val) (hu : u ≪ t) :
    u.time ⊆ t.time :=
  fun _ hs => acc_trans ht hs hu

theorem acc_asymm {t u : World P S.EventType} (h₁ : u ≪ t) (h₂ : t ≪ u) : False :=
  Nat.lt_irrefl _ (Nat.lt_trans (PreHistory.height_lt_of_accessible h₁)
    (PreHistory.height_lt_of_accessible h₂))

theorem seq_mono {p : P} {V V' : PreHistory P S.EventType} (hsub : V ⊆ V')
    (hs : isSequential (Event := S.EventType) p V') : isSequential (Event := S.EventType) p V :=
  fun t₁ t₂ h₁ h₂ hp₁ hp₂ => hs t₁ t₂ (hsub _ h₁) (hsub _ h₂) hp₁ hp₂

end Histories

/-! ## Vocabulary -/

/-- The event symbols of the rules. Arities keep promises apart from votes; no
further distinctness is needed for Agreement. -/
structure Symbols (S : Signature) where
  proposeSymb : S.EventSymb
  echoSymb : S.EventSymb
  directSymb : S.EventSymb
  promiseSymb : S.EventSymb
  decisiveSymb : S.EventSymb
  deliverSymb : S.EventSymb

namespace Symbols

variable (σ : Symbols S)

def propose (x : S.Value) : S.EventType := ⟨σ.proposeSymb, [x]⟩
def echo (x : S.Value) : S.EventType := ⟨σ.echoSymb, [x]⟩
def direct (l x : S.Value) : S.EventType := ⟨σ.directSymb, [l, x]⟩
def promise (x : S.Value) : S.EventType := ⟨σ.promiseSymb, [x]⟩
def decisive (l x : S.Value) : S.EventType := ⟨σ.decisiveSymb, [l, x]⟩
def deliver (l x : S.Value) : S.EventType := ⟨σ.deliverSymb, [l, x]⟩

theorem promise_inj {x y : S.Value} (h : σ.promise x = σ.promise y) : x = y := by
  have := congrArg Signature.Event.args h
  simpa [promise] using this

theorem echo_inj {x y : S.Value} (h : σ.echo x = σ.echo y) : x = y := by
  have := congrArg Signature.Event.args h
  simpa [echo] using this

theorem direct_ne_promise {l x y : S.Value} : σ.direct l x ≠ σ.promise y := by
  intro h
  have := congrArg (fun e => e.args.length) h
  simp [direct, promise] at this

theorem decisive_ne_promise {l x y : S.Value} : σ.decisive l x ≠ σ.promise y := by
  intro h
  have := congrArg (fun e => e.args.length) h
  simp [decisive, promise] at this

end Symbols

/-! ## Views -/

section Defs

variable (σ : Symbols S) (Q : S.Value → Set P)
  (row : PreHistory P S.EventType → S.Value → Prop)

/-- `p` has the event `E` in the view. -/
def Has (V : PreHistory P S.EventType) (p : P) (E : S.EventType) : Prop :=
  ∃ t : World P S.EventType, t ∈ V ∧ t.place = p ∧ t.event = MaybeEvent.some E

/-- The tuple is a promise. -/
def IsPromise (g : World P S.EventType) : Prop :=
  ∃ x, g.event = MaybeEvent.some (σ.promise x)

/-- The current promise of `r` in the view is for `x`: some promise of `x` by
`r` has every other promise of `r` in its past. -/
def Cur (V : PreHistory P S.EventType) (r : P) (x : S.Value) : Prop :=
  ∃ g : World P S.EventType, g ∈ V ∧ g.place = r ∧ g.event = MaybeEvent.some (σ.promise x) ∧
    ∀ g' : World P S.EventType, g' ∈ V → g'.place = r → IsPromise σ g' → g' = g ∨ g' ≪ g

/-- The view shows an exposure. -/
def Shows (V : PreHistory P S.EventType) : Prop :=
  ∃ z : P, ¬ isSequential (Event := S.EventType) z V

/-- A direct vote for `(l, x)` is dead in the view. -/
def DeadD (V : PreHistory P S.EventType) (l x : S.Value) : Prop :=
  Shows V ∧ ∃ r, r ∈ Q l ∧ isSequential (Event := S.EventType) r V ∧
    ∃ y, y ≠ x ∧ Has V r (σ.promise y)

/-- The decisive vote `e` for `l` is dead in the view. -/
def DeadT (V : PreHistory P S.EventType) (e : World P S.EventType) (l : S.Value) : Prop :=
  Shows V ∧ ∃ r, r ∈ Q l ∧ isSequential (Event := S.EventType) r V ∧
    ∃ g : World P S.EventType, g ∈ V ∧ g.place = r ∧ IsPromise σ g ∧ ¬ g ≪ e

/-- Some direct vote for `(l, x)`, `l` in the common row, is not dead. -/
def AliveD (V : PreHistory P S.EventType) (l x : S.Value) : Prop :=
  row V l ∧ (∃ q, isSequential (Event := S.EventType) q V ∧ Has V q (σ.direct l x)) ∧
    ¬ DeadD σ Q V l x

/-- Some decisive vote for `(l, x)`, `l` in the common row, is not dead. -/
def AliveT (V : PreHistory P S.EventType) (l x : S.Value) : Prop :=
  row V l ∧ ∃ e : World P S.EventType, e ∈ V ∧ isSequential (Event := S.EventType) e.place V ∧
    e.event = MaybeEvent.some (σ.decisive l x) ∧ ¬ DeadT σ Q V e l

/-- `x` is supported in the view. -/
def Sup (V : PreHistory P S.EventType) (x : S.Value) : Prop :=
  ∃ l, AliveD σ Q row V l x ∨ AliveT σ Q row V l x

/-- Direct votes for `(l, x)` from the whole quorum of `l`. -/
def DQuorum (V : PreHistory P S.EventType) (l x : S.Value) : Prop :=
  ∀ m, m ∈ Q l → Has V m (σ.direct l x)

/-- `e` gives every member of the quorum of `l` a decisive vote for `(l, x)` in
the view, and all these votes have the same promises of quorum members in their
past: they were cast on the same basis. -/
structure TData (V : PreHistory P S.EventType) (e : P → World P S.EventType)
    (l x : S.Value) : Prop where
  mem : ∀ m, m ∈ Q l → e m ∈ V ∧ (e m).place = m ∧
    (e m).event = MaybeEvent.some (σ.decisive l x)
  same : ∀ m m' r, m ∈ Q l → m' ∈ Q l → r ∈ Q l → ∀ g : World P S.EventType,
    g.place = r → IsPromise σ g → (g ≪ e m ↔ g ≪ e m')

/-- Decisive votes for `(l, x)` from the whole quorum of `l`, on one basis. -/
def TQuorum (V : PreHistory P S.EventType) (l x : S.Value) : Prop :=
  ∃ e : P → World P S.EventType, TData σ Q V e l x

/-- A certificate on which `l` delivers `x`. -/
def Delivered (V : PreHistory P S.EventType) (l x : S.Value) : Prop :=
  DQuorum σ Q V l x ∨ TQuorum σ Q V l x

/-- The backward rules: what an event presupposes about its own past. -/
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
    Sup σ Q row t.time x ∧ (∀ y, Sup σ Q row t.time y → y = x) ∧ ¬ Cur σ t.time t.place x
  /-- `T(l, x)`: by a member of the quorum, `l` in the common row, every member of
  the quorum sequential in the view and with current promise `x`. -/
  decisive? : ∀ {t : World P S.EventType} {l x : S.Value}, t ∈ H.val →
    t.event = MaybeEvent.some (σ.decisive l x) →
    t.place ∈ Q l ∧ row t.time l ∧
      ∀ r, r ∈ Q l → isSequential (Event := S.EventType) r t.time ∧ Cur σ t.time r x
  /-- A delivery has a certificate in its past. -/
  deliver? : ∀ {t : World P S.EventType} {l x : S.Value}, t ∈ H.val →
    t.event = MaybeEvent.some (σ.deliver l x) → Delivered σ Q t.time l x

/-- The assumptions on the environment. -/
structure Env (H : History P S.EventType) : Prop where
  /-- At most one participant is ever exposed. -/
  one : ∀ p q : P, ¬ isSequential (Event := S.EventType) p H.val →
    ¬ isSequential (Event := S.EventType) q H.val → p = q
  /-- Learners correlated at the end share a participant that is never exposed. -/
  meet : ∀ a b, (a = b ∨ (row H.val a ∧ row H.val b)) →
    ∃ n, n ∈ Q a ∧ n ∈ Q b ∧ isSequential (Event := S.EventType) n H.val
  /-- The common row only shrinks. -/
  rowAnti : ∀ {V V' : PreHistory P S.EventType} {l : S.Value}, V ⊆ V' → row V' l → row V l

end Defs

/-! ## Agreement -/

section Agreement

variable {σ : Symbols S} {Q : S.Value → Set P}
  {row : PreHistory P S.EventType → S.Value → Prop} {H : History P S.EventType}

omit σ Q row in
/-- Two tuples of a sequential participant are comparable. -/
theorem trichotomy {n : P} (hn : isSequential (Event := S.EventType) n H.val)
    {t u : World P S.EventType} (ht : t ∈ H.val) (hu : u ∈ H.val)
    (htn : t.place = n) (hun : u.place = n) : t ≪ u ∨ u ≪ t ∨ t = u :=
  hn t u ht hu htn hun

/-- With at most one exposure, a participant that is sequential in a view which
shows an exposure is never exposed. -/
theorem honest_of_shows (hE : Env Q row H) {V : PreHistory P S.EventType} (hV : V ⊆ H.val)
    (hs : Shows V) {r : P} (hr : isSequential (Event := S.EventType) r V) :
    isSequential (Event := S.EventType) r H.val := by
  obtain ⟨z, hz⟩ := hs
  refine Classical.byContradiction fun hrH => ?_
  have hzH : ¬ isSequential (Event := S.EventType) z H.val := fun h => hz (seq_mono hV h)
  have : r = z := hE.one r z hrH hzH
  exact hz (this ▸ hr)

theorem Has.mono {V V' : PreHistory P S.EventType} (hsub : V ⊆ V') {p : P} {E : S.EventType}
    (h : Has V p E) : Has V' p E := by
  obtain ⟨t, ht, hp, he⟩ := h
  exact ⟨t, hsub _ ht, hp, he⟩

theorem Delivered.mono {V V' : PreHistory P S.EventType} (hsub : V ⊆ V') {l x : S.Value}
    (h : Delivered σ Q V l x) : Delivered σ Q V' l x := by
  rcases h with h | ⟨e, he⟩
  · exact Or.inl fun m hm => (h m hm).mono hsub
  · exact Or.inr ⟨e, ⟨fun m hm => ⟨hsub _ (he.mem m hm).1, (he.mem m hm).2⟩, he.same⟩⟩

/-! ### Movers after a delivery from direct votes -/

/-- A member of the quorum of `a`, never exposed, that promises a value other
than `u` while `a` is in the common row. -/
def MoverD (σ : Symbols S) (Q : S.Value → Set P)
    (row : PreHistory P S.EventType → S.Value → Prop) (H : History P S.EventType)
    (a u : S.Value) (g : World P S.EventType) : Prop :=
  g ∈ H.val ∧ g.place ∈ Q a ∧ isSequential (Event := S.EventType) g.place H.val ∧
    (∃ y, y ≠ u ∧ g.event = MaybeEvent.some (σ.promise y)) ∧ row g.time a

/-- After a delivery from direct votes, a mover has a mover in its past. -/
theorem stepD (hR : Rules σ Q row H) (hE : Env Q row H) {a u : S.Value}
    (hD : DQuorum σ Q H.val a u) {g : World P S.EventType} (hg : MoverD σ Q row H a u g) :
    ∃ g', MoverD σ Q row H a u g' ∧ g' ≪ g := by
  obtain ⟨hgH, hgQ, hgseq, ⟨y, hyu, hgev⟩, hrow⟩ := hg
  obtain ⟨_, huniq, _⟩ := hR.promise? hgH hgev
  have hnosup : ¬ Sup σ Q row g.time u := fun h => hyu (huniq u h).symm
  -- the mover's own direct vote lies in its past
  obtain ⟨d, hdH, hdp, hdev⟩ := hD g.place hgQ
  have hdg : d ≪ g := by
    rcases trichotomy hgseq hdH hgH hdp rfl with h | h | h
    · exact h
    · exact absurd ⟨y, hyu, ⟨g, h, hdp.symm, hgev⟩⟩ (hR.direct? hdH hdev).2.2
    · exact absurd (MaybeEvent.some.inj ((h ▸ hdev).symm.trans hgev)) σ.direct_ne_promise
  -- so that vote is dead in the mover's view
  have hdead : DeadD σ Q g.time a u := by
    refine Classical.byContradiction fun hnd => hnosup ⟨a, Or.inl ⟨hrow, ⟨g.place, ?_, ?_⟩, hnd⟩⟩
    · exact seq_mono (time_sub hgH) hgseq
    · exact ⟨d, hdg, hdp, hdev⟩
  obtain ⟨hshows, r, hrQ, hrseq, y', hy', g', hg'mem, hg'p, hg'ev⟩ := hdead
  have hrH := honest_of_shows hE (time_sub hgH) hshows hrseq
  exact ⟨g', ⟨mem_of_acc hgH hg'mem, hg'p ▸ hrQ, hg'p ▸ hrH, ⟨y', hy', hg'ev⟩,
    hE.rowAnti (time_sub_of_acc hgH hg'mem) hrow⟩, hg'mem⟩

/-- After a delivery from direct votes nobody moves. -/
theorem no_moverD (hR : Rules σ Q row H) (hE : Env Q row H) {a u : S.Value}
    (hD : DQuorum σ Q H.val a u) {g : World P S.EventType} (hg : MoverD σ Q row H a u g) :
    False := by
  have key : ∀ n : Nat, ∀ g : World P S.EventType, PreHistory.height g.time < n →
      MoverD σ Q row H a u g → False := by
    intro n
    induction n with
    | zero => intro g h _; exact Nat.not_lt_zero _ h
    | succ n ih =>
      intro g hlt hg
      obtain ⟨g', hg', hacc⟩ := stepD hR hE hD hg
      exact ih g' (Nat.lt_of_lt_of_le (PreHistory.height_lt_of_accessible hacc)
        (Nat.le_of_lt_succ hlt)) hg'
  exact key _ g (Nat.lt_succ_self _) hg

/-! ### Movers after a delivery from decisive votes -/

/-- A member of the quorum of `a`, never exposed, that makes a promise after its
decisive vote `e` while `a` is in the common row. -/
def MoverT (σ : Symbols S) (Q : S.Value → Set P)
    (row : PreHistory P S.EventType → S.Value → Prop) (H : History P S.EventType)
    (e : P → World P S.EventType) (a : S.Value) (g : World P S.EventType) : Prop :=
  g ∈ H.val ∧ g.place ∈ Q a ∧ isSequential (Event := S.EventType) g.place H.val ∧
    IsPromise σ g ∧ e g.place ≪ g ∧ row g.time a

/-- After a delivery from decisive votes on one basis, a mover has a mover in
its past. -/
theorem stepT (hR : Rules σ Q row H) (hE : Env Q row H) {a u : S.Value}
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
    obtain ⟨g₀, hg₀mem, hg₀p, hg₀ev, hg₀last⟩ := (hcurAll g.place hgQ).2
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
    have hnosup : ¬ Sup σ Q row g.time u := fun h => hyu (huniq u h).symm
    -- so the mover's decisive vote is dead in its view
    have hdead : DeadT σ Q g.time (e g.place) a := by
      refine Classical.byContradiction fun hnd =>
        hnosup ⟨a, Or.inr ⟨hrow, e g.place, heg, ?_, hemev, hnd⟩⟩
      exact hemp.symm ▸ seq_mono (time_sub hgH) hgseq
    obtain ⟨hshows, r, hrQ, hrseq, g', hg'mem, hg'p, hg'P, hg'not⟩ := hdead
    have hrH := honest_of_shows hE (time_sub hgH) hshows hrseq
    obtain ⟨herH, herp, herev⟩ := he.mem r hrQ
    -- by the common basis the promise is not in the past of its author's vote either
    have hnot : ¬ g' ≪ e r := fun h => hg'not ((he.same g.place r r hgQ hrQ hrQ g' hg'p hg'P).mpr h)
    have hafter : e r ≪ g' := by
      rcases trichotomy hrH herH (mem_of_acc hgH hg'mem) herp hg'p with h | h | h
      · exact h
      · exact absurd h hnot
      · obtain ⟨z, hz⟩ := hg'P
        exact absurd (MaybeEvent.some.inj ((h ▸ herev).symm.trans hz)) σ.decisive_ne_promise
    exact ⟨g', ⟨mem_of_acc hgH hg'mem, hg'p ▸ hrQ, hg'p ▸ hrH, hg'P, hg'p ▸ hafter,
      hE.rowAnti (time_sub_of_acc hgH hg'mem) hrow⟩, hg'mem⟩

/-- After a delivery from decisive votes on one basis nobody moves. -/
theorem no_moverT (hR : Rules σ Q row H) (hE : Env Q row H) {a u : S.Value}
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

/-- If `a` is not in the common row at the promise on which a decisive vote for
`b` is cast, then `a` and `b` are not correlated at the end. -/
theorem row_of_corr (hR : Rules σ Q row H) (hE : Env Q row H) {a b x : S.Value}
    (hcorr : a = b ∨ (row H.val a ∧ row H.val b))
    {t g : World P S.EventType} (ht : t ∈ H.val)
    (htev : t.event = MaybeEvent.some (σ.decisive b x)) (hg : g ≪ t) : row g.time a := by
  rcases hcorr with rfl | ⟨ha, _⟩
  · exact hE.rowAnti (time_sub_of_acc ht hg) (hR.decisive? ht htev).2.1
  · exact hE.rowAnti (fun s hs => mem_of_acc (mem_of_acc ht hg) hs) ha

/-- A delivery from direct votes and a delivery from decisive votes agree. -/
theorem agree_DT (hR : Rules σ Q row H) (hE : Env Q row H) {a b u u' : S.Value}
    (hcorr : a = b ∨ (row H.val a ∧ row H.val b))
    (hD : DQuorum σ Q H.val a u) (hT : TQuorum σ Q H.val b u') : u = u' := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨n, hna, hnb, hn⟩ := hE.meet a b hcorr
  obtain ⟨e, he⟩ := hT
  obtain ⟨henH, henp, henev⟩ := he.mem n hnb
  -- the promise on which `n` cast its decisive vote
  obtain ⟨g, hgmem, hgp, hgev, _⟩ := ((hR.decisive? henH henev).2.2 n hnb).2
  have hgH := mem_of_acc henH hgmem
  exact no_moverD hR hE hD (g := g) ⟨hgH, hgp ▸ hna, hgp ▸ hn, ⟨u', fun h => hne h.symm, hgev⟩,
    row_of_corr hR hE hcorr henH henev hgmem⟩

/-- Two deliveries from decisive votes: the common member's promise behind the
first cannot be earlier than its promise behind the second. -/
theorem agree_TT_aux (hR : Rules σ Q row H) (hE : Env Q row H) {a b u u' : S.Value}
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
theorem agreement (hR : Rules σ Q row H) (hE : Env Q row H) {a b u u' : S.Value}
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
    have he₁H := mem_of_acc hd₁H he₁mem
    have he₂H := mem_of_acc hd₂H he₂mem
    rcases trichotomy hn he₁H he₂H he₁p he₂p with h | h | h
    · exact (hR.echoNE he₂H he₂ev h (he₁p.trans he₂p.symm) he₁ev).symm
    · exact hR.echoNE he₁H he₁ev h (he₂p.trans he₁p.symm) he₂ev
    · exact σ.echo_inj (MaybeEvent.some.inj ((h ▸ he₁ev).symm.trans he₂ev))
  · exact agree_DT hR hE hcorr hDa hTb
  · exact (agree_DT hR hE hcorr' hDb hTa).symm
  · -- two deliveries from decisive votes: compare the promises of the common member
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨n, hna, hnb, hn⟩ := hE.meet a b hcorr
    obtain ⟨ea, hea⟩ := hTa
    obtain ⟨eb, heb⟩ := hTb
    obtain ⟨heaH, _, heaev⟩ := hea.mem n hna
    obtain ⟨hebH, _, hebev⟩ := heb.mem n hnb
    obtain ⟨g₁, hg₁mem, hg₁p, hg₁ev, hg₁last⟩ := ((hR.decisive? heaH heaev).2.2 n hna).2
    obtain ⟨g₂, hg₂mem, hg₂p, hg₂ev, hg₂last⟩ := ((hR.decisive? hebH hebev).2.2 n hnb).2
    rcases trichotomy hn (mem_of_acc heaH hg₁mem) (mem_of_acc hebH hg₂mem) hg₁p hg₂p with h | h | h
    · exact agree_TT_aux hR hE hcorr hea heb hna hnb hn hg₁last hg₂mem hg₂p hg₂ev h
    · exact agree_TT_aux hR hE hcorr' heb hea hnb hna hn hg₂last hg₁mem hg₁p hg₁ev h
    · exact hne (σ.promise_inj (MaybeEvent.some.inj ((h ▸ hg₁ev).symm.trans hg₂ev)))

/-- **Agreement for delivery events.** Two deliveries for learners correlated at
the end carry the same value. -/
theorem agreement_events (hR : Rules σ Q row H) (hE : Env Q row H) {a b u u' : S.Value}
    (hcorr : a = b ∨ (row H.val a ∧ row H.val b))
    {t t' : World P S.EventType} (ht : t ∈ H.val) (ht' : t' ∈ H.val)
    (hev : t.event = MaybeEvent.some (σ.deliver a u))
    (hev' : t'.event = MaybeEvent.some (σ.deliver b u')) : u = u' :=
  agreement hR hE hcorr ((hR.deliver? ht hev).mono (time_sub ht))
    ((hR.deliver? ht' hev').mono (time_sub ht'))

end Agreement

end ModalDistribution.LowerBound.BR
