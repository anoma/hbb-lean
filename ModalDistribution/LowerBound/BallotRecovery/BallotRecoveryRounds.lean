import ModalDistribution.LowerBound.BallotRecovery.BallotRecoveryLiveness

/-!
# Ballot recovery for `B` row changes: the rules, and Agreement

`BallotRecoveryFree.lean` treats a common row that changes at most once. Here it
may change `B = b + 1` times, and there are correspondingly more rounds
(`docs/depth-gap.md`, Section 11.16):

* `b + 1` **direct rounds**. `dir 0 l x` is cast on an echo quorum of `l` for
  `x`, `dir (i + 1) l x` on `dir i l x` from the whole quorum of `l`; no direct
  vote is cast after a promise of another value. The last round, `dir b`, is
  decisive: a quorum of it delivers, at depth `b + 4 = B + 3`.
* `b + 2` **recovery rounds**. `rcv 0 l x` is cast when every member of the quorum
  is sequential in the view with current promise `x`; `rcv (j + 1) l x` needs in
  addition `rcv j l x` from every member, with every promise of the quorum in
  view in its past. The last round, `rcv (b + 1)`, is decisive.
* A direct vote for `x` is dead when somebody sequential in the view has a
  recovery vote of any round for another value, for a learner in the row.

For `b = 0` these are the rules of `BallotRecoveryFree.lean`.

## The assumptions (`EnvK`)

A rank `rk` of views counts the row changes a view shows: it grows with
exposures, views with nested exposures and the same rank have the same row, a
view of rank `0` has the largest row, and the history has rank at most `b + 1`.
On a fuse topology the rank is the number of fuses a view shows exposed.

## The argument

A view of rank `0` has one value; in a view with the rank of the end, learners in
the row share a participant that is never exposed. For the views in between
there is **pinning**: a vote of round `i + 1` has the votes of round `i` of the
whole quorum in its past, and a member that is sequential in a view containing
its vote of round `i` and a promise of another value made the promise after the
vote, in a view that still contains the round below. Each descent to a view of
smaller rank uses up one round (`stepD` for direct votes, `descS` for recovery
votes), and there are as many rounds as the rank can drop.

The definitions of `BR` that do not depend on the rules are reused, for the
vocabulary `Syms.base`, in which the direct vote is the last direct round and
the decisive vote the last recovery round.
-/

namespace ModalDistribution.LowerBound.BRK

open ModalDistribution.LowerBound.BR
  (Symbols Has IsPromise Cur Shows DeadT AliveT DQuorum TData TQuorum Delivered MoverD MoverT
    time_sub mem_of_acc acc_trans time_sub_of_acc acc_asymm seq_mono trichotomy tt_dead)
open scoped PreHistory

set_option autoImplicit false

variable {S : Signature} {P : Type}

/-! ## Vocabulary -/

/-- The event symbols: four fixed ones, and a symbol for each direct and each
recovery round. -/
structure Syms (S : Signature) where
  proposeSymb : S.EventSymb
  echoSymb : S.EventSymb
  promiseSymb : S.EventSymb
  deliverSymb : S.EventSymb
  dirSymb : Nat → S.EventSymb
  recSymb : Nat → S.EventSymb

namespace Syms

variable (τ : Syms S)

/-- The vocabulary of `BR`: the direct vote is round `b`, the decisive vote is
recovery round `b + 1`. -/
def base (b : Nat) : Symbols S :=
  ⟨τ.proposeSymb, τ.echoSymb, τ.dirSymb b, τ.promiseSymb, τ.recSymb (b + 1), τ.deliverSymb⟩

/-- The direct vote of round `i`. -/
def dir (i : Nat) (l x : S.Value) : S.EventType := ⟨τ.dirSymb i, [l, x]⟩

/-- The recovery vote of round `j`. -/
def rcv (j : Nat) (l x : S.Value) : S.EventType := ⟨τ.recSymb j, [l, x]⟩

theorem dir_ne_promise {b i : Nat} {l x y : S.Value} : τ.dir i l x ≠ (τ.base b).promise y := by
  intro h
  have := congrArg (fun e => e.args.length) h
  simp [dir, base, BR.Symbols.promise] at this

theorem rcv_ne_promise {b j : Nat} {l x y : S.Value} : τ.rcv j l x ≠ (τ.base b).promise y := by
  intro h
  have := congrArg (fun e => e.args.length) h
  simp [rcv, base, BR.Symbols.promise] at this

end Syms

section Defs

variable (τ : Syms S) (b : Nat) (Q : S.Value → Set P)
  (row : PreHistory P S.EventType → S.Value → Prop)

/-- A direct vote for `x` is dead in the view: somebody sequential in it has a
recovery vote, of some round, for another value and for a learner in the row. -/
def DeadD (V : PreHistory P S.EventType) (x : S.Value) : Prop :=
  ∃ c y, y ≠ x ∧ row V c ∧ ∃ e : World P S.EventType, e ∈ V ∧
    isSequential (Event := S.EventType) e.place V ∧
    ∃ j, e.event = MaybeEvent.some (τ.rcv j c y)

/-- Some decisive direct vote for `(l, x)`, `l` in the common row, is not dead. -/
def AliveD (V : PreHistory P S.EventType) (l x : S.Value) : Prop :=
  row V l ∧ (∃ q, isSequential (Event := S.EventType) q V ∧ Has V q (τ.dir b l x)) ∧
    ¬ DeadD τ row V x

/-- `x` is supported in the view. -/
def Sup (V : PreHistory P S.EventType) (x : S.Value) : Prop :=
  ∃ l, AliveD τ b row V l x ∨ AliveT (τ.base b) Q row V l x

/-- The tuple `e` has in its past every promise in the view by a member of the
quorum of `l`. -/
def Fresh (V : PreHistory P S.EventType) (l : S.Value) (e : World P S.EventType) : Prop :=
  ∀ r, r ∈ Q l → ∀ g : World P S.EventType, g ∈ V → g.place = r → IsPromise (τ.base b) g → g ≪ e

/-- The view has, from every member of the quorum of `a`, the vote for `(a, u)`
of the direct round below `r`: the echo if `r = 0`, `dir i` if `r = i + 1`. -/
def Pin (V : PreHistory P S.EventType) (a u : S.Value) : Nat → Prop
  | 0 => ∀ m, m ∈ Q a → Has V m ((τ.base b).echo u)
  | i + 1 => ∀ m, m ∈ Q a → Has V m (τ.dir i a u)

/-- The view has, from every member of the quorum of `a`, a recovery vote of
round `j` for `(a, u)` that lies in the past of `e₀` and has in its own past
every promise of the quorum that is in the past of `e₀`. -/
def PinS (e₀ : World P S.EventType) (V : PreHistory P S.EventType) (a u : S.Value)
    (j : Nat) : Prop :=
  ∀ m, m ∈ Q a → ∃ s : World P S.EventType, s ∈ V ∧ s.place = m ∧
    s.event = MaybeEvent.some (τ.rcv j a u) ∧ s ≪ e₀ ∧
    ∀ g : World P S.EventType, g.place ∈ Q a → IsPromise (τ.base b) g → g ≪ e₀ → g ≪ s

/-- The backward rules. -/
structure Rules (H : History P S.EventType) : Prop where
  /-- A participant does not echo a second value after a first. -/
  echoNE : ∀ {t u : World P S.EventType} {x y : S.Value}, t ∈ H.val →
    t.event = MaybeEvent.some ((τ.base b).echo x) → u ≪ t → u.place = t.place →
    u.event = MaybeEvent.some ((τ.base b).echo y) → x = y
  /-- A direct vote of any round: by a member of the quorum, never after a promise
  of another value. -/
  dirNP : ∀ {t : World P S.EventType} {i : Nat} {l x : S.Value}, t ∈ H.val →
    t.event = MaybeEvent.some (τ.dir i l x) →
    t.place ∈ Q l ∧ ¬ ∃ y, y ≠ x ∧ Has t.time t.place ((τ.base b).promise y)
  /-- Round `0`: on an echo quorum. -/
  dir0? : ∀ {t : World P S.EventType} {l x : S.Value}, t ∈ H.val →
    t.event = MaybeEvent.some (τ.dir 0 l x) → ∀ m, m ∈ Q l → Has t.time m ((τ.base b).echo x)
  /-- Round `i + 1`: on round `i` from the whole quorum. -/
  dirS? : ∀ {t : World P S.EventType} {i : Nat} {l x : S.Value}, t ∈ H.val →
    t.event = MaybeEvent.some (τ.dir (i + 1) l x) → ∀ m, m ∈ Q l → Has t.time m (τ.dir i l x)
  /-- `R(x)`: `x` is the one supported value, and not the current promise. -/
  promise? : ∀ {t : World P S.EventType} {x : S.Value}, t ∈ H.val →
    t.event = MaybeEvent.some ((τ.base b).promise x) →
    Sup τ b Q row t.time x ∧ (∀ y, Sup τ b Q row t.time y → y = x) ∧
      ¬ Cur (τ.base b) t.time t.place x
  /-- A recovery vote of any round: by a member of the quorum, `l` in the common
  row, every member sequential in the view and with current promise `x`. -/
  rcvAll : ∀ {t : World P S.EventType} {j : Nat} {l x : S.Value}, t ∈ H.val →
    t.event = MaybeEvent.some (τ.rcv j l x) →
    t.place ∈ Q l ∧ row t.time l ∧
      ∀ r, r ∈ Q l → isSequential (Event := S.EventType) r t.time ∧ Cur (τ.base b) t.time r x
  /-- Round `j + 1`: every member has a vote of round `j` with every promise of the
  quorum in view in its past. -/
  rcvS? : ∀ {t : World P S.EventType} {j : Nat} {l x : S.Value}, t ∈ H.val →
    t.event = MaybeEvent.some (τ.rcv (j + 1) l x) →
    ∀ r, r ∈ Q l → ∃ s : World P S.EventType, s ≪ t ∧ s.place = r ∧
      s.event = MaybeEvent.some (τ.rcv j l x) ∧ Fresh τ b Q t.time l s
  /-- A delivery has a certificate in its past. -/
  deliver? : ∀ {t : World P S.EventType} {l x : S.Value}, t ∈ H.val →
    t.event = MaybeEvent.some ((τ.base b).deliver l x) → Delivered (τ.base b) Q t.time l x

/-- The assumptions on the environment. Any number of participants may be
exposed; the common row changes at most `b + 1` times, as counted by `rk`. -/
structure EnvK (rk : PreHistory P S.EventType → Nat) (H : History P S.EventType) : Prop where
  /-- Every quorum has a member that is never exposed. -/
  self : ∀ a, ∃ n, n ∈ Q a ∧ isSequential (Event := S.EventType) n H.val
  /-- In a view that exposes nobody beyond those exposed in the history, learners
  in the common row share a participant sequential in the view. -/
  meetS : ∀ {V : PreHistory P S.EventType} {a c : S.Value},
    (∀ p, isSequential (Event := S.EventType) p H.val → isSequential (Event := S.EventType) p V) →
    row V a → row V c → ∃ k, k ∈ Q a ∧ k ∈ Q c ∧ isSequential (Event := S.EventType) k V
  /-- The common row depends only on who is exposed, and shrinks with exposures. -/
  rowExp : ∀ {V V' : PreHistory P S.EventType} {l : S.Value},
    (∀ p, isSequential (Event := S.EventType) p V → isSequential (Event := S.EventType) p V') →
    row V l → row V' l
  /-- The rank grows with exposures. -/
  rkMono : ∀ {V V' : PreHistory P S.EventType},
    (∀ p, isSequential (Event := S.EventType) p V' → isSequential (Event := S.EventType) p V) →
    rk V ≤ rk V'
  /-- Views with nested exposures and the same rank have the same row. -/
  rkRow : ∀ {V V' : PreHistory P S.EventType},
    (∀ p, isSequential (Event := S.EventType) p H.val → isSequential (Event := S.EventType) p V') →
    (∀ p, isSequential (Event := S.EventType) p V' → isSequential (Event := S.EventType) p V) →
    rk V = rk V' → ∀ l, row V l → row V' l
  /-- A view of rank `0` has the largest row. -/
  rkZero : ∀ {V : PreHistory P S.EventType}, rk V = 0 →
    ∀ (V' : PreHistory P S.EventType) (l : S.Value), row V' l → row V l
  /-- The row changes at most `b + 1` times. -/
  rkBound : rk H.val ≤ b + 1

end Defs

section Basic

variable {τ : Syms S} {b : Nat} {Q : S.Value → Set P}
  {row : PreHistory P S.EventType → S.Value → Prop} {rk : PreHistory P S.EventType → Nat}
  {H : History P S.EventType}

theorem seq_of_mem {t : World P S.EventType} (ht : t ∈ H.val) (p : P)
    (hp : isSequential (Event := S.EventType) p H.val) :
    isSequential (Event := S.EventType) p t.time :=
  seq_mono (time_sub ht) hp

/-- Learners correlated at the end share a participant that is never exposed. -/
theorem EnvK.meet (h : EnvK b Q row rk H) (a c : S.Value)
    (hac : a = c ∨ (row H.val a ∧ row H.val c)) :
    ∃ n, n ∈ Q a ∧ n ∈ Q c ∧ isSequential (Event := S.EventType) n H.val := by
  rcases hac with hac | ⟨ha, hc⟩
  · obtain ⟨n, hn, hs⟩ := h.self a
    exact ⟨n, hn, hac ▸ hn, hs⟩
  · exact h.meetS (fun _ hp => hp) ha hc

/-- The common row only shrinks. -/
theorem EnvK.rowAnti (h : EnvK b Q row rk H) {V V' : PreHistory P S.EventType} {l : S.Value}
    (hsub : V ⊆ V') (hr : row V' l) : row V l :=
  h.rowExp (fun _ hs => seq_mono hsub hs) hr

/-- A view that shows no exposure has the largest row. -/
theorem EnvK.full_of_not_shows (h : EnvK b Q row rk H) {V : PreHistory P S.EventType}
    (hns : ¬ Shows V) {V' : PreHistory P S.EventType} {l : S.Value} (hr : row V' l) : row V l :=
  h.rowExp (fun p _ => Classical.byContradiction fun hn => hns ⟨p, hn⟩) hr

theorem EnvK.rk_le (h : EnvK b Q row rk H) {t : World P S.EventType} (ht : t ∈ H.val) :
    rk t.time ≤ rk H.val :=
  h.rkMono (seq_of_mem ht)

theorem EnvK.rk_sub (h : EnvK b Q row rk H) {t u : World P S.EventType} (ht : t ∈ H.val)
    (hu : u ≪ t) : rk u.time ≤ rk t.time :=
  h.rkMono (fun _ hp => seq_mono (time_sub_of_acc ht hu) hp)

/-- A view with the rank of the end has the row of the end. -/
theorem EnvK.row_final (h : EnvK b Q row rk H) {t : World P S.EventType} (ht : t ∈ H.val)
    (hfin : rk t.time = rk H.val) (l : S.Value) (hr : row t.time l) : row H.val l :=
  h.rkRow (fun _ hp => hp) (seq_of_mem ht) hfin l hr

/-- A smaller view with the same rank has the same row. -/
theorem EnvK.row_same (h : EnvK b Q row rk H) {t u : World P S.EventType} (ht : t ∈ H.val)
    (hu : u ≪ t) (heq : rk u.time = rk t.time) (l : S.Value) (hr : row u.time l) :
    row t.time l :=
  h.rkRow (seq_of_mem ht) (fun _ hp => seq_mono (time_sub_of_acc ht hu) hp) heq l hr

theorem Pin.mono {V V' : PreHistory P S.EventType} (hsub : V ⊆ V') {a u : S.Value} {r : Nat}
    (h : Pin τ b Q V a u r) : Pin τ b Q V' a u r := by
  cases r with
  | zero => exact fun m hm => (h m hm).mono hsub
  | succ i => exact fun m hm => (h m hm).mono hsub

theorem PinS.mono {e₀ : World P S.EventType} {V V' : PreHistory P S.EventType} (hsub : V ⊆ V')
    {a u : S.Value} {j : Nat} (h : PinS τ b Q e₀ V a u j) : PinS τ b Q e₀ V' a u j := by
  intro m hm
  obtain ⟨s, hs, h'⟩ := h m hm
  exact ⟨s, hsub _ hs, h'⟩

/-- Behind every supported value there is a decisive direct vote for it, for a
learner that was in the common row when the vote was cast. -/
theorem direct_of_sup (hR : Rules τ b Q row H) (hE : EnvK b Q row rk H) :
    ∀ (n : Nat) {t : World P S.EventType}, PreHistory.height t.time < n → t ∈ H.val →
      ∀ {y : S.Value}, Sup τ b Q row t.time y →
      ∃ (d : World P S.EventType) (l : S.Value), d ≪ t ∧
        d.event = MaybeEvent.some (τ.dir b l y) ∧ row d.time l := by
  intro n
  induction n with
  | zero => intro t h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro t hlt ht y hsup
    obtain ⟨l, ⟨hrow, ⟨_, _, d, hd, _, hdev⟩, _⟩ | ⟨_, e, he, _, heev, _⟩⟩ := hsup
    · exact ⟨d, l, hd, hdev, hE.rowAnti (time_sub_of_acc ht hd) hrow⟩
    · have heH := mem_of_acc ht he
      have heev' : e.event = MaybeEvent.some (τ.rcv (b + 1) l y) := heev
      obtain ⟨hpl, _, hall⟩ := hR.rcvAll heH heev'
      obtain ⟨g, hg, _, hgev, _⟩ := (hall e.place hpl).2
      have hgH := mem_of_acc heH hg
      have hlt' : PreHistory.height g.time < n :=
        Nat.lt_of_lt_of_le (Nat.lt_trans (PreHistory.height_lt_of_accessible hg)
          (PreHistory.height_lt_of_accessible he)) (Nat.le_of_lt_succ hlt)
      obtain ⟨d, l', hd, hdev, hrow'⟩ := ih hlt' hgH (hR.promise? hgH hgev).1
      exact ⟨d, l', acc_trans ht (acc_trans heH hd hg) he, hdev, hrow'⟩

/-- Behind a direct vote of any round there is an echo of every member. -/
theorem echo_of_dir (hR : Rules τ b Q row H) :
    ∀ (i : Nat) {d : World P S.EventType} {l x : S.Value}, d ∈ H.val →
      d.event = MaybeEvent.some (τ.dir i l x) → ∀ m, m ∈ Q l → Has d.time m ((τ.base b).echo x) := by
  intro i
  induction i with
  | zero => intro d l x hd hdev; exact hR.dir0? hd hdev
  | succ i ih =>
    intro d l x hd hdev m hm
    obtain ⟨dm, hdm, hdmp, hdmev⟩ := hR.dirS? hd hdev m hm
    exact (ih (mem_of_acc hd hdm) hdmev m hm).mono (time_sub_of_acc hd hdm)

/-- A direct vote of round `i` has the round below from everybody in its past. -/
theorem pin_of_dir (hR : Rules τ b Q row H) {i : Nat} {d : World P S.EventType} {a u : S.Value}
    (hd : d ∈ H.val) (hdev : d.event = MaybeEvent.some (τ.dir i a u)) :
    Pin τ b Q d.time a u i := by
  cases i with
  | zero => exact hR.dir0? hd hdev
  | succ i => exact hR.dirS? hd hdev

/-- A view with direct votes for `(a, u)` from everybody has an echo of `u` from
everybody. -/
theorem echo_of_pin (hR : Rules τ b Q row H) {t : World P S.EventType} (ht : t ∈ H.val)
    {a u : S.Value} {r : Nat} (h : Pin τ b Q t.time a u r) :
    ∀ m, m ∈ Q a → Has t.time m ((τ.base b).echo u) := by
  cases r with
  | zero => exact h
  | succ i =>
    intro m hm
    obtain ⟨dm, hdm, _, hdmev⟩ := h m hm
    exact (echo_of_dir hR i (mem_of_acc ht hdm) hdmev m hm).mono (time_sub_of_acc ht hdm)

/-- Two echoes of a participant that is sequential in a view containing both are
for the same value. -/
theorem echo_unique (hR : Rules τ b Q row H) {V : PreHistory P S.EventType} (hV : V ⊆ H.val)
    {k : P} (hk : isSequential (Event := S.EventType) k V) {e₁ e₂ : World P S.EventType}
    (h₁ : e₁ ∈ V) (h₂ : e₂ ∈ V) (hp₁ : e₁.place = k) (hp₂ : e₂.place = k) {u y : S.Value}
    (hev₁ : e₁.event = MaybeEvent.some ((τ.base b).echo u))
    (hev₂ : e₂.event = MaybeEvent.some ((τ.base b).echo y)) : u = y := by
  rcases hk e₁ e₂ h₁ h₂ hp₁ hp₂ with h | h | h
  · exact (hR.echoNE (hV _ h₂) hev₂ h (hp₁.trans hp₂.symm) hev₁).symm
  · exact hR.echoNE (hV _ h₁) hev₁ h (hp₂.trans hp₁.symm) hev₂
  · exact (τ.base b).echo_inj (MaybeEvent.some.inj ((h ▸ hev₁).symm.trans hev₂))

/-- **The echo fact.** In a view with an echo of `u` from the whole quorum of
`a`, a direct vote for a learner whose quorum shares with that of `a` a
participant sequential in the view is for `u`. -/
theorem echo_clash (hR : Rules τ b Q row H) {t : World P S.EventType} (ht : t ∈ H.val)
    {a u : S.Value} (hecho : ∀ m, m ∈ Q a → Has t.time m ((τ.base b).echo u))
    {k : P} (hk : isSequential (Event := S.EventType) k t.time) {c y : S.Value}
    (hka : k ∈ Q a) (hkc : k ∈ Q c) {d : World P S.EventType} {i : Nat} (hd : d ≪ t)
    (hdev : d.event = MaybeEvent.some (τ.dir i c y)) : u = y := by
  obtain ⟨e₁, he₁, hp₁, hee₁⟩ := hecho k hka
  obtain ⟨e₂, he₂, hp₂, hee₂⟩ := echo_of_dir hR i (mem_of_acc ht hd) hdev k hkc
  exact echo_unique hR (time_sub ht) hk he₁ (acc_trans ht he₂ hd) hp₁ hp₂ hee₁ hee₂

/-- Two direct votes in a view, for learners whose quorums share a participant
sequential in the view, are for the same value. -/
theorem direct_unique (hR : Rules τ b Q row H) {t : World P S.EventType} (ht : t ∈ H.val)
    {k : P} (hk : isSequential (Event := S.EventType) k t.time) {l₁ l₂ u y : S.Value}
    (hk₁ : k ∈ Q l₁) (hk₂ : k ∈ Q l₂) {d₁ d₂ : World P S.EventType} {i₁ i₂ : Nat}
    (hd₁ : d₁ ≪ t) (hd₂ : d₂ ≪ t)
    (hev₁ : d₁.event = MaybeEvent.some (τ.dir i₁ l₁ u))
    (hev₂ : d₂.event = MaybeEvent.some (τ.dir i₂ l₂ y)) : u = y :=
  echo_clash hR ht
    (fun m hm => (echo_of_dir hR i₁ (mem_of_acc ht hd₁) hev₁ m hm).mono (time_sub_of_acc ht hd₁))
    hk hk₁ hk₂ hd₂ hev₂

/-- **One value in a view with the largest row.** -/
theorem full_unique (hR : Rules τ b Q row H) (hE : EnvK b Q row rk H) {t : World P S.EventType}
    (ht : t ∈ H.val)
    (hfull : ∀ (V' : PreHistory P S.EventType) (l : S.Value), row V' l → row t.time l)
    {d₁ d₂ : World P S.EventType} {l₁ l₂ u y : S.Value} {i₁ i₂ : Nat} (hd₁ : d₁ ≪ t)
    (hd₂ : d₂ ≪ t) (hev₁ : d₁.event = MaybeEvent.some (τ.dir i₁ l₁ u)) (hrow₁ : row d₁.time l₁)
    (hev₂ : d₂.event = MaybeEvent.some (τ.dir i₂ l₂ y)) (hrow₂ : row d₂.time l₂) : u = y := by
  obtain ⟨k, hk₁, hk₂, hk⟩ := hE.meetS (seq_of_mem ht) (hfull _ l₁ hrow₁) (hfull _ l₂ hrow₂)
  exact direct_unique hR ht hk hk₁ hk₂ hd₁ hd₂ hev₁ hev₂

/-- Behind a recovery vote of any round there is one of round `0`. -/
theorem prelim_of_rcv (hR : Rules τ b Q row H) :
    ∀ (j : Nat) {w e : World P S.EventType} {c y : S.Value}, w ∈ H.val → e ≪ w →
      e.event = MaybeEvent.some (τ.rcv j c y) →
      ∃ s : World P S.EventType, s ≪ w ∧ s.event = MaybeEvent.some (τ.rcv 0 c y) := by
  intro j
  induction j with
  | zero => intro w e c y _ he heev; exact ⟨e, he, heev⟩
  | succ j ih =>
    intro w e c y hw he heev
    have heH := mem_of_acc hw he
    obtain ⟨hpl, _, _⟩ := hR.rcvAll heH heev
    obtain ⟨s, hs, _, hsev, _⟩ := hR.rcvS? heH heev e.place hpl
    exact ih hw (acc_trans hw hs he) hsev

/-- **Pinning, for direct votes.** A participant that is sequential in a view
containing a direct vote of its own and a promise of its own for another value
made the promise after the vote. -/
theorem dir_before_promise (hR : Rules τ b Q row H) {t : World P S.EventType} (ht : t ∈ H.val)
    {k : P} (hk : isSequential (Event := S.EventType) k t.time) {φ ψ : World P S.EventType}
    (hφ : φ ≪ t) (hψ : ψ ≪ t) (hφp : φ.place = k) (hψp : ψ.place = k) {i : Nat}
    {l u y : S.Value} (hφev : φ.event = MaybeEvent.some (τ.dir i l u))
    (hψev : ψ.event = MaybeEvent.some ((τ.base b).promise y)) (hyu : y ≠ u) : φ ≪ ψ := by
  rcases hk φ ψ hφ hψ hφp hψp with h | h | h
  · exact h
  · exact absurd ⟨y, hyu, ψ, h, hψp.trans hφp.symm, hψev⟩ (hR.dirNP (mem_of_acc ht hφ) hφev).2
  · exact absurd (MaybeEvent.some.inj ((h ▸ hφev).symm.trans hψev)) τ.dir_ne_promise

/-- A decisive recovery vote has the round below from everybody in its past. -/
theorem pinS_of_decisive (hR : Rules τ b Q row H) {e₀ : World P S.EventType} {a u : S.Value}
    {j : Nat} (he₀ : e₀ ∈ H.val) (hev : e₀.event = MaybeEvent.some (τ.rcv (j + 1) a u)) :
    PinS τ b Q e₀ e₀.time a u j := by
  intro m hm
  obtain ⟨s, hs, hsp, hsev, hfresh⟩ := hR.rcvS? he₀ hev m hm
  exact ⟨s, hs, hsp, hsev, hs, fun g hgQ hgP hge => hfresh g.place hgQ g hge rfl hgP⟩

/-- One round down: behind a pinned vote of round `j + 1`, the votes of round `j`. -/
theorem pinS_drop (hR : Rules τ b Q row H) {e₀ s : World P S.EventType} {a u : S.Value}
    {j : Nat} (he₀ : e₀ ∈ H.val) (hs : s ∈ H.val)
    (hsev : s.event = MaybeEvent.some (τ.rcv (j + 1) a u)) (hse : s ≪ e₀)
    (hsβ : ∀ g : World P S.EventType, g.place ∈ Q a → IsPromise (τ.base b) g → g ≪ e₀ → g ≪ s) :
    PinS τ b Q e₀ s.time a u j := by
  intro m hm
  obtain ⟨s', hs', hs'p, hs'ev, hfresh⟩ := hR.rcvS? hs hsev m hm
  exact ⟨s', hs', hs'p, hs'ev, acc_trans he₀ hs' hse,
    fun g hgQ hgP hge => hfresh g.place hgQ g (hsβ g hgQ hgP hge) rfl hgP⟩

end Basic

/-! ## Agreement -/

section Agreement

variable {τ : Syms S} {b : Nat} {Q : S.Value → Set P}
  {row : PreHistory P S.EventType → S.Value → Prop} {rk : PreHistory P S.EventType → Nat}
  {H : History P S.EventType}

/-! ### Movers after a delivery from direct votes -/

/-- **The descent for direct votes.** Let a view `W` have, from the whole quorum
of `a`, the direct vote for `(a, u)` of the round below `r`, and a recovery vote
`s` of round `0` for `(c, y)`, with `a` and `c` in its row and `y ≠ u`. If `W`
has the rank of the end, or rank at most `r`, then some member of the quorum of
`a` that is never exposed promised another value in `W`.

Rank `0`: impossible, by the echo fact. Rank of the end: the honest member common
to the two quorums. Otherwise a common member `k` sequential in `W` promised `y`
after its direct vote (pinning), in a view with one round fewer in which `y` was
supported; not by a direct vote (the echo fact again), so by a recovery vote for
some `(c₂, y)`. If that view has the rank of `W`, `c₂` is in the row of `W` and
we repeat in `W`; if not, we repeat in the smaller view, where one round fewer
is enough. -/
theorem stepD (hR : Rules τ b Q row H) (hE : EnvK b Q row rk H) {a u : S.Value} :
    ∀ (n : Nat) {W s : World P S.EventType} {r : Nat} {c y : S.Value},
      PreHistory.height s.time < n → W ∈ H.val → s ≪ W →
      s.event = MaybeEvent.some (τ.rcv 0 c y) → y ≠ u → row W.time a → row W.time c →
      Pin τ b Q W.time a u r → (rk W.time = rk H.val ∨ rk W.time ≤ r) →
      ∃ g, MoverD (τ.base b) Q row H a u g ∧ g ≪ W := by
  intro n
  induction n with
  | zero => intro W s r c y h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro W s r c y hlt hW hs hsev hyu hrowa hrowc hpin hlvl
    have hsH := mem_of_acc hW hs
    obtain ⟨_, _, hcur⟩ := hR.rcvAll hsH hsev
    refine Classical.byCases (p := rk W.time = rk H.val) (fun hfin => ?_) (fun hnfin => ?_)
    · -- the rank of the end: an honest common member
      obtain ⟨k, hka, hkc, hk⟩ := hE.meet a c
        (Or.inr ⟨hE.row_final hW hfin a hrowa, hE.row_final hW hfin c hrowc⟩)
      obtain ⟨g, hg, hgp, hgev, _⟩ := (hcur k hkc).2
      have hgw : g ≪ W := acc_trans hW hg hs
      exact ⟨g, ⟨mem_of_acc hW hgw, hgp ▸ hka, hgp ▸ hk, ⟨y, hyu, hgev⟩,
        hE.rowAnti (time_sub_of_acc hW hgw) hrowa⟩, hgw⟩
    · have hle : rk W.time ≤ r := hlvl.resolve_left hnfin
      -- a common member sequential in the view, and its promise of `y`
      obtain ⟨k, hka, hkc, hk⟩ := hE.meetS (seq_of_mem hW) hrowa hrowc
      obtain ⟨ψ, hψs, hψp, hψev, _⟩ := (hcur k hkc).2
      have hψW : ψ ≪ W := acc_trans hW hψs hs
      have hψH := mem_of_acc hW hψW
      obtain ⟨hsup, _, _⟩ := hR.promise? hψH hψev
      cases r with
      | zero =>
        -- rank `0`: the largest row, and two values
        exfalso
        have h0 : rk W.time = 0 := Nat.le_zero.mp hle
        obtain ⟨d', l', hd', hd'ev, hrow'⟩ :=
          direct_of_sup hR hE _ (Nat.lt_succ_self _) hψH hsup
        have hd'W : d' ≪ W := acc_trans hW hd' hψW
        obtain ⟨k', hk'a, hk'l, hk'⟩ := hE.meetS (seq_of_mem hW) hrowa (hE.rkZero h0 _ l' hrow')
        exact hyu (echo_clash hR hW (echo_of_pin hR hW hpin) hk' hk'a hk'l hd'W hd'ev).symm
      | succ i =>
        -- pinning: the direct vote of `k` precedes its promise
        obtain ⟨φ, hφW, hφp, hφev⟩ := hpin k hka
        have hφψ : φ ≪ ψ := dir_before_promise hR hW hk hφW hψW hφp hψp hφev hψev hyu
        refine Classical.byCases (p := isSequential (Event := S.EventType) k H.val)
          (fun hkH => ?_) (fun _ => ?_)
        · exact ⟨ψ, ⟨hψH, hψp ▸ hka, hψp ▸ hkH, ⟨y, hyu, hψev⟩,
            hE.rowAnti (time_sub_of_acc hW hψW) hrowa⟩, hψW⟩
        · have hpinψ : Pin τ b Q ψ.time a u i :=
            (pin_of_dir hR (mem_of_acc hW hφW) hφev).mono (time_sub_of_acc hψH hφψ)
          have hrowaψ : row ψ.time a := hE.rowAnti (time_sub_of_acc hW hψW) hrowa
          obtain ⟨c₂, hA | ⟨hrowc₂, e₂, he₂, _, he₂ev, _⟩⟩ := hsup
          · -- supported by a direct vote: the echo fact
            exfalso
            have hrow₃ := hA.1
            obtain ⟨_, ⟨q, _, d', hd', _, hd'ev⟩, _⟩ := hA
            obtain ⟨k', hk'a, hk'l, hk'⟩ := hE.meetS (seq_of_mem hψH) hrowaψ hrow₃
            exact hyu (echo_clash hR hψH (echo_of_pin hR hψH hpinψ) hk' hk'a hk'l hd' hd'ev).symm
          · -- supported by a recovery vote for `(c₂, y)`
            have he₂ev' : e₂.event = MaybeEvent.some (τ.rcv (b + 1) c₂ y) := he₂ev
            obtain ⟨s₂, hs₂, hs₂ev⟩ := prelim_of_rcv hR (b + 1) hψH he₂ he₂ev'
            have hlt₂ : PreHistory.height s₂.time < n :=
              Nat.lt_of_lt_of_le (Nat.lt_trans (PreHistory.height_lt_of_accessible hs₂)
                (PreHistory.height_lt_of_accessible hψs)) (Nat.le_of_lt_succ hlt)
            refine Classical.byCases (p := rk ψ.time = rk W.time) (fun heq => ?_) (fun hne => ?_)
            · -- the same row: stay in `W`
              exact ih hlt₂ hW (acc_trans hW hs₂ hψW) hs₂ev hyu hrowa
                (hE.row_same hW hψW heq c₂ hrowc₂) hpin hlvl
            · -- a smaller rank: go down, with one round fewer
              have hlt' : rk ψ.time < rk W.time := Nat.lt_of_le_of_ne (hE.rk_sub hW hψW) hne
              obtain ⟨g, hg, hgψ⟩ := ih hlt₂ hψH hs₂ hs₂ev hyu hrowaψ hrowc₂ hpinψ
                (Or.inr (by omega))
              exact ⟨g, hg, acc_trans hW hgψ hψW⟩

/-- After a delivery from direct votes nobody moves. -/
theorem no_moverD (hR : Rules τ b Q row H) (hE : EnvK b Q row rk H) {a u : S.Value}
    (hD : DQuorum (τ.base b) Q H.val a u) {g : World P S.EventType}
    (hg : MoverD (τ.base b) Q row H a u g) : False := by
  have key : ∀ n : Nat, ∀ g : World P S.EventType, PreHistory.height g.time < n →
      MoverD (τ.base b) Q row H a u g → False := by
    intro n
    induction n with
    | zero => intro g h _; exact Nat.not_lt_zero _ h
    | succ n ih =>
      intro g hlt hg
      obtain ⟨hgH, hgQ, hgseq, ⟨y, hyu, hgev⟩, hrow⟩ := hg
      obtain ⟨_, huniq, _⟩ := hR.promise? hgH hgev
      have hnosup : ¬ Sup τ b Q row g.time u := fun h => hyu (huniq u h).symm
      -- the mover's own decisive direct vote lies in its past
      obtain ⟨d, hdH, hdp, hdev⟩ := hD g.place hgQ
      have hdev' : d.event = MaybeEvent.some (τ.dir b a u) := hdev
      have hdg : d ≪ g := by
        rcases trichotomy hgseq hdH hgH hdp rfl with h | h | h
        · exact h
        · exact absurd ⟨y, hyu, ⟨g, h, hdp.symm, hgev⟩⟩ (hR.dirNP hdH hdev').2
        · exact absurd (MaybeEvent.some.inj ((h ▸ hdev').symm.trans hgev)) τ.dir_ne_promise
      -- so that vote is dead in the mover's view
      have hdead : DeadD τ row g.time u := by
        refine Classical.byContradiction fun hnd =>
          hnosup ⟨a, Or.inl ⟨hrow, ⟨g.place, ?_, ?_⟩, hnd⟩⟩
        · exact seq_mono (time_sub hgH) hgseq
        · exact ⟨d, hdg, hdp, hdev'⟩
      obtain ⟨c, y', hy'u, hrowc, e, he, _, j, heev⟩ := hdead
      obtain ⟨s, hs, hsev⟩ := prelim_of_rcv hR j hgH he heev
      have hpin : Pin τ b Q g.time a u b :=
        (pin_of_dir hR hdH hdev').mono (time_sub_of_acc hgH hdg)
      have hlvl : rk g.time = rk H.val ∨ rk g.time ≤ b := by
        have h1 := hE.rk_le hgH
        have h2 := hE.rkBound
        exact Classical.byCases (fun h : rk g.time = rk H.val => Or.inl h)
          (fun h => Or.inr (by omega))
      obtain ⟨g', hg', hacc⟩ :=
        stepD hR hE _ (Nat.lt_succ_self _) hgH hs hsev hy'u hrow hrowc hpin hlvl
      exact ih g' (Nat.lt_of_lt_of_le (PreHistory.height_lt_of_accessible hacc)
        (Nat.le_of_lt_succ hlt)) hg'
  exact key _ g (Nat.lt_succ_self _) hg

/-! ### Movers after a delivery from decisive votes -/

/-- **The descent for recovery votes.** Fix the decisive vote `e r₀` of a
certificate for `(a, u)`. Let a view `T` of rank at most `j + 1` have, from the
whole quorum of `a`, recovery votes of round `j` for `(a, u)` that lie in the
past of `e r₀` and have its promises in their past. If a member `k` of the
quorum, sequential in `T`, has in `T` a promise that is not in the past of
`e r₀`, then some member that is never exposed promised after its own decisive
vote, in `T`.

The promise of `k` comes after its vote of round `j` (pinning). Take the first
such promise. It is for another value `y`, which was supported; direct votes for
`y` are dead by the vote of `k`; so `y` was supported by a decisive vote for a
learner `c` in the row. With the largest row this is impossible. Otherwise a
member `k₂` common to the quorums of `a` and `c`, sequential in the view, has
promised `y` after its promise of `u`, outside the past of `e r₀`: with the rank
of the end `k₂` can be taken honest and has moved; with the rank of `T` it can be
taken sequential in `T` and we repeat in `T`; with a smaller rank we repeat in
the smaller view, with the round below. -/
theorem descS (hR : Rules τ b Q row H) (hE : EnvK b Q row rk H) {a u : S.Value}
    {e : P → World P S.EventType} (he : TData (τ.base b) Q H.val e a u) {r₀ : P}
    (hr₀ : r₀ ∈ Q a) :
    ∀ (n : Nat) {T p : World P S.EventType} {j : Nat} {k : P},
      PreHistory.height p.time < n → T ∈ H.val → row T.time a →
      PinS τ b Q (e r₀) T.time a u j → rk T.time ≤ j + 1 → k ∈ Q a →
      isSequential (Event := S.EventType) k T.time → p ≪ T → p.place = k →
      IsPromise (τ.base b) p → ¬ p ≪ e r₀ →
      ∃ g, MoverT (τ.base b) Q row H e a g ∧ g ≪ T := by
  obtain ⟨her₀H, _, her₀ev⟩ := he.mem r₀ hr₀
  have her₀ev' : (e r₀).event = MaybeEvent.some (τ.rcv (b + 1) a u) := her₀ev
  intro n
  induction n with
  | zero => intro T p j k h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro T p j k hlt hT hrow hpin hrk hk hkseq hpT hpp hpP hpnot
    have hpH := mem_of_acc hT hpT
    obtain ⟨s, hsT, hsp, hsev, hse, hsβ⟩ := hpin k hk
    have hsH := mem_of_acc hT hsT
    -- pinning: the promise comes after the vote of round `j`
    have hsp' : s ≪ p := by
      rcases hkseq s p hsT hpT hsp hpp with h | h | h
      · exact h
      · exact absurd (acc_trans her₀H h hse) hpnot
      · obtain ⟨z, hz⟩ := hpP
        exact absurd (MaybeEvent.some.inj ((h ▸ hsev).symm.trans hz)) τ.rcv_ne_promise
    -- take the first promise of `k` after that vote
    refine Classical.byCases (p := ∃ p₂ : World P S.EventType, p₂ ≪ p ∧ p₂.place = k ∧
        IsPromise (τ.base b) p₂ ∧ s ≪ p₂) ?_ ?_
    · rintro ⟨p₂, hp₂p, hp₂k, hp₂P, hsp₂⟩
      have hp₂not : ¬ p₂ ≪ e r₀ :=
        fun h => acc_asymm hsp₂ (hsβ p₂ (by rw [hp₂k]; exact hk) hp₂P h)
      exact ih (Nat.lt_of_lt_of_le (PreHistory.height_lt_of_accessible hp₂p)
        (Nat.le_of_lt_succ hlt)) hT hrow hpin hrk hk hkseq (acc_trans hT hp₂p hpT) hp₂k hp₂P
        hp₂not
    · intro hfirst
      -- before it, the current promise of `k` is still `u`
      obtain ⟨_, _, hcurs⟩ := hR.rcvAll hsH hsev
      obtain ⟨ω, hω, hωp, hωev, hωlast⟩ := (hcurs k hk).2
      have hωH := mem_of_acc hsH hω
      have hcur : Cur (τ.base b) p.time k u := by
        refine ⟨ω, acc_trans hpH hω hsp', hωp, hωev, fun g₂ hg₂ hg₂p hg₂P => ?_⟩
        rcases hkseq g₂ s (acc_trans hT hg₂ hpT) hsT hg₂p hsp with h | h | h
        · exact hωlast g₂ h hg₂p hg₂P
        · exact absurd ⟨g₂, hg₂, hg₂p, hg₂P, h⟩ hfirst
        · obtain ⟨z, hz⟩ := hg₂P
          exact absurd (MaybeEvent.some.inj ((h ▸ hz).symm.trans hsev)).symm τ.rcv_ne_promise
      obtain ⟨y, hpev⟩ := hpP
      obtain ⟨hsup, _, hncur⟩ := hR.promise? hpH hpev
      have hyu : y ≠ u := fun h => hncur (by rw [hpp, h]; exact hcur)
      have hsubp : p.time ⊆ T.time := time_sub_of_acc hT hpT
      have hrowp : row p.time a := hE.rowAnti hsubp hrow
      have hkp : isSequential (Event := S.EventType) k p.time := seq_mono hsubp hkseq
      -- the support of the new value is a decisive recovery vote
      have hsup' := hsup
      obtain ⟨c, hA | ⟨hrowc, ec, hec, _, hecev, hecalive⟩⟩ := hsup
      · exact absurd ⟨a, u, fun h => hyu h.symm, hrowp, s, hsp', by rw [hsp]; exact hkp,
          j, hsev⟩ hA.2.2
      · have hecev' : ec.event = MaybeEvent.some (τ.rcv (b + 1) c y) := hecev
        have hecH := mem_of_acc hpH hec
        refine Classical.byCases (p := ∀ (V' : PreHistory P S.EventType) (l : S.Value),
          row V' l → row p.time l) (fun hfull => ?_) (fun hnfull => ?_)
        · -- the largest row: one value
          exfalso
          obtain ⟨d₁, l₁, hd₁, hd₁ev, hrow₁⟩ :=
            direct_of_sup hR hE _ (Nat.lt_succ_self _) hωH (hR.promise? hωH hωev).1
          obtain ⟨d₂, l₂, hd₂, hd₂ev, hrow₂⟩ :=
            direct_of_sup hR hE _ (Nat.lt_succ_self _) hpH hsup'
          have hd₁p : d₁ ≪ p := acc_trans hpH (acc_trans hsH hd₁ hω) hsp'
          exact hyu (full_unique hR hE hpH hfull hd₁p hd₂ hd₁ev hrow₁ hd₂ev hrow₂).symm
        · have hshows : Shows p.time := Classical.byContradiction fun hns =>
            hnfull (fun V' l hr => hE.full_of_not_shows hns hr)
          have hrk1 : rk p.time ≠ 0 := fun h0 => hnfull (hE.rkZero h0)
          -- a common member sequential in the view promised `y` outside the basis
          have key : ∀ k₂, k₂ ∈ Q a → k₂ ∈ Q c → isSequential (Event := S.EventType) k₂ p.time →
              ∃ py : World P S.EventType, py ≪ ec ∧ py.place = k₂ ∧ IsPromise (τ.base b) py ∧
                ¬ py ≪ e r₀ := by
            intro k₂ hk₂a hk₂c hk₂p
            obtain ⟨py, hpy, hpyp, hpyev, hpylast⟩ := ((hR.rcvAll hecH hecev').2.2 k₂ hk₂c).2
            obtain ⟨pu, hpu, hpup, hpuev, hpulast⟩ := ((hR.rcvAll her₀H her₀ev').2.2 k₂ hk₂a).2
            have hpus : pu ≪ s := hsβ pu (by rw [hpup]; exact hk₂a) ⟨u, hpuev⟩ hpu
            have hpup' : pu ≪ p := acc_trans hpH hpus hsp'
            have hpuec : pu ≪ ec := Classical.byContradiction fun hno =>
              hecalive ⟨hshows, k₂, hk₂c, hk₂p, pu, hpup', hpup, ⟨u, hpuev⟩, hno⟩
            have hpupy : pu ≪ py := by
              rcases hpylast pu hpuec hpup ⟨u, hpuev⟩ with h | h
              · exact absurd ((τ.base b).promise_inj
                  (MaybeEvent.some.inj ((h ▸ hpuev).symm.trans hpyev))).symm hyu
              · exact h
            refine ⟨py, hpy, hpyp, ⟨y, hpyev⟩, fun h => ?_⟩
            rcases hpulast py h hpyp ⟨y, hpyev⟩ with h' | h'
            · exact absurd (h' ▸ hpupy) (PreHistory.accessible_irrefl _)
            · exact acc_asymm hpupy h'
          refine Classical.byCases (p := rk p.time = rk H.val) (fun hfin => ?_) (fun _ => ?_)
          · -- the rank of the end: an honest common member, which has moved
            obtain ⟨k₂, hk₂a, hk₂c, hk₂⟩ := hE.meet a c
              (Or.inr ⟨hE.row_final hpH hfin a hrowp, hE.row_final hpH hfin c hrowc⟩)
            obtain ⟨py, hpy, hpyp, hpyP, hpynot⟩ := key k₂ hk₂a hk₂c (seq_of_mem hpH k₂ hk₂)
            obtain ⟨hekH, hekp, hekev⟩ := he.mem k₂ hk₂a
            have hpyH := mem_of_acc hecH hpy
            have hnot : ¬ py ≪ e k₂ :=
              fun h => hpynot ((he.same k₂ r₀ k₂ hk₂a hr₀ hk₂a py hpyp hpyP).mp h)
            have hafter : e k₂ ≪ py := by
              rcases trichotomy hk₂ hekH hpyH hekp hpyp with h | h | h
              · exact h
              · exact absurd h hnot
              · obtain ⟨z, hz⟩ := hpyP
                exact absurd (MaybeEvent.some.inj ((h ▸ hekev).symm.trans hz))
                  (τ.base b).decisive_ne_promise
            have hpyT : py ≪ T := acc_trans hT (acc_trans hpH hpy hec) hpT
            exact ⟨py, ⟨hpyH, hpyp ▸ hk₂a, hpyp ▸ hk₂, hpyP, hpyp ▸ hafter,
              hE.rowAnti (time_sub_of_acc hT hpyT) hrow⟩, hpyT⟩
          · refine Classical.byCases (p := rk p.time = rk T.time) (fun heq => ?_) (fun hne => ?_)
            · -- the same row: stay in `T`
              obtain ⟨k₂, hk₂a, hk₂c, hk₂⟩ := hE.meetS (seq_of_mem hT) hrow
                (hE.row_same hT hpT heq c hrowc)
              obtain ⟨py, hpy, hpyp, hpyP, hpynot⟩ := key k₂ hk₂a hk₂c (seq_mono hsubp hk₂)
              have hpyp' : py ≪ p := acc_trans hpH hpy hec
              exact ih (Nat.lt_of_lt_of_le (PreHistory.height_lt_of_accessible hpyp')
                (Nat.le_of_lt_succ hlt)) hT hrow hpin hrk hk₂a hk₂ (acc_trans hT hpyp' hpT)
                hpyp hpyP hpynot
            · -- a smaller rank: go down, with the round below
              have hlt' : rk p.time < rk T.time := Nat.lt_of_le_of_ne (hE.rk_sub hT hpT) hne
              cases j with
              | zero => exfalso; omega
              | succ j' =>
                have hpin' : PinS τ b Q (e r₀) p.time a u j' :=
                  (pinS_drop hR her₀H hsH hsev hse hsβ).mono (time_sub_of_acc hpH hsp')
                obtain ⟨k₂, hk₂a, hk₂c, hk₂⟩ := hE.meetS (seq_of_mem hpH) hrowp hrowc
                obtain ⟨py, hpy, hpyp, hpyP, hpynot⟩ := key k₂ hk₂a hk₂c hk₂
                have hpyp' : py ≪ p := acc_trans hpH hpy hec
                obtain ⟨g, hg, hgp⟩ := ih (Nat.lt_of_lt_of_le
                  (PreHistory.height_lt_of_accessible hpyp') (Nat.le_of_lt_succ hlt)) hpH hrowp
                  hpin' (by omega) hk₂a hk₂ hpyp' hpyp hpyP hpynot
                exact ⟨g, hg, acc_trans hT hgp hpT⟩

/-- **If a decisive vote of the certificate for `(a, u)` is dead in a view where
`a` is in the row, somebody honest in the quorum of `a` promised after its own
decisive vote, in that view.** -/
theorem stepS (hR : Rules τ b Q row H) (hE : EnvK b Q row rk H) {a u : S.Value}
    {e : P → World P S.EventType} (he : TData (τ.base b) Q H.val e a u)
    {w : World P S.EventType} (hw : w ∈ H.val) (hrow : row w.time a) {r : P} (hr : r ∈ Q a)
    (herw : e r ≪ w) (hdead : DeadT (τ.base b) Q w.time (e r) a) :
    ∃ g, MoverT (τ.base b) Q row H e a g ∧ g ≪ w := by
  obtain ⟨_, r', hr'Q, hr'seq, g', hg'w, hg'p, hg'P, hg'not⟩ := hdead
  obtain ⟨herH, _, herev⟩ := he.mem r hr
  have herev' : (e r).event = MaybeEvent.some (τ.rcv (b + 1) a u) := herev
  have hpin : PinS τ b Q (e r) w.time a u b :=
    (pinS_of_decisive hR herH herev').mono (time_sub_of_acc hw herw)
  have hrk : rk w.time ≤ b + 1 := Nat.le_trans (hE.rk_le hw) hE.rkBound
  exact descS hR hE he hr _ (Nat.lt_succ_self _) hw hrow hpin hrk hr'Q hr'seq hg'w hg'p hg'P
    hg'not

/-- After a delivery from decisive votes on one basis, a mover has a mover in
its past. -/
theorem stepT (hR : Rules τ b Q row H) (hE : EnvK b Q row rk H) {a u : S.Value}
    {e : P → World P S.EventType} (he : TData (τ.base b) Q H.val e a u)
    {g : World P S.EventType} (hg : MoverT (τ.base b) Q row H e a g) :
    ∃ g', MoverT (τ.base b) Q row H e a g' ∧ g' ≪ g := by
  obtain ⟨hgH, hgQ, hgseq, hgP, heg, hrow⟩ := hg
  obtain ⟨hemH, hemp, hemev⟩ := he.mem g.place hgQ
  have hemev' : (e g.place).event = MaybeEvent.some (τ.rcv (b + 1) a u) := hemev
  -- either the mover has an earlier promise after its vote, or this is the first
  refine Classical.byCases (p := ∃ g' : World P S.EventType, g' ≪ g ∧ g'.place = g.place ∧
      IsPromise (τ.base b) g' ∧ e g.place ≪ g') ?_ ?_
  · rintro ⟨g', hg'g, hg'p, hg'P, heg'⟩
    exact ⟨g', ⟨mem_of_acc hgH hg'g, hg'p ▸ hgQ, hg'p ▸ hgseq, hg'P, hg'p ▸ heg',
      hE.rowAnti (time_sub_of_acc hgH hg'g) hrow⟩, hg'g⟩
  · intro hfirst
    -- the current promise in the mover's view is still the one of the basis
    obtain ⟨_, _, hcurAll⟩ := hR.rcvAll hemH hemev'
    obtain ⟨g₀, hg₀mem, hg₀p, hg₀ev, hg₀last⟩ := (hcurAll g.place hgQ).2
    have hcur : Cur (τ.base b) g.time g.place u := by
      refine ⟨g₀, acc_trans hgH hg₀mem heg, hg₀p, hg₀ev, fun g'' hg''mem hg''p hg''P => ?_⟩
      rcases trichotomy hgseq (mem_of_acc hgH hg''mem) hemH hg''p hemp with h | h | h
      · exact hg₀last g'' h hg''p hg''P
      · exact absurd ⟨g'', hg''mem, hg''p, hg''P, h⟩ hfirst
      · obtain ⟨z, hz⟩ := hg''P
        exact absurd (MaybeEvent.some.inj ((h ▸ hz).symm.trans hemev')).symm τ.rcv_ne_promise
    obtain ⟨y, hgev⟩ := hgP
    obtain ⟨_, huniq, hncur⟩ := hR.promise? hgH hgev
    have hyu : y ≠ u := fun h => hncur (h ▸ hcur)
    have hnosup : ¬ Sup τ b Q row g.time u := fun h => hyu (huniq u h).symm
    -- so the mover's decisive vote is dead in its view
    have hdead : DeadT (τ.base b) Q g.time (e g.place) a := by
      refine Classical.byContradiction fun hnd =>
        hnosup ⟨a, Or.inr ⟨hrow, e g.place, heg, ?_, hemev, hnd⟩⟩
      exact hemp.symm ▸ seq_mono (time_sub hgH) hgseq
    exact stepS hR hE he hgH hrow hgQ heg hdead

/-- After a delivery from decisive votes on one basis nobody moves. -/
theorem no_moverT (hR : Rules τ b Q row H) (hE : EnvK b Q row rk H) {a u : S.Value}
    {e : P → World P S.EventType} (he : TData (τ.base b) Q H.val e a u)
    {g : World P S.EventType} (hg : MoverT (τ.base b) Q row H e a g) : False := by
  have key : ∀ n : Nat, ∀ g : World P S.EventType, PreHistory.height g.time < n →
      MoverT (τ.base b) Q row H e a g → False := by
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

/-- If `a` is correlated with `c` at the end, `a` is in the common row at
everything in the past of a decisive vote for `c`. -/
theorem row_of_corr (hR : Rules τ b Q row H) (hE : EnvK b Q row rk H) {a c x : S.Value}
    (hcorr : a = c ∨ (row H.val a ∧ row H.val c))
    {t g : World P S.EventType} (ht : t ∈ H.val)
    (htev : t.event = MaybeEvent.some (τ.rcv (b + 1) c x)) (hg : g ≪ t) : row g.time a := by
  rcases hcorr with rfl | ⟨ha, _⟩
  · exact hE.rowAnti (time_sub_of_acc ht hg) (hR.rcvAll ht htev).2.1
  · exact hE.rowAnti (fun s hs => mem_of_acc (mem_of_acc ht hg) hs) ha

/-- A delivery from direct votes and a delivery from decisive votes agree. -/
theorem agree_DT (hR : Rules τ b Q row H) (hE : EnvK b Q row rk H) {a c u u' : S.Value}
    (hcorr : a = c ∨ (row H.val a ∧ row H.val c))
    (hD : DQuorum (τ.base b) Q H.val a u) (hT : TQuorum (τ.base b) Q H.val c u') : u = u' := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨n, hna, hnc, hn⟩ := hE.meet a c hcorr
  obtain ⟨e, he⟩ := hT
  obtain ⟨henH, henp, henev⟩ := he.mem n hnc
  have henev' : (e n).event = MaybeEvent.some (τ.rcv (b + 1) c u') := henev
  -- the promise on which `n` cast its decisive vote
  obtain ⟨g, hgmem, hgp, hgev, _⟩ := ((hR.rcvAll henH henev').2.2 n hnc).2
  have hgH := mem_of_acc henH hgmem
  exact no_moverD hR hE hD (g := g) ⟨hgH, hgp ▸ hna, hgp ▸ hn, ⟨u', fun h => hne h.symm, hgev⟩,
    row_of_corr hR hE hcorr henH henev' hgmem⟩

/-- Two deliveries from decisive votes: the common member's promise behind the
first cannot be earlier than its promise behind the second. -/
theorem agree_TT_aux (hR : Rules τ b Q row H) (hE : EnvK b Q row rk H) {a c u u' : S.Value}
    (hcorr : a = c ∨ (row H.val a ∧ row H.val c))
    {ea ec : P → World P S.EventType} (hea : TData (τ.base b) Q H.val ea a u)
    (hec : TData (τ.base b) Q H.val ec c u') {n : P} (hna : n ∈ Q a) (hnc : n ∈ Q c)
    (hn : isSequential (Event := S.EventType) n H.val)
    {g₁ g₂ : World P S.EventType}
    (hg₁last : ∀ g' : World P S.EventType, g' ∈ (ea n).time → g'.place = n →
      IsPromise (τ.base b) g' → g' = g₁ ∨ g' ≪ g₁)
    (hg₂mem : g₂ ≪ ec n) (hg₂p : g₂.place = n)
    (hg₂ev : g₂.event = MaybeEvent.some ((τ.base b).promise u')) (h₁₂ : g₁ ≪ g₂) : False := by
  obtain ⟨heaH, heap, heaev⟩ := hea.mem n hna
  obtain ⟨hecH, _, hecev⟩ := hec.mem n hnc
  have hecev' : (ec n).event = MaybeEvent.some (τ.rcv (b + 1) c u') := hecev
  have hg₂H := mem_of_acc hecH hg₂mem
  -- the later promise comes after the first decisive vote
  have hafter : ea n ≪ g₂ := by
    rcases trichotomy hn heaH hg₂H heap hg₂p with h | h | h
    · exact h
    · rcases hg₁last g₂ h hg₂p ⟨u', hg₂ev⟩ with h' | h'
      · exact absurd (h' ▸ h₁₂) (PreHistory.accessible_irrefl _)
      · exact (acc_asymm h₁₂ h').elim
    · exact absurd (MaybeEvent.some.inj ((h ▸ heaev).symm.trans hg₂ev))
        (τ.base b).decisive_ne_promise
  exact no_moverT hR hE hea (g := g₂) ⟨hg₂H, hg₂p ▸ hna, hg₂p ▸ hn, ⟨u', hg₂ev⟩, hg₂p ▸ hafter,
    row_of_corr hR hE hcorr hecH hecev' hg₂mem⟩

/-- **Agreement.** Under the rules and the assumptions on the environment, two
learners that are correlated at the end (equal, or both in the common row) do
not have certificates for different values. -/
theorem agreement (hR : Rules τ b Q row H) (hE : EnvK b Q row rk H) {a c u u' : S.Value}
    (hcorr : a = c ∨ (row H.val a ∧ row H.val c))
    (ha : Delivered (τ.base b) Q H.val a u) (hc : Delivered (τ.base b) Q H.val c u') :
    u = u' := by
  have hcorr' : c = a ∨ (row H.val c ∧ row H.val a) := by
    rcases hcorr with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.2, h.1⟩
  rcases ha with hDa | hTa <;> rcases hc with hDc | hTc
  · -- two deliveries from direct votes: the common member echoed once
    obtain ⟨n, hna, hnc, hn⟩ := hE.meet a c hcorr
    obtain ⟨d₁, hd₁H, hd₁p, hd₁ev⟩ := hDa n hna
    obtain ⟨d₂, hd₂H, hd₂p, hd₂ev⟩ := hDc n hnc
    have hd₁ev' : d₁.event = MaybeEvent.some (τ.dir b a u) := hd₁ev
    have hd₂ev' : d₂.event = MaybeEvent.some (τ.dir b c u') := hd₂ev
    obtain ⟨e₁, he₁mem, he₁p, he₁ev⟩ := echo_of_dir hR b hd₁H hd₁ev' n hna
    obtain ⟨e₂, he₂mem, he₂p, he₂ev⟩ := echo_of_dir hR b hd₂H hd₂ev' n hnc
    exact echo_unique hR (fun _ h => h) hn (mem_of_acc hd₁H he₁mem) (mem_of_acc hd₂H he₂mem)
      he₁p he₂p he₁ev he₂ev
  · exact agree_DT hR hE hcorr hDa hTc
  · exact (agree_DT hR hE hcorr' hDc hTa).symm
  · -- two deliveries from decisive votes: compare the promises of the common member
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨n, hna, hnc, hn⟩ := hE.meet a c hcorr
    obtain ⟨ea, hea⟩ := hTa
    obtain ⟨ec, hec⟩ := hTc
    obtain ⟨heaH, _, heaev⟩ := hea.mem n hna
    obtain ⟨hecH, _, hecev⟩ := hec.mem n hnc
    have heaev' : (ea n).event = MaybeEvent.some (τ.rcv (b + 1) a u) := heaev
    have hecev' : (ec n).event = MaybeEvent.some (τ.rcv (b + 1) c u') := hecev
    obtain ⟨g₁, hg₁mem, hg₁p, hg₁ev, hg₁last⟩ := ((hR.rcvAll heaH heaev').2.2 n hna).2
    obtain ⟨g₂, hg₂mem, hg₂p, hg₂ev, hg₂last⟩ := ((hR.rcvAll hecH hecev').2.2 n hnc).2
    rcases trichotomy hn (mem_of_acc heaH hg₁mem) (mem_of_acc hecH hg₂mem) hg₁p hg₂p with h | h | h
    · exact agree_TT_aux hR hE hcorr hea hec hna hnc hn hg₁last hg₂mem hg₂p hg₂ev h
    · exact agree_TT_aux hR hE hcorr' hec hea hnc hna hn hg₂last hg₁mem hg₁p hg₁ev h
    · exact hne ((τ.base b).promise_inj (MaybeEvent.some.inj ((h ▸ hg₁ev).symm.trans hg₂ev)))

/-- **Agreement for delivery events.** Two deliveries for learners correlated at
the end carry the same value. -/
theorem agreement_events (hR : Rules τ b Q row H) (hE : EnvK b Q row rk H) {a c u u' : S.Value}
    (hcorr : a = c ∨ (row H.val a ∧ row H.val c))
    {t t' : World P S.EventType} (ht : t ∈ H.val) (ht' : t' ∈ H.val)
    (hev : t.event = MaybeEvent.some ((τ.base b).deliver a u))
    (hev' : t'.event = MaybeEvent.some ((τ.base b).deliver c u')) : u = u' :=
  agreement hR hE hcorr ((hR.deliver? ht hev).mono (time_sub ht))
    ((hR.deliver? ht' hev').mono (time_sub ht'))

/-! ## At most one supported value -/

/-- **At most one value is supported in a view.** -/
theorem sup_unique (hR : Rules τ b Q row H) (hE : EnvK b Q row rk H) {t : World P S.EventType}
    (ht : t ∈ H.val) {u y : S.Value} (hu : Sup τ b Q row t.time u)
    (hy : Sup τ b Q row t.time y) : u = y := by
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
  · exact hnd₁ ⟨l₂, y, fun h => hne h.symm, hrow₂, e₂, he₂, hs₂, b + 1, hev₂⟩
  · exact hnd₂ ⟨l₁, u, hne, hrow₁, e₁, he₁, hs₁, b + 1, hev₁⟩
  · have hev₁' : e₁.event = MaybeEvent.some (τ.rcv (b + 1) l₁ u) := hev₁
    have hev₂' : e₂.event = MaybeEvent.some (τ.rcv (b + 1) l₂ y) := hev₂
    refine Classical.byCases (p := Shows t.time) (fun hshows => ?_) (fun hns => ?_)
    · obtain ⟨g₁, hg₁, hg₁p, hg₁ev, hlast₁⟩ :=
        ((hR.rcvAll (mem_of_acc ht he₁) hev₁').2.2 k hk₁).2
      obtain ⟨g₂, hg₂, hg₂p, hg₂ev, hlast₂⟩ :=
        ((hR.rcvAll (mem_of_acc ht he₂) hev₂').2.2 k hk₂).2
      have hg₁t := acc_trans ht hg₁ he₁
      have hg₂t := acc_trans ht hg₂ he₂
      rcases hk g₁ g₂ hg₁t hg₂t hg₁p hg₂p with h | h | h
      · exact absurd (tt_dead hshows hk hk₁ hlast₁ hg₂t hg₂p ⟨y, hg₂ev⟩ h) hnd₁
      · exact absurd (tt_dead hshows hk hk₂ hlast₂ hg₁t hg₁p ⟨u, hg₁ev⟩ h) hnd₂
      · exact hne ((τ.base b).promise_inj (MaybeEvent.some.inj ((h ▸ hg₁ev).symm.trans hg₂ev)))
    · obtain ⟨d₁, l₁', hd₁, hd₁ev, hr₁⟩ := direct_of_sup hR hE _ (Nat.lt_succ_self _) ht hu'
      obtain ⟨d₂, l₂', hd₂, hd₂ev, hr₂⟩ := direct_of_sup hR hE _ (Nat.lt_succ_self _) ht hy'
      exact hne (full_unique hR hE ht (fun V' l hr => hE.full_of_not_shows hns hr)
        hd₁ hd₂ hd₁ev hr₁ hd₂ev hr₂)

end Agreement

end ModalDistribution.LowerBound.BRK
