import ModalDistribution.LowerBound.BallotRecoveryRoundsLiveness
import ModalDistribution.LowerBound.BallotRecoveryFreeCompletion

/-!
# Ballot recovery for `B` row changes: fair completion

The construction of `BallotRecoveryFreeCompletion.lean`, for the rules of
`BallotRecoveryRounds.lean`: above the visible part of a history, live
participants take one owed action at a time, each new tuple seeing everything
visible so far, and then each makes one observation.

Direct votes of each round are made once. Recovery votes of each round can be
repeated, and are repeated only after a new promise by a member of the quorum;
the measure counts those that are up to date. As before, in the extension a
recovery vote for `x` is cast only while no other value is supported, so that a
supported value stays supported after every step (`sup_step`), every live
participant makes at most one new promise, and the extension stops.
-/

namespace ModalDistribution.LowerBound.BRK

open ModalDistribution.LowerBound.BR
  (Symbols Has IsPromise Cur Shows DeadT AliveT DQuorum TData TQuorum Delivered
    time_sub mem_of_acc acc_trans time_sub_of_acc acc_asymm seq_mono trichotomy
    Terminal IsReal Fair cur_step cur_new)
open ModalDistribution.LowerBound.BRF (cur_unique)
open scoped PreHistory
open ModalDistribution.LowerBound.HBB4.Stable.Construction
  (append mem_append append_subset append_mem append_sequential_iff)
open ModalDistribution.LowerBound.ObservationClosure (layer tick mem_layer subset_layer tick_mem)
open ModalDistribution.LowerBound.HiddenObservation
  (union_append_sequential_iff union_layer_sequential_iff)
open ModalDistribution.LowerBound.FiniteSaturation
  (count count_le_length count_mono count_strict bounded_max)

set_option autoImplicit false

variable {S : Signature.{0, 0, 0}} {P : Type}

/-! ## The rules, tuple by tuple -/

section Ok

variable {τ : Syms S} {b : Nat} {Q : S.Value → Set P}
  {row : PreHistory P S.EventType → S.Value → Prop} {rk : PreHistory P S.EventType → Nat}

/-- What the rules ask of one tuple. -/
structure Ok (τ : Syms S) (b : Nat) (Q : S.Value → Set P)
    (row : PreHistory P S.EventType → S.Value → Prop) (t : World P S.EventType) : Prop where
  echoNE : ∀ {u : World P S.EventType} {x y : S.Value},
    t.event = MaybeEvent.some ((τ.base b).echo x) → u ≪ t → u.place = t.place →
    u.event = MaybeEvent.some ((τ.base b).echo y) → x = y
  dirNP : ∀ {i : Nat} {l x : S.Value}, t.event = MaybeEvent.some (τ.dir i l x) →
    t.place ∈ Q l ∧ ¬ ∃ y, y ≠ x ∧ Has t.time t.place ((τ.base b).promise y)
  dir0? : ∀ {l x : S.Value}, t.event = MaybeEvent.some (τ.dir 0 l x) →
    ∀ m, m ∈ Q l → Has t.time m ((τ.base b).echo x)
  dirS? : ∀ {i : Nat} {l x : S.Value}, t.event = MaybeEvent.some (τ.dir (i + 1) l x) →
    ∀ m, m ∈ Q l → Has t.time m (τ.dir i l x)
  promise? : ∀ {x : S.Value}, t.event = MaybeEvent.some ((τ.base b).promise x) →
    Sup τ b Q row t.time x ∧ (∀ y, Sup τ b Q row t.time y → y = x) ∧
      ¬ Cur (τ.base b) t.time t.place x
  rcvAll : ∀ {j : Nat} {l x : S.Value}, t.event = MaybeEvent.some (τ.rcv j l x) →
    t.place ∈ Q l ∧ row t.time l ∧
      ∀ r, r ∈ Q l → isSequential (Event := S.EventType) r t.time ∧ Cur (τ.base b) t.time r x
  rcvS? : ∀ {j : Nat} {l x : S.Value}, t.event = MaybeEvent.some (τ.rcv (j + 1) l x) →
    ∀ r, r ∈ Q l → ∃ s : World P S.EventType, s ≪ t ∧ s.place = r ∧
      s.event = MaybeEvent.some (τ.rcv j l x) ∧ Fresh τ b Q t.time l s
  deliver? : ∀ {l x : S.Value}, t.event = MaybeEvent.some ((τ.base b).deliver l x) →
    Delivered (τ.base b) Q t.time l x

theorem Rules.ok {H : History P S.EventType} (hR : Rules τ b Q row H) {t : World P S.EventType}
    (ht : t ∈ H.val) : Ok τ b Q row t :=
  ⟨fun hev hu hup huev => hR.echoNE ht hev hu hup huev, fun hev => hR.dirNP ht hev,
    fun hev => hR.dir0? ht hev, fun hev => hR.dirS? ht hev, fun hev => hR.promise? ht hev,
    fun hev => hR.rcvAll ht hev, fun hev => hR.rcvS? ht hev, fun hev => hR.deliver? ht hev⟩

theorem rules_of_ok {H : History P S.EventType}
    (h : ∀ t : World P S.EventType, t ∈ H.val → Ok τ b Q row t) : Rules τ b Q row H :=
  ⟨fun ht hev hu hup huev => (h _ ht).echoNE hev hu hup huev, fun ht hev => (h _ ht).dirNP hev,
    fun ht hev => (h _ ht).dir0? hev, fun ht hev => (h _ ht).dirS? hev,
    fun ht hev => (h _ ht).promise? hev, fun ht hev => (h _ ht).rcvAll hev,
    fun ht hev => (h _ ht).rcvS? hev, fun ht hev => (h _ ht).deliver? hev⟩

/-- An observation satisfies the rules. -/
theorem ok_null {t : World P S.EventType} (h : t.event = MaybeEvent.none) : Ok τ b Q row t :=
  ⟨fun hev _ _ _ => MaybeEvent.noConfusion (h.symm.trans hev),
    fun hev => MaybeEvent.noConfusion (h.symm.trans hev),
    fun hev => MaybeEvent.noConfusion (h.symm.trans hev),
    fun hev => MaybeEvent.noConfusion (h.symm.trans hev),
    fun hev => MaybeEvent.noConfusion (h.symm.trans hev),
    fun hev => MaybeEvent.noConfusion (h.symm.trans hev),
    fun hev => MaybeEvent.noConfusion (h.symm.trans hev),
    fun hev => MaybeEvent.noConfusion (h.symm.trans hev)⟩

/-- The assumptions pass to a history with the same exposed participants. -/
theorem EnvK.transfer {H H' : History P S.EventType} (h : EnvK b Q row rk H)
    (hs : ∀ p, isSequential (Event := S.EventType) p H'.val ↔
      isSequential (Event := S.EventType) p H.val) : EnvK b Q row rk H' where
  self := fun a => by
    obtain ⟨n, hn, hsn⟩ := h.self a
    exact ⟨n, hn, (hs n).mpr hsn⟩
  meetS := fun hV ha hc => h.meetS (fun p hp => hV p ((hs p).mpr hp)) ha hc
  rowExp := h.rowExp
  rkMono := h.rkMono
  rkRow := fun hV hVV heq l hl => h.rkRow (fun p hp => hV p ((hs p).mpr hp)) hVV heq l hl
  rkZero := h.rkZero
  rkBound := by
    have h₁ : rk H'.val ≤ rk H.val := h.rkMono (fun p hp => (hs p).mpr hp)
    exact Nat.le_trans h₁ h.rkBound

/-- The rank that tells the largest row from the others. -/
noncomputable def rkTwo (row : PreHistory P S.EventType → S.Value → Prop)
    (V : PreHistory P S.EventType) : Nat := by
  classical
  exact if ∀ (V' : PreHistory P S.EventType) (l : S.Value), row V' l → row V l then 0 else 1

/-- **One row change is the case `b = 0`.** The assumptions `BRF.EnvF` of
`BallotRecoveryFree.lean` are the assumptions `EnvK` with one direct round, for
the rank that is `0` on the views with the largest row and `1` on the others. -/
theorem EnvK.of_envF {H : History P S.EventType} (h : BRF.EnvF Q row H) :
    EnvK 0 Q row (rkTwo row) H := by
  classical
  have h0 : ∀ {V : PreHistory P S.EventType}, rkTwo row V = 0 ↔
      ∀ (V' : PreHistory P S.EventType) (l : S.Value), row V' l → row V l := by
    intro V
    unfold rkTwo
    constructor
    · intro hV
      exact Classical.byContradiction fun hn => by rw [if_neg hn] at hV; omega
    · intro hV
      rw [if_pos hV]
  have hle : ∀ V : PreHistory P S.EventType, rkTwo row V ≤ 1 := by
    intro V
    unfold rkTwo
    split <;> omega
  refine ⟨h.self, h.meetS, h.rowExp, ?_, ?_, fun hV => h0.mp hV, hle _⟩
  · intro V V' hVV
    refine Classical.byCases (p := rkTwo row V' = 0) (fun hV' => ?_) (fun hV' => ?_)
    · have : rkTwo row V = 0 := h0.mpr fun W l hl => h.rowExp hVV (h0.mp hV' W l hl)
      omega
    · have := hle V
      omega
  · intro V V' hV' hVV heq l hl
    refine Classical.byCases (p := rkTwo row V' = 0) (fun hz => h0.mp hz V l hl) (fun hz => ?_)
    have hVn : ¬ ∀ (W : PreHistory P S.EventType) (l : S.Value), row W l → row V l :=
      fun hfull => hz (heq ▸ h0.mpr hfull)
    have hfin := (h.two (fun p hp => hVV p (hV' p hp))).resolve_right hVn
    exact h.rowExp hV' (hfin l hl)

end Ok

/-! ## Actions -/

/-- The event symbols are distinct where arities do not already tell them
apart. -/
structure Distinct (τ : Syms S) : Prop where
  propose_echo : τ.proposeSymb ≠ τ.echoSymb
  propose_promise : τ.proposeSymb ≠ τ.promiseSymb
  echo_promise : τ.echoSymb ≠ τ.promiseSymb
  dir_inj : ∀ i i', τ.dirSymb i = τ.dirSymb i' → i = i'
  rec_inj : ∀ j j', τ.recSymb j = τ.recSymb j' → j = j'
  dir_rec : ∀ i j, τ.dirSymb i ≠ τ.recSymb j
  dir_deliver : ∀ i, τ.dirSymb i ≠ τ.deliverSymb
  rec_deliver : ∀ j, τ.recSymb j ≠ τ.deliverSymb

/-- What a participant can do in the extension. -/
inductive Act (S : Signature.{0, 0, 0}) where
  | echo (x : S.Value)
  | dir (i : Nat) (l x : S.Value)
  | promise (x : S.Value)
  | rcv (j : Nat) (l x : S.Value)
  | deliver (l x : S.Value)

namespace Act

/-- The event of an action. -/
def ev (τ : Syms S) (b : Nat) : Act S → S.EventType
  | .echo x => (τ.base b).echo x
  | .dir i l x => τ.dir i l x
  | .promise x => (τ.base b).promise x
  | .rcv j l x => τ.rcv j l x
  | .deliver l x => (τ.base b).deliver l x

theorem ev_inj {τ : Syms S} {b : Nat} (hd : Distinct τ) {a a' : Act S}
    (h : a.ev τ b = a'.ev τ b) : a = a' := by
  have h₁ := hd.echo_promise
  have hdi : ∀ i i', τ.dirSymb i = τ.dirSymb i' ↔ i = i' :=
    fun i i' => ⟨hd.dir_inj i i', fun h => h ▸ rfl⟩
  have hri : ∀ j j', τ.recSymb j = τ.recSymb j' ↔ j = j' :=
    fun j j' => ⟨hd.rec_inj j j', fun h => h ▸ rfl⟩
  have hdr := hd.dir_rec
  have hrd : ∀ j i, τ.recSymb j ≠ τ.dirSymb i := fun j i h => hd.dir_rec i j h.symm
  have hdd := hd.dir_deliver
  have hdd' : ∀ i, τ.deliverSymb ≠ τ.dirSymb i := fun i h => hd.dir_deliver i h.symm
  have hrl := hd.rec_deliver
  have hrl' : ∀ j, τ.deliverSymb ≠ τ.recSymb j := fun j h => hd.rec_deliver j h.symm
  cases a <;> cases a' <;>
    simp [ev, Syms.dir, Syms.rcv, Syms.base, BR.Symbols.echo, BR.Symbols.promise,
      BR.Symbols.deliver, h₁, Ne.symm h₁, hdi, hri, hdr, hrd, hdd, hdd', hrl, hrl'] at h ⊢ <;>
    exact h

theorem ev_ne_propose {τ : Syms S} {b : Nat} (hd : Distinct τ) {a : Act S} {x : S.Value}
    (h : a.ev τ b = (τ.base b).propose x) : False := by
  have h₁ := hd.propose_echo
  have h₂ := hd.propose_promise
  cases a <;>
    simp [ev, Syms.dir, Syms.rcv, Syms.base, BR.Symbols.echo, BR.Symbols.promise,
      BR.Symbols.deliver, BR.Symbols.propose, Ne.symm h₁, Ne.symm h₂] at h

/-- The action is of a round that is used, and speaks of learners in `ls` and
values in `vs`. -/
def Within (b : Nat) (ls vs : List S.Value) : Act S → Prop
  | .echo x => x ∈ vs
  | .dir i l x => i ≤ b ∧ l ∈ ls ∧ x ∈ vs
  | .promise x => x ∈ vs
  | .rcv j l x => j ≤ b + 1 ∧ l ∈ ls ∧ x ∈ vs
  | .deliver l x => l ∈ ls ∧ x ∈ vs

/-- Actions made at most once by a participant. -/
def Once : Act S → Prop
  | .promise _ => False
  | .rcv _ _ _ => False
  | _ => True

end Act

/-- The actions over given rounds, learners and values. -/
def acts (b : Nat) (ls vs : List S.Value) : List (Act S) :=
  vs.flatMap (fun x => [Act.echo x, Act.promise x]) ++
    ls.flatMap (fun l => vs.flatMap (fun x => Act.deliver l x ::
      ((List.range (b + 1)).map (fun i => Act.dir i l x) ++
        (List.range (b + 2)).map (fun j => Act.rcv j l x))))

theorem mem_acts {b : Nat} {ls vs : List S.Value} {a : Act S} (h : a.Within b ls vs) :
    a ∈ acts b ls vs := by
  cases a with
  | echo x => exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨x, h, List.mem_cons_self⟩)
  | promise x =>
    exact List.mem_append_left _
      (List.mem_flatMap.mpr ⟨x, h, List.mem_cons_of_mem _ List.mem_cons_self⟩)
  | deliver l x =>
    exact List.mem_append_right _
      (List.mem_flatMap.mpr ⟨l, h.1, List.mem_flatMap.mpr ⟨x, h.2, List.mem_cons_self⟩⟩)
  | dir i l x =>
    obtain ⟨hi, hl, hx⟩ := h
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, List.mem_flatMap.mpr ⟨x, hx,
      List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩))⟩⟩)
  | rcv j l x =>
    obtain ⟨hj, hl, hx⟩ := h
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, List.mem_flatMap.mpr ⟨x, hx,
      List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩))⟩⟩)

theorem within_vals {τ : Syms S} {b : Nat} {ls vs : List S.Value} (hl : ∀ l, l ∈ ls → l ∈ vs)
    {a : Act S} (h : a.Within b ls vs) : ∀ x, x ∈ (a.ev τ b).args → x ∈ vs := by
  intro y hy
  cases a with
  | echo x =>
    have hy' : y ∈ [x] := hy
    rw [List.mem_singleton.mp hy']; exact h
  | promise x =>
    have hy' : y ∈ [x] := hy
    rw [List.mem_singleton.mp hy']; exact h
  | dir i l x =>
    have hy' : y ∈ [l, x] := hy
    rcases List.mem_cons.mp hy' with rfl | hy''
    · exact hl _ h.2.1
    · rw [List.mem_singleton.mp hy'']; exact h.2.2
  | rcv j l x =>
    have hy' : y ∈ [l, x] := hy
    rcases List.mem_cons.mp hy' with rfl | hy''
    · exact hl _ h.2.1
    · rw [List.mem_singleton.mp hy'']; exact h.2.2
  | deliver l x =>
    have hy' : y ∈ [l, x] := hy
    rcases List.mem_cons.mp hy' with rfl | hy''
    · exact hl _ h.1
    · rw [List.mem_singleton.mp hy'']; exact h.2

/-- The actions of the participants in `ps`. -/
def allowed (ps : List P) (b : Nat) (ls vs : List S.Value) : List (P × Act S) :=
  ps.flatMap (fun p => (acts b ls vs).map (fun a => (p, a)))

theorem mem_allowed {ps : List P} {b : Nat} {ls vs : List S.Value} {p : P} {a : Act S}
    (hp : p ∈ ps) (ha : a ∈ acts b ls vs) : (p, a) ∈ allowed ps b ls vs :=
  List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨a, ha, rfl⟩⟩

section Enabled

variable (τ : Syms S) (b : Nat) (Q : S.Value → Set P)
  (row : PreHistory P S.EventType → S.Value → Prop)

/-- The view has, from every member of the quorum of `l`, a recovery vote of the
round below `j` for `(l, x)` with every promise of the quorum in its past. -/
def Prev (J : PreHistory P S.EventType) (l x : S.Value) : Nat → Prop
  | 0 => True
  | j + 1 => ∀ r, r ∈ Q l → ∃ s : World P S.EventType, s ∈ J ∧ s.place = r ∧
      s.event = MaybeEvent.some (τ.rcv j l x) ∧ Fresh τ b Q J l s

/-- The action is owed by `p` in the visible history `J`, for the learners `ls`.
A recovery vote for `x` is cast only while no other value is supported. -/
def Enabled (ls : List S.Value) (J : PreHistory P S.EventType) (p : P) : Act S → Prop
  | .echo x =>
      (∃ s : World P S.EventType, s ∈ J ∧ s.event = MaybeEvent.some ((τ.base b).propose x)) ∧
      ¬ ∃ y, Has J p ((τ.base b).echo y)
  | .dir i l x => i ≤ b ∧ l ∈ ls ∧ p ∈ Q l ∧ Pin τ b Q J l x i ∧
      (¬ ∃ y, y ≠ x ∧ Has J p ((τ.base b).promise y)) ∧ ¬ Has J p (τ.dir i l x)
  | .promise x => Sup τ b Q row J x ∧ ¬ Cur (τ.base b) J p x
  | .rcv j l x => j ≤ b + 1 ∧ l ∈ ls ∧ p ∈ Q l ∧ row J l ∧
      (∀ r, r ∈ Q l → isSequential (Event := S.EventType) r J ∧ Cur (τ.base b) J r x) ∧
      Prev τ b Q J l x j ∧ (∀ y, Sup τ b Q row J y → y = x) ∧
      ¬ ∃ e : World P S.EventType, e ∈ J ∧ e.place = p ∧
        e.event = MaybeEvent.some (τ.rcv j l x) ∧ Fresh τ b Q J l e
  | .deliver l x => l ∈ ls ∧ Delivered (τ.base b) Q J l x ∧ ¬ Has J p ((τ.base b).deliver l x)

variable {τ b Q row}

/-- An owed action, taken above the visible history, satisfies the rules. -/
theorem ok_act (hd : Distinct τ) {ls : List S.Value} {J : PreHistory P S.EventType} {p : P}
    {a : Act S} (huniq : ∀ x y, Sup τ b Q row J x → Sup τ b Q row J y → x = y)
    (hen : Enabled τ b Q row ls J p a) :
    Ok τ b Q row ((p, MaybeEvent.some (a.ev τ b), J) : World P S.EventType) where
  echoNE := by
    intro u x y hev hu hup huev
    have ha : a = Act.echo x := Act.ev_inj hd (MaybeEvent.some.inj hev)
    subst ha
    exact absurd ⟨y, u, hu, hup, huev⟩ hen.2
  dirNP := by
    intro i l x hev
    have ha : a = Act.dir i l x := Act.ev_inj hd (MaybeEvent.some.inj hev)
    subst ha
    exact ⟨hen.2.2.1, hen.2.2.2.2.1⟩
  dir0? := by
    intro l x hev
    have ha : a = Act.dir 0 l x := Act.ev_inj hd (MaybeEvent.some.inj hev)
    subst ha
    exact hen.2.2.2.1
  dirS? := by
    intro i l x hev
    have ha : a = Act.dir (i + 1) l x := Act.ev_inj hd (MaybeEvent.some.inj hev)
    subst ha
    exact hen.2.2.2.1
  promise? := by
    intro x hev
    have ha : a = Act.promise x := Act.ev_inj hd (MaybeEvent.some.inj hev)
    subst ha
    exact ⟨hen.1, fun y hy => huniq y x hy hen.1, hen.2⟩
  rcvAll := by
    intro j l x hev
    have ha : a = Act.rcv j l x := Act.ev_inj hd (MaybeEvent.some.inj hev)
    subst ha
    exact ⟨hen.2.2.1, hen.2.2.2.1, hen.2.2.2.2.1⟩
  rcvS? := by
    intro j l x hev
    have ha : a = Act.rcv (j + 1) l x := Act.ev_inj hd (MaybeEvent.some.inj hev)
    subst ha
    exact hen.2.2.2.2.2.1
  deliver? := by
    intro l x hev
    have ha : a = Act.deliver l x := Act.ev_inj hd (MaybeEvent.some.inj hev)
    subst ha
    exact hen.2.1

end Enabled

/-! ## Visible histories -/

section Good

variable {τ : Syms S} {b : Nat} {Q : S.Value → Set P}
  {row : PreHistory P S.EventType → S.Value → Prop} {rk : PreHistory P S.EventType → Nat}

/-- What is fixed during the extension: the given history `H₀`, the live
participants `ps`, the learners `ls`, and a list `vs` of the values that can
occur. -/
structure Setup (τ : Syms S) (b : Nat) (Q : S.Value → Set P)
    (row : PreHistory P S.EventType → S.Value → Prop) (rk : PreHistory P S.EventType → Nat)
    (H₀ : History P S.EventType)
    (ps : List P) (ls vs : List S.Value) : Prop where
  distinct : Distinct τ
  env : EnvK b Q row rk H₀
  live : ∀ p, p ∈ ps → isSequential (Event := S.EventType) p H₀.val
  vals : ∀ w : World P S.EventType, w ∈ H₀.val → ∀ E : S.EventType,
    w.event = MaybeEvent.some E → ∀ x, x ∈ E.args → x ∈ vs
  learners : ∀ l, l ∈ ls → l ∈ vs

/-- The visible histories considered: the visible part of `H₀` together with
new tuples. The full history is `unionHist H₀ J`. -/
structure Good (τ : Syms S) (b : Nat) (Q : S.Value → Set P)
    (row : PreHistory P S.EventType → S.Value → Prop) (H₀ : History P S.EventType)
    (Vis : Set (World P S.EventType)) (ps : List P) (vs : List S.Value)
    (J : History P S.EventType) : Prop where
  rules : Rules τ b Q row (unionHist H₀ J)
  /-- What live participants did is visible. -/
  oldLive : ∀ t : World P S.EventType, t ∈ H₀.val → t.place ∈ ps → t ∈ J.val
  oldVisible : ∀ t : World P S.EventType, t ∈ J.val → t ∈ H₀.val → t ∈ Vis
  /-- New tuples are by live participants, are not proposals, and a new echo has
  its proposal in view. -/
  newOnly : ∀ t : World P S.EventType, t ∈ J.val → t ∉ H₀.val → t.place ∈ ps ∧
    (∀ x, t.event ≠ MaybeEvent.some ((τ.base b).propose x)) ∧
    ∀ x, t.event = MaybeEvent.some ((τ.base b).echo x) →
      ∃ s : World P S.EventType, s ≪ t ∧ s.event = MaybeEvent.some ((τ.base b).propose x)
  seq : ∀ p, isSequential (Event := S.EventType) p (unionHist H₀ J).val ↔
    isSequential (Event := S.EventType) p H₀.val
  /-- The value of a new promise is still supported, and is still the current
  promise of its participant. -/
  prom : ∀ g : World P S.EventType, g ∈ J.val → g ∉ H₀.val → ∀ x,
    g.event = MaybeEvent.some ((τ.base b).promise x) → Sup τ b Q row J.val x ∧ Cur (τ.base b) J.val g.place x
  vals : ∀ w : World P S.EventType, w ∈ J.val → ∀ E : S.EventType,
    w.event = MaybeEvent.some E → ∀ x, x ∈ E.args → x ∈ vs

variable {H₀ : History P S.EventType} {Vis : Set (World P S.EventType)} {ps : List P}
  {ls vs : List S.Value} {J : History P S.EventType}

/-- A new tuple is not in the given history. -/
theorem Good.fresh (hg : Good τ b Q row H₀ Vis ps vs J) {p : P} (hp : p ∈ ps)
    (e : MaybeEvent S.EventType) : ((p, e, J.val) : World P S.EventType) ∉ H₀.val := by
  intro h
  have hJ : ((p, e, J.val) : World P S.EventType) ∈ J.val := hg.oldLive _ h hp
  exact acc_asymm (t := (p, e, J.val)) (u := (p, e, J.val)) hJ hJ

theorem Good.seq_append (hg : Good τ b Q row H₀ Vis ps vs J) {p : P} (hp : p ∈ ps)
    (e : MaybeEvent S.EventType) (q : P) :
    isSequential (Event := S.EventType) q (unionHist H₀ (append J p e)).val ↔
      isSequential (Event := S.EventType) q H₀.val :=
  (union_append_sequential_iff (fun t ht htp => hg.oldLive t ht (by rw [htp]; exact hp))).trans
    (hg.seq q)

theorem Good.rules_append (hg : Good τ b Q row H₀ Vis ps vs J) {p : P}
    {e : MaybeEvent S.EventType} (hw : Ok τ b Q row ((p, e, J.val) : World P S.EventType)) :
    Rules τ b Q row (unionHist H₀ (append J p e)) := by
  apply rules_of_ok
  intro t ht
  rcases mem_unionHist.mp ht with h | h
  · exact hg.rules.ok (mem_unionHist.mpr (Or.inl h))
  · rcases mem_append.mp h with rfl | h
    · exact hw
    · exact hg.rules.ok (mem_unionHist.mpr (Or.inr h))

/-- At most one value is supported in a visible history. -/
theorem Good.uniq (hS : Setup τ b Q row rk H₀ ps ls vs) (hg : Good τ b Q row H₀ Vis ps vs J)
    {p : P} (hp : p ∈ ps) {x y : S.Value} (hx : Sup τ b Q row J.val x)
    (hy : Sup τ b Q row J.val y) : x = y := by
  have hC : EnvK b Q row rk (unionHist H₀ (append J p MaybeEvent.none)) :=
    hS.env.transfer (hg.seq_append hp MaybeEvent.none)
  have hR : Rules τ b Q row (unionHist H₀ (append J p MaybeEvent.none)) :=
    hg.rules_append (ok_null rfl)
  exact sup_unique hR hC (t := (p, MaybeEvent.none, J.val))
    (mem_unionHist.mpr (Or.inr (append_mem J p MaybeEvent.none))) hx hy

/-- **A supported value stays supported after a step**, when the step is not a
recovery vote for another value. -/
theorem sup_step (hS : Setup τ b Q row rk H₀ ps ls vs) (hg : Good τ b Q row H₀ Vis ps vs J)
    {p : P} {e : MaybeEvent S.EventType}
    (hw : Ok τ b Q row ((p, e, J.val) : World P S.EventType))
    (hrec : ∀ (j : Nat) (c y : S.Value), e = MaybeEvent.some (τ.rcv j c y) →
      ∀ x, Sup τ b Q row J.val x → x = y)
    {x : S.Value} (h : Sup τ b Q row J.val x) : Sup τ b Q row (append J p e).val x := by
  have hseq : ∀ q, isSequential (Event := S.EventType) q (append J p e).val ↔
      isSequential (Event := S.EventType) q J.val := fun q => append_sequential_iff
  have hsub := append_subset J p e
  have hshow : Shows (append J p e).val → Shows J.val :=
    fun ⟨z, hz⟩ => ⟨z, fun h => hz ((hseq z).mpr h)⟩
  have hrow' : ∀ {l}, row J.val l → row (append J p e).val l :=
    hS.env.rowExp (fun q hq => (hseq q).mpr hq)
  have hrowb : ∀ {l}, row (append J p e).val l → row J.val l :=
    hS.env.rowExp (fun q hq => (hseq q).mp hq)
  have h' := h
  obtain ⟨l, hl⟩ := h
  rcases hl with ⟨hrow, ⟨q, hq, hhas⟩, hnd⟩ | ⟨hrow, v, hv, hvs, hvev, hnd⟩
  · -- a direct vote: only a recovery vote for another value could kill it
    refine ⟨l, Or.inl ⟨hrow' hrow, ⟨q, (hseq q).mpr hq, hhas.mono hsub⟩, ?_⟩⟩
    rintro ⟨c, y, hyx, hrowc, e', he', he's, j, he'ev⟩
    rcases mem_append.mp he' with rfl | he'J
    · exact hyx (hrec j c y he'ev x h').symm
    · exact hnd ⟨c, y, hyx, hrowb hrowc, e', he'J, (hseq _).mp he's, j, he'ev⟩
  · -- a decisive vote: a member of its quorum still has the promise it was cast on
    refine ⟨l, Or.inr ⟨hrow' hrow, v, hsub _ hv, (hseq _).mpr hvs, hvev, ?_⟩⟩
    rintro ⟨hsh, r, hr, hrs, g, hgm, hgp, hgprom, hng⟩
    rcases mem_append.mp hgm with rfl | hgJ
    · obtain ⟨y, hgev⟩ := hgprom
      obtain ⟨_, huniq, hncur⟩ := hw.promise? hgev
      have hxy : x = y := huniq x h'
      subst hxy
      have hpr : p = r := hgp
      subst hpr
      apply hncur
      have hvev' : v.event = MaybeEvent.some (τ.rcv (b + 1) l x) := hvev
      have hT := (hg.rules.ok (mem_unionHist.mpr (Or.inr hv))).rcvAll hvev'
      obtain ⟨g₀, hg₀, hg₀p, hg₀ev, hlast⟩ := (hT.2.2 p hr).2
      refine ⟨g₀, J.time_subset hv g₀ hg₀, hg₀p, hg₀ev, fun g' hg' hg'p hg'prom => ?_⟩
      have hin : g' ≪ v := Classical.byContradiction fun hno =>
        hnd ⟨hshow hsh, p, hr, (hseq p).mp hrs, g', hg', hg'p, hg'prom, hno⟩
      exact hlast g' hin hg'p hg'prom
    · exact hnd ⟨hshow hsh, r, hr, (hseq r).mp hrs, g, hgJ, hgp, hgprom, hng⟩

/-- An owed action is of a round that is used, and speaks of the given learners
and values. -/
theorem enabled_within (hS : Setup τ b Q row rk H₀ ps ls vs)
    (hg : Good τ b Q row H₀ Vis ps vs J) {p : P} {a : Act S}
    (hen : Enabled τ b Q row ls J.val p a) : a.Within b ls vs := by
  cases a with
  | echo x =>
    obtain ⟨⟨s, hs, hsev⟩, _⟩ := hen
    exact hg.vals s hs _ hsev x List.mem_cons_self
  | dir i l x =>
    obtain ⟨hi, hl, hpQ, hpin, _, _⟩ := hen
    refine ⟨hi, hl, ?_⟩
    cases i with
    | zero =>
      obtain ⟨t, ht, _, htev⟩ := hpin p hpQ
      exact hg.vals t ht _ htev x List.mem_cons_self
    | succ i =>
      obtain ⟨t, ht, _, htev⟩ := hpin p hpQ
      exact hg.vals t ht _ htev x (List.mem_cons_of_mem _ List.mem_cons_self)
  | promise x =>
    obtain ⟨⟨l, ⟨_, ⟨q, _, t, ht, _, htev⟩, _⟩ | ⟨_, e, he, _, heev, _⟩⟩, _⟩ := hen
    · exact hg.vals t ht _ htev x (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hg.vals e he _ heev x (List.mem_cons_of_mem _ List.mem_cons_self)
  | rcv j l x =>
    obtain ⟨hj, hl, hpQ, _, hall, _, _, _⟩ := hen
    obtain ⟨g, hgJ, _, hgev, _⟩ := (hall p hpQ).2
    exact ⟨hj, hl, hg.vals g hgJ _ hgev x List.mem_cons_self⟩
  | deliver l x =>
    obtain ⟨hl, hdel, _⟩ := hen
    obtain ⟨n, hn, _⟩ := hS.env.self l
    refine ⟨hl, ?_⟩
    rcases hdel with hD | ⟨e, he⟩
    · obtain ⟨t, ht, _, htev⟩ := hD n hn
      exact hg.vals t ht _ htev x (List.mem_cons_of_mem _ List.mem_cons_self)
    · obtain ⟨hm, _, hev⟩ := he.mem n hn
      exact hg.vals _ hm _ hev x (List.mem_cons_of_mem _ List.mem_cons_self)

/-- An owed recovery vote is for the only value that is supported, if any. -/
theorem enabled_recovery (hS : Setup τ b Q row rk H₀ ps ls vs) {p : P} {a : Act S}
    (hen : Enabled τ b Q row ls J.val p a) (j : Nat) (c y : S.Value)
    (hrec : MaybeEvent.some (a.ev τ b) = MaybeEvent.some (τ.rcv j c y))
    (x : S.Value) (hx : Sup τ b Q row J.val x) : x = y := by
  have ha : a = Act.rcv j c y := Act.ev_inj hS.distinct (MaybeEvent.some.inj hrec)
  subst ha
  exact hen.2.2.2.2.2.2.1 x hx

/-- **A step.** An owed action by a live participant, taken above the visible
history, gives a visible history of the same kind. -/
theorem Good.step (hS : Setup τ b Q row rk H₀ ps ls vs) (hg : Good τ b Q row H₀ Vis ps vs J)
    {p : P} (hp : p ∈ ps) {a : Act S} (hen : Enabled τ b Q row ls J.val p a) :
    Good τ b Q row H₀ Vis ps vs (append J p (MaybeEvent.some (a.ev τ b))) := by
  have hw : Ok τ b Q row ((p, MaybeEvent.some (a.ev τ b), J.val) : World P S.EventType) :=
    ok_act hS.distinct (fun _ _ => hg.uniq hS hp) hen
  have hrec := enabled_recovery hS hen
  have hfresh := hg.fresh hp (MaybeEvent.some (a.ev τ b))
  refine ⟨hg.rules_append hw, ?_, ?_, ?_, hg.seq_append hp _, ?_, ?_⟩
  · exact fun t ht htp => append_subset _ _ _ t (hg.oldLive t ht htp)
  · intro t ht ht0
    rcases mem_append.mp ht with rfl | ht
    · exact absurd ht0 hfresh
    · exact hg.oldVisible t ht ht0
  · intro t ht ht0
    rcases mem_append.mp ht with rfl | ht
    · refine ⟨hp, fun x h => Act.ev_ne_propose hS.distinct (MaybeEvent.some.inj h), ?_⟩
      intro x hev
      have ha : a = Act.echo x := Act.ev_inj hS.distinct (MaybeEvent.some.inj hev)
      subst ha
      obtain ⟨⟨s, hs, hsev⟩, _⟩ := hen
      exact ⟨s, hs, hsev⟩
    · exact hg.newOnly t ht ht0
  · intro g hgm hg0 x hgev
    rcases mem_append.mp hgm with rfl | hgJ
    · have ha : a = Act.promise x := Act.ev_inj hS.distinct (MaybeEvent.some.inj hgev)
      subst ha
      exact ⟨sup_step hS hg hw hrec hen.1, cur_new⟩
    · obtain ⟨hs, hc⟩ := hg.prom g hgJ hg0 x hgev
      refine ⟨sup_step hS hg hw hrec hs, cur_step hc ?_⟩
      rintro y ⟨hpg, hev⟩
      have ha : a = Act.promise y := Act.ev_inj hS.distinct (MaybeEvent.some.inj hev)
      subst ha
      have hyx : y = x := hg.uniq hS hp hen.1 hs
      subst hyx
      exact hen.2 (by rw [hpg]; exact hc)
  · intro w' hw' E hE x hx
    rcases mem_append.mp hw' with rfl | hw'
    · have hE' : a.ev τ b = E := MaybeEvent.some.inj hE
      subst hE'
      exact within_vals hS.learners (enabled_within hS hg hen) x hx
    · exact hg.vals w' hw' E hE x hx

end Good

/-! ## The measure -/

section Rank

variable {τ : Syms S} {b : Nat} {Q : S.Value → Set P}
  {row : PreHistory P S.EventType → S.Value → Prop} {rk : PreHistory P S.EventType → Nat}

/-- `p` has made the action, for actions made once. -/
def SeenOnce (τ : Syms S) (b : Nat) (J : PreHistory P S.EventType) (pa : P × Act S) : Prop :=
  pa.2.Once ∧ Has J pa.1 (pa.2.ev τ b)

/-- `p` has a recovery vote of that round for `(l, x)` with every promise of the
quorum in its past. -/
def SeenSat (τ : Syms S) (b : Nat) (Q : S.Value → Set P) (J : PreHistory P S.EventType) :
    P × Act S → Prop
  | (p, .rcv j l x) => ∃ e : World P S.EventType, e ∈ J ∧ e.place = p ∧
      e.event = MaybeEvent.some (τ.rcv j l x) ∧ Fresh τ b Q J l e
  | _ => False

/-- `p` has made a new promise. -/
def SeenProm (τ : Syms S) (b : Nat) (H₀ : History P S.EventType)
    (J : PreHistory P S.EventType) (p : P) : Prop :=
  ∃ g : World P S.EventType, g ∈ J ∧ g ∉ H₀.val ∧ g.place = p ∧ IsPromise (τ.base b) g

/-- New promises, weighted; recovery votes that are up to date; actions made
once. -/
noncomputable def rank (τ : Syms S) (b : Nat) (Q : S.Value → Set P)
    (H₀ : History P S.EventType) (ps : List P) (ls vs : List S.Value)
    (J : History P S.EventType) : Nat :=
  count (SeenProm τ b H₀ J.val) ps * ((allowed ps b ls vs).length + 1) +
    count (SeenSat τ b Q J.val) (allowed ps b ls vs) +
    count (SeenOnce τ b J.val) (allowed ps b ls vs)

variable {H₀ : History P S.EventType} {Vis : Set (World P S.EventType)} {ps : List P}
  {ls vs : List S.Value} {J : History P S.EventType}

theorem rank_le (J : History P S.EventType) :
    rank τ b Q H₀ ps ls vs J ≤
      ps.length * ((allowed ps b ls vs).length + 1) + (allowed ps b ls vs).length +
        (allowed ps b ls vs).length := by
  have h₁ := Nat.mul_le_mul_right ((allowed ps b ls vs).length + 1)
    (count_le_length (SeenProm τ b H₀ J.val) ps)
  have h₂ := count_le_length (SeenSat τ b Q J.val) (allowed ps b ls vs)
  have h₃ := count_le_length (SeenOnce τ b J.val) (allowed ps b ls vs)
  unfold rank
  omega

theorem seenProm_mono {V V' : PreHistory P S.EventType} (hsub : V ⊆ V') {p : P}
    (h : SeenProm τ b H₀ V p) : SeenProm τ b H₀ V' p := by
  obtain ⟨g, hg, hnew, hgp, hprom⟩ := h
  exact ⟨g, hsub _ hg, hnew, hgp, hprom⟩

theorem seenOnce_mono {V V' : PreHistory P S.EventType} (hsub : V ⊆ V') {pa : P × Act S}
    (h : SeenOnce τ b V pa) : SeenOnce τ b V' pa :=
  ⟨h.1, h.2.mono hsub⟩

/-- A tuple with every promise of the quorum in its past keeps that property
after a step that is not a promise. -/
theorem fresh_step {p : P} {e : MaybeEvent S.EventType}
    (hnp : ¬ IsPromise (τ.base b) ((p, e, J.val) : World P S.EventType)) {l : S.Value}
    {v : World P S.EventType} (h : Fresh τ b Q J.val l v) : Fresh τ b Q (append J p e).val l v := by
  intro r hr g hg hgp hprom
  rcases mem_append.mp hg with rfl | hgJ
  · exact absurd hprom hnp
  · exact h r hr g hgJ hgp hprom

/-- A step that is not a promise leaves recovery votes up to date. -/
theorem seenSat_step {p : P} {e : MaybeEvent S.EventType}
    (hnp : ¬ IsPromise (τ.base b) ((p, e, J.val) : World P S.EventType)) {pa : P × Act S}
    (h : SeenSat τ b Q J.val pa) : SeenSat τ b Q (append J p e).val pa := by
  rcases pa with ⟨q, a⟩
  cases a with
  | rcv j l x =>
    obtain ⟨v, hv, hvp, hvev, hall⟩ := h
    exact ⟨v, append_subset J p e v hv, hvp, hvev, fresh_step hnp hall⟩
  | echo x => exact False.elim h
  | dir i l x => exact False.elim h
  | promise x => exact False.elim h
  | deliver l x => exact False.elim h

/-- A new tuple that is not a promise has every promise of the visible history
in its past. -/
theorem fresh_new {p : P} {e : MaybeEvent S.EventType}
    (hnp : ¬ IsPromise (τ.base b) ((p, e, J.val) : World P S.EventType)) (l : S.Value) :
    Fresh τ b Q (append J p e).val l ((p, e, J.val) : World P S.EventType) := by
  intro r _ g hg _ hprom
  rcases mem_append.mp hg with rfl | hgJ
  · exact absurd hprom hnp
  · exact hgJ

/-- **Every step increases the measure.** -/
theorem rank_lt (hS : Setup τ b Q row rk H₀ ps ls vs) (hg : Good τ b Q row H₀ Vis ps vs J)
    {p : P} (hp : p ∈ ps) {a : Act S} (hen : Enabled τ b Q row ls J.val p a) :
    rank τ b Q H₀ ps ls vs J <
      rank τ b Q H₀ ps ls vs (append J p (MaybeEvent.some (a.ev τ b))) := by
  have hmem : (p, a) ∈ allowed ps b ls vs :=
    mem_allowed hp (mem_acts (enabled_within hS hg hen))
  have hsub := append_subset J p (MaybeEvent.some (a.ev τ b))
  have hP := count_mono (fun q => seenProm_mono (τ := τ) (b := b) (H₀ := H₀) (p := q) hsub) ps
  have hO := count_mono (fun pa => seenOnce_mono (τ := τ) (b := b) (pa := pa) hsub)
    (allowed ps b ls vs)
  have hSle := count_le_length (SeenSat τ b Q J.val) (allowed ps b ls vs)
  have hPm := Nat.mul_le_mul_right ((allowed ps b ls vs).length + 1) hP
  have hnewmem := append_mem J p (MaybeEvent.some (a.ev τ b))
  -- a step that is not a promise
  have other : (∀ y, a ≠ Act.promise y) →
      (count (SeenSat τ b Q J.val) (allowed ps b ls vs) <
          count (SeenSat τ b Q (append J p (MaybeEvent.some (a.ev τ b))).val)
            (allowed ps b ls vs) ∨
        count (SeenOnce τ b J.val) (allowed ps b ls vs) <
          count (SeenOnce τ b (append J p (MaybeEvent.some (a.ev τ b))).val)
            (allowed ps b ls vs)) →
      rank τ b Q H₀ ps ls vs J <
        rank τ b Q H₀ ps ls vs (append J p (MaybeEvent.some (a.ev τ b))) := by
    intro hne hstrict
    have hnp : ¬ IsPromise (τ.base b)
        ((p, MaybeEvent.some (a.ev τ b), J.val) : World P S.EventType) :=
      fun ⟨y, hy⟩ => hne y (Act.ev_inj hS.distinct (MaybeEvent.some.inj hy))
    have hSm := count_mono (fun pa => seenSat_step (Q := Q) (pa := pa) hnp)
      (allowed ps b ls vs)
    unfold rank
    omega
  have once : a.Once → ¬ Has J.val p (a.ev τ b) →
      rank τ b Q H₀ ps ls vs J <
        rank τ b Q H₀ ps ls vs (append J p (MaybeEvent.some (a.ev τ b))) := by
    intro ho hno
    refine other (fun y hy => ?_) (Or.inr (count_strict
      (fun pa => seenOnce_mono (τ := τ) (b := b) (pa := pa) hsub) hmem
      ⟨ho, _, hnewmem, rfl, rfl⟩ (fun h => hno h.2)))
    subst hy
    exact ho
  cases a with
  | echo x => exact once trivial (fun h => hen.2 ⟨x, h⟩)
  | dir i l x => exact once trivial hen.2.2.2.2.2
  | deliver l x => exact once trivial hen.2.2
  | rcv j l x =>
    refine other (fun y hy => Act.noConfusion hy) (Or.inl ?_)
    have hnp : ¬ IsPromise (τ.base b)
        ((p, MaybeEvent.some ((Act.rcv j l x).ev τ b), J.val) : World P S.EventType) :=
      fun ⟨y, hy⟩ => τ.rcv_ne_promise (MaybeEvent.some.inj hy)
    exact count_strict (fun pa => seenSat_step (Q := Q) (pa := pa) hnp) hmem
      ⟨_, hnewmem, rfl, rfl, fresh_new hnp l⟩ hen.2.2.2.2.2.2.2
  | promise x =>
    have hnot : ¬ SeenProm τ b H₀ J.val p := by
      rintro ⟨g, hgJ, hgnew, hgp, y, hgev⟩
      obtain ⟨hsy, hcy⟩ := hg.prom g hgJ hgnew y hgev
      have hyx : y = x := hg.uniq hS hp hsy hen.1
      subst hyx
      exact hen.2 (by rw [← hgp]; exact hcy)
    have hstrict := count_strict
      (fun q => seenProm_mono (τ := τ) (b := b) (H₀ := H₀) (p := q) hsub) hp
      ⟨_, hnewmem, hg.fresh hp _, rfl, x, rfl⟩ hnot
    have hmul := Nat.mul_le_mul_right ((allowed ps b ls vs).length + 1)
      (Nat.succ_le_of_lt hstrict)
    rw [Nat.succ_mul] at hmul
    have hO' := hO
    unfold rank
    omega

end Rank

/-! ## The completion -/

section Completion

variable {τ : Syms S} {b : Nat} {Q : S.Value → Set P}
  {row : PreHistory P S.EventType → S.Value → Prop} {rk : PreHistory P S.EventType → Nat}

/-- The visible part of the given history is a visible history of the kind
considered. -/
theorem good_init {H₀ : History P S.EventType} {ps : List P} {ls vs : List S.Value}
    (hS : Setup τ b Q row rk H₀ ps ls vs) (hR : Rules τ b Q row H₀)
    (Vis : Set (World P S.EventType))
    (hdown : ∀ t ∈ H₀.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hvis : ∀ t : World P S.EventType, t ∈ H₀.val → t.place ∈ ps → t ∈ Vis) :
    Good τ b Q row H₀ Vis ps vs (filterHist H₀ Vis hdown) := by
  have hin : ∀ t : World P S.EventType, t ∈ (unionHist H₀ (filterHist H₀ Vis hdown)).val →
      t ∈ H₀.val := fun t ht =>
    (mem_unionHist.mp ht).elim id (fun h => (mem_filterHist.mp h).1)
  refine ⟨rules_of_ok (fun t ht => hR.ok (hin t ht)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun t ht htp => mem_filterHist.mpr ⟨ht, hvis t ht htp⟩
  · exact fun t ht _ => (mem_filterHist.mp ht).2
  · exact fun t ht hn => absurd (mem_filterHist.mp ht).1 hn
  · exact fun p => ⟨fun h => seq_mono (fun t ht => mem_unionHist.mpr (Or.inl ht)) h,
      fun h => seq_mono hin h⟩
  · exact fun g hg hn => absurd (mem_filterHist.mp hg).1 hn
  · exact fun w hw => hS.vals w (mem_filterHist.mp hw).1

/-- A visible history in which no live participant owes anything. -/
theorem exists_saturated {H₀ : History P S.EventType} {ps : List P} {ls vs : List S.Value}
    (hS : Setup τ b Q row rk H₀ ps ls vs) (hR : Rules τ b Q row H₀)
    (Vis : Set (World P S.EventType))
    (hdown : ∀ t ∈ H₀.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hvis : ∀ t : World P S.EventType, t ∈ H₀.val → t.place ∈ ps → t ∈ Vis) :
    ∃ J : History P S.EventType, Good τ b Q row H₀ Vis ps vs J ∧
      ∀ p, p ∈ ps → ∀ a : Act S, ¬ Enabled τ b Q row ls J.val p a := by
  obtain ⟨J, hg, hmax⟩ := bounded_max (Good τ b Q row H₀ Vis ps vs) (rank τ b Q H₀ ps ls vs)
    ⟨_, good_init hS hR Vis hdown hvis⟩ _ (fun J _ => rank_le J)
  refine ⟨J, hg, fun p hp a hen => ?_⟩
  have h₁ := rank_lt hS hg hp hen
  have h₂ := hmax _ (hg.step hS hp hen)
  omega

/-- **Fair completion.** A history that satisfies the rules and the assumptions
on the environment extends to a fair history that satisfies the rules, the
assumptions and the obligations, for any list `ps` of live participants that are
sequential and any list `ls` of learners. Nobody else is exposed. The new tuples
are by live participants, are not proposals, a new echo has its proposal in its
past, and the new tuples see of the given history only tuples in `Vis`. -/
theorem completion (hd : Distinct τ) {H₀ : History P S.EventType}
    (hR : Rules τ b Q row H₀) (hC : EnvK b Q row rk H₀) (ps : List P)
    (hps : ∀ p, p ∈ ps → isSequential (Event := S.EventType) p H₀.val) (ls : List S.Value)
    (Vis : Set (World P S.EventType))
    (hdown : ∀ t ∈ H₀.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hvis : ∀ t : World P S.EventType, t ∈ H₀.val → t.place ∈ ps → t ∈ Vis) :
    ∃ H' : History P S.EventType, H₀.val ⊆ H'.val ∧ Rules τ b Q row H' ∧ EnvK b Q row rk H' ∧
      Fair H' (fun p => p ∈ ps) ∧
      Forward τ b Q row H' (fun p => p ∈ ps) (fun l => l ∈ ls) ∧
      (∀ p, isSequential (Event := S.EventType) p H'.val ↔
        isSequential (Event := S.EventType) p H₀.val) ∧
      ∀ w : World P S.EventType, w ∈ H'.val → w ∉ H₀.val → w.place ∈ ps ∧
        (∀ x, w.event ≠ MaybeEvent.some ((τ.base b).propose x)) ∧
        (∀ x, w.event = MaybeEvent.some ((τ.base b).echo x) →
          ∃ s : World P S.EventType, s ≪ w ∧
            s.event = MaybeEvent.some ((τ.base b).propose x)) ∧
        ∀ u : World P S.EventType, u ≪ w → u ∈ H₀.val → u ∈ Vis := by
  classical
  let vs : List S.Value := ls ++ H₀.val.toList.flatMap (fun w =>
    match w.event with
    | MaybeEvent.some E => E.args
    | MaybeEvent.none => [])
  have hS : Setup τ b Q row rk H₀ ps ls vs :=
    { distinct := hd, env := hC, live := hps,
      vals := fun w hw E hE x hx => List.mem_append_right _
        (List.mem_flatMap.mpr ⟨w, mem_toList.mpr hw, by rw [hE]; exact hx⟩),
      learners := fun l hl => List.mem_append_left _ hl }
  obtain ⟨J, hg, hsat⟩ := exists_saturated hS hR Vis hdown hvis
  have hJsub : J.val ⊆ (unionHist H₀ (layer J ps)).val :=
    fun t ht => mem_unionHist.mpr (Or.inr (subset_layer J ps t ht))
  have hseq : ∀ q, isSequential (Event := S.EventType) q (unionHist H₀ (layer J ps)).val ↔
      isSequential (Event := S.EventType) q H₀.val := fun q =>
    (union_layer_sequential_iff (fun t ht hp => hg.oldLive t ht hp)).trans (hg.seq q)
  -- a tuple of the extension is old, an observation, or in the visible history
  have split : ∀ t : World P S.EventType, t ∈ (unionHist H₀ (layer J ps)).val →
      t ∈ H₀.val ∨ (∃ p, p ∈ ps ∧ t = tick J p) ∨ t ∈ J.val := by
    intro t ht
    rcases mem_unionHist.mp ht with h | h
    · exact Or.inl h
    · rcases mem_layer.mp h with ⟨p, hp, rfl⟩ | h
      · exact Or.inr (Or.inl ⟨p, hp, rfl⟩)
      · exact Or.inr (Or.inr h)
  have tick_fresh : ∀ p, tick J p ∉ J.val := fun p h =>
    acc_asymm (t := tick J p) (u := tick J p) h h
  -- the last tuple of a live participant is its observation
  have terminal_tick : ∀ {t : World P S.EventType}, Terminal (unionHist H₀ (layer J ps)) t →
      t.place ∈ ps → ∃ p, p ∈ ps ∧ t = tick J p := by
    intro t ht htp
    rcases ht.2 (tick J t.place) (mem_unionHist.mpr (Or.inr (tick_mem htp))) rfl with h | h
    · exfalso
      apply tick_fresh t.place
      rcases split t ht.1 with h0 | ⟨q, _, rfl⟩ | hJ
      · exact hg.oldLive _ (H₀.time_subset h0 _ h) htp
      · exact h
      · exact J.time_subset hJ _ h
    · exact ⟨t.place, htp, h.symm⟩
  -- at the end, whoever has current promise `x` sees no other value supported
  have only : ∀ {p : P}, p ∈ ps → ∀ {x : S.Value}, Cur (τ.base b) J.val p x →
      ∀ y, Sup τ b Q row J.val y → y = x := by
    intro p hp x hcur y hy
    refine Classical.byContradiction fun hne => hsat p hp (Act.promise y) ⟨hy, fun hcy => ?_⟩
    exact hne (cur_unique hcy hcur)
  refine ⟨unionHist H₀ (layer J ps), fun t ht => mem_unionHist.mpr (Or.inl ht), ?_,
    hC.transfer hseq, ?_, ?_, hseq, ?_⟩
  · -- the rules
    apply rules_of_ok
    intro t ht
    rcases split t ht with h | ⟨p, _, rfl⟩ | h
    · exact hg.rules.ok (mem_unionHist.mpr (Or.inl h))
    · exact ok_null rfl
    · exact hg.rules.ok (mem_unionHist.mpr (Or.inr h))
  · -- fairness
    refine ⟨fun p hp => (hseq p).mpr (hps p hp), fun p hp => ?_, ?_⟩
    · refine ⟨tick J p, ⟨mem_unionHist.mpr (Or.inr (tick_mem hp)), fun u hu hup => ?_⟩, rfl⟩
      rcases split u hu with h0 | ⟨q, _, rfl⟩ | hJ
      · exact Or.inl (hg.oldLive u h0 (by rw [hup]; exact hp))
      · have hqp : q = p := hup
        exact Or.inr (by rw [hqp])
      · exact Or.inl hJ
    · intro t u ht htp hu hup hreal
      obtain ⟨p, _, rfl⟩ := terminal_tick ht htp
      rcases split u hu with h0 | ⟨q, _, rfl⟩ | hJ
      · exact hg.oldLive u h0 hup
      · obtain ⟨E, hE⟩ := hreal
        exact MaybeEvent.noConfusion hE
      · exact hJ
  · -- the obligations: what is owed at the end was owed in the visible history
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht htp x hprop
      obtain ⟨p, hp, rfl⟩ := terminal_tick ht htp
      refine Classical.byContradiction fun hno => hsat p hp (Act.echo x) ⟨hprop, ?_⟩
      exact fun ⟨y, hy⟩ => hno ⟨y, hy.mono hJsub⟩
    · intro t ht htp l x hl hpQ hq hnp
      obtain ⟨p, hp, rfl⟩ := terminal_tick ht htp
      exact Classical.byContradiction fun hno =>
        hsat p hp (Act.dir 0 l x) ⟨Nat.zero_le b, hl, hpQ, hq, hnp, fun h => hno (h.mono hJsub)⟩
    · intro t ht htp i l x hi hl hpQ hq hnp
      obtain ⟨p, hp, rfl⟩ := terminal_tick ht htp
      exact Classical.byContradiction fun hno =>
        hsat p hp (Act.dir (i + 1) l x) ⟨hi, hl, hpQ, hq, hnp, fun h => hno (h.mono hJsub)⟩
    · intro t ht htp x hsup _
      obtain ⟨p, hp, rfl⟩ := terminal_tick ht htp
      exact Classical.byContradiction fun hno => hsat p hp (Act.promise x) ⟨hsup, hno⟩
    · intro t ht htp l x hl hpQ hrow hall
      obtain ⟨p, hp, rfl⟩ := terminal_tick ht htp
      exact Classical.byContradiction fun hno =>
        hsat p hp (Act.rcv 0 l x) ⟨Nat.zero_le _, hl, hpQ, hrow, hall, trivial,
          only hp (hall p hpQ).2, hno⟩
    · intro t ht htp j l x hj hl hpQ hrow hall
      obtain ⟨p, hp, rfl⟩ := terminal_tick ht htp
      exact Classical.byContradiction fun hno =>
        hsat p hp (Act.rcv (j + 1) l x) ⟨Nat.succ_le_succ hj, hl, hpQ, hrow,
          fun r hr => ⟨(hall r hr).1, (hall r hr).2.1⟩, fun r hr => (hall r hr).2.2,
          only hp (hall p hpQ).2.1, hno⟩
    · intro t ht htp l x hl hdel
      obtain ⟨p, hp, rfl⟩ := terminal_tick ht htp
      exact Classical.byContradiction fun hno =>
        hsat p hp (Act.deliver l x) ⟨hl, hdel, fun h => hno (h.mono hJsub)⟩
  · -- the new tuples
    intro w hw hw0
    rcases split w hw with h0 | ⟨p, hp, rfl⟩ | hJ
    · exact absurd h0 hw0
    · exact ⟨hp, fun x h => MaybeEvent.noConfusion h, fun x h => MaybeEvent.noConfusion h,
        fun u hu hu0 => hg.oldVisible u hu hu0⟩
    · obtain ⟨hwp, hnprop, hecho⟩ := hg.newOnly w hJ hw0
      exact ⟨hwp, hnprop, hecho, fun u hu hu0 => hg.oldVisible u (J.time_subset hJ u hu) hu0⟩

/-! ## Liveness, end to end -/

/-- **Liveness 2, end to end.** If `a` has a certificate for `u`, `c` is
correlated with `a`, and the quorum of `c` is live, then the history extends,
by live participants only and without a new proposal, to one in which every
live participant has delivered `u` for `c`. -/
theorem completion_delivers (hd : Distinct τ) {H₀ : History P S.EventType}
    (hR : Rules τ b Q row H₀) (hC : EnvK b Q row rk H₀) (ps : List P)
    (hps : ∀ p, p ∈ ps → isSequential (Event := S.EventType) p H₀.val) (ls : List S.Value)
    {a c u : S.Value} (hcorr : a = c ∨ (row H₀.val a ∧ row H₀.val c))
    (ha : Delivered (τ.base b) Q H₀.val a u) (hc : c ∈ ls) (hlive : ∀ m, m ∈ Q c → m ∈ ps) :
    ∃ H' : History P S.EventType, H₀.val ⊆ H'.val ∧ Rules τ b Q row H' ∧ EnvK b Q row rk H' ∧
      (∀ p, isSequential (Event := S.EventType) p H'.val ↔
        isSequential (Event := S.EventType) p H₀.val) ∧
      (∀ w : World P S.EventType, w ∈ H'.val → w ∉ H₀.val → w.place ∈ ps ∧
        ∀ x, w.event ≠ MaybeEvent.some ((τ.base b).propose x)) ∧
      ∀ p, p ∈ ps → Has H'.val p ((τ.base b).deliver c u) := by
  obtain ⟨H', hsub, hR', hC', hF, hFw, hseq, hnew⟩ := completion hd hR hC ps hps ls
    (fun _ => True) (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial)
  refine ⟨H', hsub, hR', hC', hseq,
    fun w hw hw0 => ⟨(hnew w hw hw0).1, (hnew w hw hw0).2.1⟩, fun p hp => ?_⟩
  have hcorr' : a = c ∨ (row H'.val a ∧ row H'.val c) :=
    hcorr.imp id (fun h => ⟨hC.rowExp (fun q hq => (hseq q).mpr hq) h.1,
      hC.rowExp (fun q hq => (hseq q).mpr hq) h.2⟩)
  exact livenessTwo hR' hC' hF hFw hcorr' (ha.mono hsub) hc hlive hp

/-- **Liveness 1, end to end.** If every echo so far has its proposal in its
past, every proposal so far is for `x`, a live participant has seen one, and the
quorum of `l` is live, then the history extends, by live participants only and
without a new proposal, to one in which every live participant has delivered `x`
for `l`. -/
theorem completion_delivers_proposal (hd : Distinct τ) {H₀ : History P S.EventType}
    (hR : Rules τ b Q row H₀) (hC : EnvK b Q row rk H₀) (ps : List P)
    (hps : ∀ p, p ∈ ps → isSequential (Event := S.EventType) p H₀.val) (ls : List S.Value)
    {x : S.Value}
    (hecho : ∀ {t : World P S.EventType} {y : S.Value}, t ∈ H₀.val →
      t.event = MaybeEvent.some ((τ.base b).echo y) →
      ∃ s : World P S.EventType, s ≪ t ∧ s.event = MaybeEvent.some ((τ.base b).propose y))
    (huniq : ∀ {s : World P S.EventType} {y : S.Value}, s ∈ H₀.val →
      s.event = MaybeEvent.some ((τ.base b).propose y) → y = x)
    (hobs : ∃ e s : World P S.EventType, e ∈ H₀.val ∧ e.place ∈ ps ∧ s ≪ e ∧
      s.event = MaybeEvent.some ((τ.base b).propose x))
    {l : S.Value} (hl : l ∈ ls) (hlive : ∀ m, m ∈ Q l → m ∈ ps) :
    ∃ H' : History P S.EventType, H₀.val ⊆ H'.val ∧ Rules τ b Q row H' ∧ EnvK b Q row rk H' ∧
      (∀ p, isSequential (Event := S.EventType) p H'.val ↔
        isSequential (Event := S.EventType) p H₀.val) ∧
      (∀ w : World P S.EventType, w ∈ H'.val → w ∉ H₀.val → w.place ∈ ps ∧
        ∀ y, w.event ≠ MaybeEvent.some ((τ.base b).propose y)) ∧
      ∀ p, p ∈ ps → Has H'.val p ((τ.base b).deliver l x) := by
  obtain ⟨H', hsub, hR', hC', hF, hFw, hseq, hnew⟩ := completion hd hR hC ps hps ls
    (fun _ => True) (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial)
  refine ⟨H', hsub, hR', hC', hseq,
    fun w hw hw0 => ⟨(hnew w hw hw0).1, (hnew w hw hw0).2.1⟩, fun p hp => ?_⟩
  have hecho' : ∀ {t : World P S.EventType} {y : S.Value}, t ∈ H'.val →
      t.event = MaybeEvent.some ((τ.base b).echo y) →
      ∃ s : World P S.EventType, s ≪ t ∧ s.event = MaybeEvent.some ((τ.base b).propose y) := by
    intro t y ht hev
    exact Classical.byCases (fun h0 : t ∈ H₀.val => hecho h0 hev)
      (fun hn => (hnew t ht hn).2.2.1 y hev)
  have huniq' : ∀ {s : World P S.EventType} {y : S.Value}, s ∈ H'.val →
      s.event = MaybeEvent.some ((τ.base b).propose y) → y = x := by
    intro s y hs hev
    exact Classical.byCases (fun h0 : s ∈ H₀.val => huniq h0 hev)
      (fun hn => absurd hev ((hnew s hs hn).2.1 y))
  obtain ⟨e, s, he, hep, hs, hsev⟩ := hobs
  exact livenessOne hR' hC' @hecho' hF hFw @huniq' ⟨e, s, hsub _ he, hep, hs, hsev⟩
    hl hlive hp

end Completion

end ModalDistribution.LowerBound.BRK
