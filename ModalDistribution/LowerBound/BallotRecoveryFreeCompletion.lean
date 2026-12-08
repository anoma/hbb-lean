import ModalDistribution.LowerBound.BallotRecoveryFreeLiveness
import ModalDistribution.LowerBound.BallotRecoveryCompletion

/-!
# Ballot recovery with exposures that change no row: fair completion

The construction of `BallotRecoveryCompletion.lean`, for the rules of
`BallotRecoveryFree.lean`: above the visible part of a history, live
participants take one owed action at a time, each new tuple seeing everything
visible so far, and then each makes one observation.

Two things differ.

* There are two recovery votes. Both can be repeated, and both are repeated only
  after a new promise by a member of the quorum; the measure counts those that
  are up to date.
* A recovery vote for another value kills direct votes. So in the extension a
  participant casts a recovery vote for `x` only while no other value is
  supported (`Enabled`). The rules do not ask for this, and at the end it costs
  nothing: a participant whose current promise is `x` while another value is
  supported still owes a promise.

With that, a supported value stays supported after every step (`sup_step`), so
the supported value never changes, every live participant makes at most one new
promise, and the extension stops.
-/

namespace ModalDistribution.LowerBound.BRF

open ModalDistribution.LowerBound.BR
  (Symbols Has IsPromise Cur Shows DeadT AliveT DQuorum TData TQuorum Delivered
    time_sub mem_of_acc acc_trans time_sub_of_acc acc_asymm seq_mono trichotomy
    Terminal IsReal Fair cur_step cur_new)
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

variable {σ : Symbols S} {ρ : S.EventSymb} {Q : S.Value → Set P}
  {row : PreHistory P S.EventType → S.Value → Prop}

/-- What the rules ask of one tuple. -/
structure Ok (σ : Symbols S) (ρ : S.EventSymb) (Q : S.Value → Set P)
    (row : PreHistory P S.EventType → S.Value → Prop) (t : World P S.EventType) : Prop where
  echoNE : ∀ {u : World P S.EventType} {x y : S.Value},
    t.event = MaybeEvent.some (σ.echo x) → u ≪ t → u.place = t.place →
    u.event = MaybeEvent.some (σ.echo y) → x = y
  direct? : ∀ {l x : S.Value}, t.event = MaybeEvent.some (σ.direct l x) →
    t.place ∈ Q l ∧ (∀ m, m ∈ Q l → Has t.time m (σ.echo x)) ∧
      ¬ ∃ y, y ≠ x ∧ Has t.time t.place (σ.promise y)
  promise? : ∀ {x : S.Value}, t.event = MaybeEvent.some (σ.promise x) →
    Sup σ ρ Q row t.time x ∧ (∀ y, Sup σ ρ Q row t.time y → y = x) ∧
      ¬ Cur σ t.time t.place x
  prelim? : ∀ {l x : S.Value}, t.event = MaybeEvent.some (prelim ρ l x) →
    t.place ∈ Q l ∧ row t.time l ∧
      ∀ r, r ∈ Q l → isSequential (Event := S.EventType) r t.time ∧ Cur σ t.time r x
  decisive? : ∀ {l x : S.Value}, t.event = MaybeEvent.some (σ.decisive l x) →
    t.place ∈ Q l ∧ row t.time l ∧
      ∀ r, r ∈ Q l → isSequential (Event := S.EventType) r t.time ∧ Cur σ t.time r x ∧
        ∃ s : World P S.EventType, s ≪ t ∧ s.place = r ∧
          s.event = MaybeEvent.some (prelim ρ l x) ∧ Fresh σ Q t.time l s
  deliver? : ∀ {l x : S.Value}, t.event = MaybeEvent.some (σ.deliver l x) →
    Delivered σ Q t.time l x

theorem Rules.ok {H : History P S.EventType} (hR : Rules σ ρ Q row H) {t : World P S.EventType}
    (ht : t ∈ H.val) : Ok σ ρ Q row t :=
  ⟨fun hev hu hup huev => hR.echoNE ht hev hu hup huev, fun hev => hR.direct? ht hev,
    fun hev => hR.promise? ht hev, fun hev => hR.prelim? ht hev, fun hev => hR.decisive? ht hev,
    fun hev => hR.deliver? ht hev⟩

theorem rules_of_ok {H : History P S.EventType}
    (h : ∀ t : World P S.EventType, t ∈ H.val → Ok σ ρ Q row t) : Rules σ ρ Q row H :=
  ⟨fun ht hev hu hup huev => (h _ ht).echoNE hev hu hup huev, fun ht hev => (h _ ht).direct? hev,
    fun ht hev => (h _ ht).promise? hev, fun ht hev => (h _ ht).prelim? hev,
    fun ht hev => (h _ ht).decisive? hev, fun ht hev => (h _ ht).deliver? hev⟩

/-- An observation satisfies the rules. -/
theorem ok_null {t : World P S.EventType} (h : t.event = MaybeEvent.none) : Ok σ ρ Q row t :=
  ⟨fun hev _ _ _ => MaybeEvent.noConfusion (h.symm.trans hev),
    fun hev => MaybeEvent.noConfusion (h.symm.trans hev),
    fun hev => MaybeEvent.noConfusion (h.symm.trans hev),
    fun hev => MaybeEvent.noConfusion (h.symm.trans hev),
    fun hev => MaybeEvent.noConfusion (h.symm.trans hev),
    fun hev => MaybeEvent.noConfusion (h.symm.trans hev)⟩

/-- The assumptions pass to a history with the same exposed participants. -/
theorem EnvF.transfer {H H' : History P S.EventType} (h : EnvF Q row H)
    (hs : ∀ p, isSequential (Event := S.EventType) p H'.val ↔
      isSequential (Event := S.EventType) p H.val) : EnvF Q row H' where
  self := fun a => by
    obtain ⟨n, hn, hsn⟩ := h.self a
    exact ⟨n, hn, (hs n).mpr hsn⟩
  meetS := fun hV ha hb => h.meetS (fun p hp => hV p ((hs p).mpr hp)) ha hb
  rowExp := h.rowExp
  two := by
    intro V hV
    rcases h.two (fun p hp => hV p ((hs p).mpr hp)) with h₁ | h₂
    · exact Or.inl fun l hl => h.rowExp (fun p hp => (hs p).mpr hp) (h₁ l hl)
    · exact Or.inr h₂

/-- The assumptions of `BallotRecoveryCompletion.lean`, with at most one exposed
participant, are a special case. -/
theorem EnvF.of_envC {H : History P S.EventType} (h : BR.EnvC Q row H) : EnvF Q row H where
  self := h.self
  meetS := h.meetS
  rowExp := h.rowExp
  two := by
    intro V hV
    refine Classical.byCases (p := Shows V) (fun hshows => Or.inl fun l hl => ?_)
      (fun hns => Or.inr fun V' l hl =>
        h.rowExp (fun p _ => Classical.byContradiction fun hn => hns ⟨p, hn⟩) hl)
    obtain ⟨z, hz⟩ := hshows
    have hzH : ¬ isSequential (Event := S.EventType) z H.val := fun hh => hz (hV z hh)
    refine h.rowExp (fun p hp => Classical.byContradiction fun hpH => ?_) hl
    exact hz (h.one p z hpH hzH ▸ hp)

/-- A participant has at most one current promise. -/
theorem cur_unique {V : PreHistory P S.EventType} {r : P} {x y : S.Value}
    (hx : Cur σ V r x) (hy : Cur σ V r y) : x = y := by
  obtain ⟨g, hg, hgp, hgev, hglast⟩ := hx
  obtain ⟨g', hg', hg'p, hg'ev, hg'last⟩ := hy
  rcases hglast g' hg' hg'p ⟨y, hg'ev⟩ with h | h
  · exact σ.promise_inj (MaybeEvent.some.inj ((h ▸ hgev).symm.trans hg'ev))
  · rcases hg'last g hg hgp ⟨x, hgev⟩ with h' | h'
    · exact σ.promise_inj (MaybeEvent.some.inj (hgev.symm.trans (h' ▸ hg'ev)))
    · exact (acc_asymm h h').elim

end Ok

/-! ## Actions -/

/-- The seven event symbols are distinct where arities do not already tell them
apart. -/
structure Distinct (σ : Symbols S) (ρ : S.EventSymb) : Prop where
  base : BR.Distinct σ
  prelim_direct : ρ ≠ σ.directSymb
  prelim_decisive : ρ ≠ σ.decisiveSymb
  prelim_deliver : ρ ≠ σ.deliverSymb

/-- What a participant can do in the extension. -/
inductive Act (S : Signature.{0, 0, 0}) where
  | echo (x : S.Value)
  | direct (l x : S.Value)
  | promise (x : S.Value)
  | prelim (l x : S.Value)
  | decisive (l x : S.Value)
  | deliver (l x : S.Value)

namespace Act

/-- The event of an action. -/
def ev (σ : Symbols S) (ρ : S.EventSymb) : Act S → S.EventType
  | .echo x => σ.echo x
  | .direct l x => σ.direct l x
  | .promise x => σ.promise x
  | .prelim l x => BRF.prelim ρ l x
  | .decisive l x => σ.decisive l x
  | .deliver l x => σ.deliver l x

theorem ev_inj {σ : Symbols S} {ρ : S.EventSymb} (hd : Distinct σ ρ) {a b : Act S}
    (h : a.ev σ ρ = b.ev σ ρ) : a = b := by
  have h₁ := hd.base.echo_promise
  have h₂ := hd.base.direct_decisive
  have h₃ := hd.base.direct_deliver
  have h₄ := hd.base.decisive_deliver
  have h₅ := hd.prelim_direct
  have h₆ := hd.prelim_decisive
  have h₇ := hd.prelim_deliver
  cases a <;> cases b <;>
    simp [ev, BRF.prelim, BR.Symbols.echo, BR.Symbols.direct, BR.Symbols.promise,
      BR.Symbols.decisive, BR.Symbols.deliver, h₁, h₂, h₃, h₄, h₅, h₆, h₇, Ne.symm h₁,
      Ne.symm h₂, Ne.symm h₃, Ne.symm h₄, Ne.symm h₅, Ne.symm h₆, Ne.symm h₇] at h ⊢ <;>
    exact h

theorem ev_ne_propose {σ : Symbols S} {ρ : S.EventSymb} (hd : Distinct σ ρ) {a : Act S}
    {x : S.Value} (h : a.ev σ ρ = σ.propose x) : False := by
  have h₁ := hd.base.propose_echo
  have h₂ := hd.base.propose_promise
  cases a <;>
    simp [ev, BRF.prelim, BR.Symbols.echo, BR.Symbols.direct, BR.Symbols.promise,
      BR.Symbols.decisive, BR.Symbols.deliver, BR.Symbols.propose, Ne.symm h₁, Ne.symm h₂] at h

/-- The action speaks of learners in `ls` and values in `vs`. -/
def Within (ls vs : List S.Value) : Act S → Prop
  | .echo x => x ∈ vs
  | .direct l x => l ∈ ls ∧ x ∈ vs
  | .promise x => x ∈ vs
  | .prelim l x => l ∈ ls ∧ x ∈ vs
  | .decisive l x => l ∈ ls ∧ x ∈ vs
  | .deliver l x => l ∈ ls ∧ x ∈ vs

/-- Actions made at most once by a participant. -/
def Once : Act S → Prop
  | .promise _ => False
  | .prelim _ _ => False
  | .decisive _ _ => False
  | _ => True

end Act

/-- The actions over given learners and values. -/
def acts (ls vs : List S.Value) : List (Act S) :=
  vs.flatMap (fun x => [Act.echo x, Act.promise x]) ++
    ls.flatMap (fun l => vs.flatMap (fun x =>
      [Act.direct l x, Act.prelim l x, Act.decisive l x, Act.deliver l x]))

theorem mem_acts {ls vs : List S.Value} {a : Act S} (h : a.Within ls vs) : a ∈ acts ls vs := by
  cases a with
  | echo x => exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨x, h, List.mem_cons_self⟩)
  | promise x =>
    exact List.mem_append_left _
      (List.mem_flatMap.mpr ⟨x, h, List.mem_cons_of_mem _ List.mem_cons_self⟩)
  | direct l x =>
    exact List.mem_append_right _
      (List.mem_flatMap.mpr ⟨l, h.1, List.mem_flatMap.mpr ⟨x, h.2, List.mem_cons_self⟩⟩)
  | prelim l x =>
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, h.1,
      List.mem_flatMap.mpr ⟨x, h.2, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩)
  | decisive l x =>
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, h.1, List.mem_flatMap.mpr
      ⟨x, h.2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩⟩)
  | deliver l x =>
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, h.1, List.mem_flatMap.mpr
      ⟨x, h.2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))⟩⟩)

theorem within_vals {σ : Symbols S} {ρ : S.EventSymb} {ls vs : List S.Value}
    (hl : ∀ l, l ∈ ls → l ∈ vs) {a : Act S} (h : a.Within ls vs) :
    ∀ x, x ∈ (a.ev σ ρ).args → x ∈ vs := by
  intro y hy
  cases a with
  | echo x =>
    have hy' : y ∈ [x] := hy
    rw [List.mem_singleton.mp hy']; exact h
  | promise x =>
    have hy' : y ∈ [x] := hy
    rw [List.mem_singleton.mp hy']; exact h
  | direct l x =>
    have hy' : y ∈ [l, x] := hy
    rcases List.mem_cons.mp hy' with rfl | hy''
    · exact hl _ h.1
    · rw [List.mem_singleton.mp hy'']; exact h.2
  | prelim l x =>
    have hy' : y ∈ [l, x] := hy
    rcases List.mem_cons.mp hy' with rfl | hy''
    · exact hl _ h.1
    · rw [List.mem_singleton.mp hy'']; exact h.2
  | decisive l x =>
    have hy' : y ∈ [l, x] := hy
    rcases List.mem_cons.mp hy' with rfl | hy''
    · exact hl _ h.1
    · rw [List.mem_singleton.mp hy'']; exact h.2
  | deliver l x =>
    have hy' : y ∈ [l, x] := hy
    rcases List.mem_cons.mp hy' with rfl | hy''
    · exact hl _ h.1
    · rw [List.mem_singleton.mp hy'']; exact h.2

/-- The actions of the participants in `ps`. -/
def allowed (ps : List P) (ls vs : List S.Value) : List (P × Act S) :=
  ps.flatMap (fun p => (acts ls vs).map (fun a => (p, a)))

theorem mem_allowed {ps : List P} {ls vs : List S.Value} {p : P} {a : Act S} (hp : p ∈ ps)
    (ha : a ∈ acts ls vs) : (p, a) ∈ allowed ps ls vs :=
  List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨a, ha, rfl⟩⟩

section Enabled

variable (σ : Symbols S) (ρ : S.EventSymb) (Q : S.Value → Set P)
  (row : PreHistory P S.EventType → S.Value → Prop)

/-- The action is owed by `p` in the visible history `J`, for the learners `ls`.
A recovery vote for `x` is cast only while no other value is supported. -/
def Enabled (ls : List S.Value) (J : PreHistory P S.EventType) (p : P) : Act S → Prop
  | .echo x => (∃ s : World P S.EventType, s ∈ J ∧ s.event = MaybeEvent.some (σ.propose x)) ∧
      ¬ ∃ y, Has J p (σ.echo y)
  | .direct l x => l ∈ ls ∧ p ∈ Q l ∧ (∀ m, m ∈ Q l → Has J m (σ.echo x)) ∧
      (¬ ∃ y, y ≠ x ∧ Has J p (σ.promise y)) ∧ ¬ Has J p (σ.direct l x)
  | .promise x => Sup σ ρ Q row J x ∧ ¬ Cur σ J p x
  | .prelim l x => l ∈ ls ∧ p ∈ Q l ∧ row J l ∧
      (∀ r, r ∈ Q l → isSequential (Event := S.EventType) r J ∧ Cur σ J r x) ∧
      (∀ y, Sup σ ρ Q row J y → y = x) ∧
      ¬ ∃ e : World P S.EventType, e ∈ J ∧ e.place = p ∧
        e.event = MaybeEvent.some (prelim ρ l x) ∧ Fresh σ Q J l e
  | .decisive l x => l ∈ ls ∧ p ∈ Q l ∧ row J l ∧
      (∀ r, r ∈ Q l → isSequential (Event := S.EventType) r J ∧ Cur σ J r x ∧
        ∃ s : World P S.EventType, s ∈ J ∧ s.place = r ∧
          s.event = MaybeEvent.some (prelim ρ l x) ∧ Fresh σ Q J l s) ∧
      (∀ y, Sup σ ρ Q row J y → y = x) ∧
      ¬ ∃ e : World P S.EventType, e ∈ J ∧ e.place = p ∧
        e.event = MaybeEvent.some (σ.decisive l x) ∧ Fresh σ Q J l e
  | .deliver l x => l ∈ ls ∧ Delivered σ Q J l x ∧ ¬ Has J p (σ.deliver l x)

variable {σ ρ Q row}

/-- An owed action, taken above the visible history, satisfies the rules. -/
theorem ok_act (hd : Distinct σ ρ) {ls : List S.Value} {J : PreHistory P S.EventType} {p : P}
    {a : Act S} (huniq : ∀ x y, Sup σ ρ Q row J x → Sup σ ρ Q row J y → x = y)
    (hen : Enabled σ ρ Q row ls J p a) :
    Ok σ ρ Q row ((p, MaybeEvent.some (a.ev σ ρ), J) : World P S.EventType) where
  echoNE := by
    intro u x y hev hu hup huev
    have ha : a = Act.echo x := Act.ev_inj hd (MaybeEvent.some.inj hev)
    subst ha
    exact absurd ⟨y, u, hu, hup, huev⟩ hen.2
  direct? := by
    intro l x hev
    have ha : a = Act.direct l x := Act.ev_inj hd (MaybeEvent.some.inj hev)
    subst ha
    exact ⟨hen.2.1, hen.2.2.1, hen.2.2.2.1⟩
  promise? := by
    intro x hev
    have ha : a = Act.promise x := Act.ev_inj hd (MaybeEvent.some.inj hev)
    subst ha
    exact ⟨hen.1, fun y hy => huniq y x hy hen.1, hen.2⟩
  prelim? := by
    intro l x hev
    have ha : a = Act.prelim l x := Act.ev_inj hd (MaybeEvent.some.inj hev)
    subst ha
    exact ⟨hen.2.1, hen.2.2.1, hen.2.2.2.1⟩
  decisive? := by
    intro l x hev
    have ha : a = Act.decisive l x := Act.ev_inj hd (MaybeEvent.some.inj hev)
    subst ha
    exact ⟨hen.2.1, hen.2.2.1, hen.2.2.2.1⟩
  deliver? := by
    intro l x hev
    have ha : a = Act.deliver l x := Act.ev_inj hd (MaybeEvent.some.inj hev)
    subst ha
    exact hen.2.1

end Enabled

/-! ## Visible histories -/

section Good

variable {σ : Symbols S} {ρ : S.EventSymb} {Q : S.Value → Set P}
  {row : PreHistory P S.EventType → S.Value → Prop}

/-- What is fixed during the extension: the given history `H₀`, the live
participants `ps`, the learners `ls`, and a list `vs` of the values that can
occur. -/
structure Setup (σ : Symbols S) (ρ : S.EventSymb) (Q : S.Value → Set P)
    (row : PreHistory P S.EventType → S.Value → Prop) (H₀ : History P S.EventType)
    (ps : List P) (ls vs : List S.Value) : Prop where
  distinct : Distinct σ ρ
  env : EnvF Q row H₀
  live : ∀ p, p ∈ ps → isSequential (Event := S.EventType) p H₀.val
  vals : ∀ w : World P S.EventType, w ∈ H₀.val → ∀ E : S.EventType,
    w.event = MaybeEvent.some E → ∀ x, x ∈ E.args → x ∈ vs
  learners : ∀ l, l ∈ ls → l ∈ vs

/-- The visible histories considered: the visible part of `H₀` together with
new tuples. The full history is `unionHist H₀ J`. -/
structure Good (σ : Symbols S) (ρ : S.EventSymb) (Q : S.Value → Set P)
    (row : PreHistory P S.EventType → S.Value → Prop) (H₀ : History P S.EventType)
    (Vis : Set (World P S.EventType)) (ps : List P) (vs : List S.Value)
    (J : History P S.EventType) : Prop where
  rules : Rules σ ρ Q row (unionHist H₀ J)
  /-- What live participants did is visible. -/
  oldLive : ∀ t : World P S.EventType, t ∈ H₀.val → t.place ∈ ps → t ∈ J.val
  oldVisible : ∀ t : World P S.EventType, t ∈ J.val → t ∈ H₀.val → t ∈ Vis
  /-- New tuples are by live participants, are not proposals, and a new echo has
  its proposal in view. -/
  newOnly : ∀ t : World P S.EventType, t ∈ J.val → t ∉ H₀.val → t.place ∈ ps ∧
    (∀ x, t.event ≠ MaybeEvent.some (σ.propose x)) ∧
    ∀ x, t.event = MaybeEvent.some (σ.echo x) →
      ∃ s : World P S.EventType, s ≪ t ∧ s.event = MaybeEvent.some (σ.propose x)
  seq : ∀ p, isSequential (Event := S.EventType) p (unionHist H₀ J).val ↔
    isSequential (Event := S.EventType) p H₀.val
  /-- The value of a new promise is still supported, and is still the current
  promise of its participant. -/
  prom : ∀ g : World P S.EventType, g ∈ J.val → g ∉ H₀.val → ∀ x,
    g.event = MaybeEvent.some (σ.promise x) → Sup σ ρ Q row J.val x ∧ Cur σ J.val g.place x
  vals : ∀ w : World P S.EventType, w ∈ J.val → ∀ E : S.EventType,
    w.event = MaybeEvent.some E → ∀ x, x ∈ E.args → x ∈ vs

variable {H₀ : History P S.EventType} {Vis : Set (World P S.EventType)} {ps : List P}
  {ls vs : List S.Value} {J : History P S.EventType}

/-- A new tuple is not in the given history. -/
theorem Good.fresh (hg : Good σ ρ Q row H₀ Vis ps vs J) {p : P} (hp : p ∈ ps)
    (e : MaybeEvent S.EventType) : ((p, e, J.val) : World P S.EventType) ∉ H₀.val := by
  intro h
  have hJ : ((p, e, J.val) : World P S.EventType) ∈ J.val := hg.oldLive _ h hp
  exact acc_asymm (t := (p, e, J.val)) (u := (p, e, J.val)) hJ hJ

theorem Good.seq_append (hg : Good σ ρ Q row H₀ Vis ps vs J) {p : P} (hp : p ∈ ps)
    (e : MaybeEvent S.EventType) (q : P) :
    isSequential (Event := S.EventType) q (unionHist H₀ (append J p e)).val ↔
      isSequential (Event := S.EventType) q H₀.val :=
  (union_append_sequential_iff (fun t ht htp => hg.oldLive t ht (by rw [htp]; exact hp))).trans
    (hg.seq q)

theorem Good.rules_append (hg : Good σ ρ Q row H₀ Vis ps vs J) {p : P}
    {e : MaybeEvent S.EventType} (hw : Ok σ ρ Q row ((p, e, J.val) : World P S.EventType)) :
    Rules σ ρ Q row (unionHist H₀ (append J p e)) := by
  apply rules_of_ok
  intro t ht
  rcases mem_unionHist.mp ht with h | h
  · exact hg.rules.ok (mem_unionHist.mpr (Or.inl h))
  · rcases mem_append.mp h with rfl | h
    · exact hw
    · exact hg.rules.ok (mem_unionHist.mpr (Or.inr h))

/-- At most one value is supported in a visible history. -/
theorem Good.uniq (hS : Setup σ ρ Q row H₀ ps ls vs) (hg : Good σ ρ Q row H₀ Vis ps vs J)
    {p : P} (hp : p ∈ ps) {x y : S.Value} (hx : Sup σ ρ Q row J.val x)
    (hy : Sup σ ρ Q row J.val y) : x = y := by
  have hC : EnvF Q row (unionHist H₀ (append J p MaybeEvent.none)) :=
    hS.env.transfer (hg.seq_append hp MaybeEvent.none)
  have hR : Rules σ ρ Q row (unionHist H₀ (append J p MaybeEvent.none)) :=
    hg.rules_append (ok_null rfl)
  exact sup_unique hR hC (t := (p, MaybeEvent.none, J.val))
    (mem_unionHist.mpr (Or.inr (append_mem J p MaybeEvent.none))) hx hy

/-- **A supported value stays supported after a step**, when the step is not a
recovery vote for another value. -/
theorem sup_step (hS : Setup σ ρ Q row H₀ ps ls vs) (hg : Good σ ρ Q row H₀ Vis ps vs J)
    {p : P} {e : MaybeEvent S.EventType}
    (hw : Ok σ ρ Q row ((p, e, J.val) : World P S.EventType))
    (hrec : ∀ c y, IsRecovery σ ρ ((p, e, J.val) : World P S.EventType) c y →
      ∀ x, Sup σ ρ Q row J.val x → x = y)
    {x : S.Value} (h : Sup σ ρ Q row J.val x) : Sup σ ρ Q row (append J p e).val x := by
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
    rintro ⟨c, y, hyx, hrowc, e', he', he's, hrec'⟩
    rcases mem_append.mp he' with rfl | he'J
    · exact hyx (hrec c y hrec' x h').symm
    · exact hnd ⟨c, y, hyx, hrowb hrowc, e', he'J, (hseq _).mp he's, hrec'⟩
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
      have hT := (hg.rules.ok (mem_unionHist.mpr (Or.inr hv))).decisive? hvev
      obtain ⟨g₀, hg₀, hg₀p, hg₀ev, hlast⟩ := (hT.2.2 p hr).2.1
      refine ⟨g₀, J.time_subset hv g₀ hg₀, hg₀p, hg₀ev, fun g' hg' hg'p hg'prom => ?_⟩
      have hin : g' ≪ v := Classical.byContradiction fun hno =>
        hnd ⟨hshow hsh, p, hr, (hseq p).mp hrs, g', hg', hg'p, hg'prom, hno⟩
      exact hlast g' hin hg'p hg'prom
    · exact hnd ⟨hshow hsh, r, hr, (hseq r).mp hrs, g, hgJ, hgp, hgprom, hng⟩

/-- An owed action speaks of the given learners and values. -/
theorem enabled_within (hS : Setup σ ρ Q row H₀ ps ls vs)
    (hg : Good σ ρ Q row H₀ Vis ps vs J) {p : P} {a : Act S}
    (hen : Enabled σ ρ Q row ls J.val p a) : a.Within ls vs := by
  cases a with
  | echo x =>
    obtain ⟨⟨s, hs, hsev⟩, _⟩ := hen
    exact hg.vals s hs _ hsev x List.mem_cons_self
  | direct l x =>
    obtain ⟨hl, hpQ, hq, _, _⟩ := hen
    obtain ⟨t, ht, _, htev⟩ := hq p hpQ
    exact ⟨hl, hg.vals t ht _ htev x List.mem_cons_self⟩
  | promise x =>
    obtain ⟨⟨l, ⟨_, ⟨q, _, t, ht, _, htev⟩, _⟩ | ⟨_, e, he, _, heev, _⟩⟩, _⟩ := hen
    · exact hg.vals t ht _ htev x (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hg.vals e he _ heev x (List.mem_cons_of_mem _ List.mem_cons_self)
  | prelim l x =>
    obtain ⟨hl, hpQ, _, hall, _, _⟩ := hen
    obtain ⟨g, hgJ, _, hgev, _⟩ := (hall p hpQ).2
    exact ⟨hl, hg.vals g hgJ _ hgev x List.mem_cons_self⟩
  | decisive l x =>
    obtain ⟨hl, hpQ, _, hall, _, _⟩ := hen
    obtain ⟨g, hgJ, _, hgev, _⟩ := (hall p hpQ).2.1
    exact ⟨hl, hg.vals g hgJ _ hgev x List.mem_cons_self⟩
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
theorem enabled_recovery (hS : Setup σ ρ Q row H₀ ps ls vs) {p : P} {a : Act S}
    (hen : Enabled σ ρ Q row ls J.val p a) (c y : S.Value)
    (hrec : IsRecovery σ ρ ((p, MaybeEvent.some (a.ev σ ρ), J.val) : World P S.EventType) c y)
    (x : S.Value) (hx : Sup σ ρ Q row J.val x) : x = y := by
  rcases hrec with h | h
  · have ha : a = Act.prelim c y := Act.ev_inj hS.distinct (MaybeEvent.some.inj h)
    subst ha
    exact hen.2.2.2.2.1 x hx
  · have ha : a = Act.decisive c y := Act.ev_inj hS.distinct (MaybeEvent.some.inj h)
    subst ha
    exact hen.2.2.2.2.1 x hx

/-- **A step.** An owed action by a live participant, taken above the visible
history, gives a visible history of the same kind. -/
theorem Good.step (hS : Setup σ ρ Q row H₀ ps ls vs) (hg : Good σ ρ Q row H₀ Vis ps vs J)
    {p : P} (hp : p ∈ ps) {a : Act S} (hen : Enabled σ ρ Q row ls J.val p a) :
    Good σ ρ Q row H₀ Vis ps vs (append J p (MaybeEvent.some (a.ev σ ρ))) := by
  have hw : Ok σ ρ Q row ((p, MaybeEvent.some (a.ev σ ρ), J.val) : World P S.EventType) :=
    ok_act hS.distinct (fun _ _ => hg.uniq hS hp) hen
  have hrec := enabled_recovery hS hen
  have hfresh := hg.fresh hp (MaybeEvent.some (a.ev σ ρ))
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
    · have hE' : a.ev σ ρ = E := MaybeEvent.some.inj hE
      subst hE'
      exact within_vals hS.learners (enabled_within hS hg hen) x hx
    · exact hg.vals w' hw' E hE x hx

end Good

/-! ## The measure -/

section Rank

variable {σ : Symbols S} {ρ : S.EventSymb} {Q : S.Value → Set P}
  {row : PreHistory P S.EventType → S.Value → Prop}

/-- `p` has made the action, for actions made once. -/
def SeenOnce (σ : Symbols S) (ρ : S.EventSymb) (J : PreHistory P S.EventType)
    (pa : P × Act S) : Prop :=
  pa.2.Once ∧ Has J pa.1 (pa.2.ev σ ρ)

/-- `p` has a recovery vote of that kind for `(l, x)` with every promise of the
quorum in its past. -/
def SeenSat (σ : Symbols S) (ρ : S.EventSymb) (Q : S.Value → Set P)
    (J : PreHistory P S.EventType) : P × Act S → Prop
  | (p, .prelim l x) => ∃ e : World P S.EventType, e ∈ J ∧ e.place = p ∧
      e.event = MaybeEvent.some (prelim ρ l x) ∧ Fresh σ Q J l e
  | (p, .decisive l x) => ∃ e : World P S.EventType, e ∈ J ∧ e.place = p ∧
      e.event = MaybeEvent.some (σ.decisive l x) ∧ Fresh σ Q J l e
  | _ => False

/-- `p` has made a new promise. -/
def SeenProm (σ : Symbols S) (H₀ : History P S.EventType) (J : PreHistory P S.EventType)
    (p : P) : Prop :=
  ∃ g : World P S.EventType, g ∈ J ∧ g ∉ H₀.val ∧ g.place = p ∧ IsPromise σ g

/-- New promises, weighted; recovery votes that are up to date; actions made
once. -/
noncomputable def rank (σ : Symbols S) (ρ : S.EventSymb) (Q : S.Value → Set P)
    (H₀ : History P S.EventType) (ps : List P) (ls vs : List S.Value)
    (J : History P S.EventType) : Nat :=
  count (SeenProm σ H₀ J.val) ps * ((allowed ps ls vs).length + 1) +
    count (SeenSat σ ρ Q J.val) (allowed ps ls vs) +
    count (SeenOnce σ ρ J.val) (allowed ps ls vs)

variable {H₀ : History P S.EventType} {Vis : Set (World P S.EventType)} {ps : List P}
  {ls vs : List S.Value} {J : History P S.EventType}

theorem rank_le (J : History P S.EventType) :
    rank σ ρ Q H₀ ps ls vs J ≤
      ps.length * ((allowed ps ls vs).length + 1) + (allowed ps ls vs).length +
        (allowed ps ls vs).length := by
  have h₁ := Nat.mul_le_mul_right ((allowed ps ls vs).length + 1)
    (count_le_length (SeenProm σ H₀ J.val) ps)
  have h₂ := count_le_length (SeenSat σ ρ Q J.val) (allowed ps ls vs)
  have h₃ := count_le_length (SeenOnce σ ρ J.val) (allowed ps ls vs)
  unfold rank
  omega

theorem seenProm_mono {V V' : PreHistory P S.EventType} (hsub : V ⊆ V') {p : P}
    (h : SeenProm σ H₀ V p) : SeenProm σ H₀ V' p := by
  obtain ⟨g, hg, hnew, hgp, hprom⟩ := h
  exact ⟨g, hsub _ hg, hnew, hgp, hprom⟩

theorem seenOnce_mono {V V' : PreHistory P S.EventType} (hsub : V ⊆ V') {pa : P × Act S}
    (h : SeenOnce σ ρ V pa) : SeenOnce σ ρ V' pa :=
  ⟨h.1, h.2.mono hsub⟩

/-- A tuple with every promise of the quorum in its past keeps that property
after a step that is not a promise. -/
theorem fresh_step {p : P} {e : MaybeEvent S.EventType}
    (hnp : ¬ IsPromise σ ((p, e, J.val) : World P S.EventType)) {l : S.Value}
    {v : World P S.EventType} (h : Fresh σ Q J.val l v) : Fresh σ Q (append J p e).val l v := by
  intro r hr g hg hgp hprom
  rcases mem_append.mp hg with rfl | hgJ
  · exact absurd hprom hnp
  · exact h r hr g hgJ hgp hprom

/-- A step that is not a promise leaves recovery votes up to date. -/
theorem seenSat_step {p : P} {e : MaybeEvent S.EventType}
    (hnp : ¬ IsPromise σ ((p, e, J.val) : World P S.EventType)) {pa : P × Act S}
    (h : SeenSat σ ρ Q J.val pa) : SeenSat σ ρ Q (append J p e).val pa := by
  rcases pa with ⟨q, b⟩
  cases b with
  | prelim l x =>
    obtain ⟨v, hv, hvp, hvev, hall⟩ := h
    exact ⟨v, append_subset J p e v hv, hvp, hvev, fresh_step hnp hall⟩
  | decisive l x =>
    obtain ⟨v, hv, hvp, hvev, hall⟩ := h
    exact ⟨v, append_subset J p e v hv, hvp, hvev, fresh_step hnp hall⟩
  | echo x => exact False.elim h
  | direct l x => exact False.elim h
  | promise x => exact False.elim h
  | deliver l x => exact False.elim h

/-- A new tuple that is not a promise has every promise of the visible history
in its past. -/
theorem fresh_new {p : P} {e : MaybeEvent S.EventType}
    (hnp : ¬ IsPromise σ ((p, e, J.val) : World P S.EventType)) (l : S.Value) :
    Fresh σ Q (append J p e).val l ((p, e, J.val) : World P S.EventType) := by
  intro r _ g hg _ hprom
  rcases mem_append.mp hg with rfl | hgJ
  · exact absurd hprom hnp
  · exact hgJ

/-- **Every step increases the measure.** -/
theorem rank_lt (hS : Setup σ ρ Q row H₀ ps ls vs) (hg : Good σ ρ Q row H₀ Vis ps vs J)
    {p : P} (hp : p ∈ ps) {a : Act S} (hen : Enabled σ ρ Q row ls J.val p a) :
    rank σ ρ Q H₀ ps ls vs J <
      rank σ ρ Q H₀ ps ls vs (append J p (MaybeEvent.some (a.ev σ ρ))) := by
  have hmem : (p, a) ∈ allowed ps ls vs := mem_allowed hp (mem_acts (enabled_within hS hg hen))
  have hsub := append_subset J p (MaybeEvent.some (a.ev σ ρ))
  have hP := count_mono (fun q => seenProm_mono (σ := σ) (H₀ := H₀) (p := q) hsub) ps
  have hO := count_mono (fun pa => seenOnce_mono (σ := σ) (ρ := ρ) (pa := pa) hsub)
    (allowed ps ls vs)
  have hSle := count_le_length (SeenSat σ ρ Q J.val) (allowed ps ls vs)
  have hPm := Nat.mul_le_mul_right ((allowed ps ls vs).length + 1) hP
  have hnewmem := append_mem J p (MaybeEvent.some (a.ev σ ρ))
  -- a step that is not a promise
  have other : (∀ y, a ≠ Act.promise y) →
      (count (SeenSat σ ρ Q J.val) (allowed ps ls vs) <
          count (SeenSat σ ρ Q (append J p (MaybeEvent.some (a.ev σ ρ))).val)
            (allowed ps ls vs) ∨
        count (SeenOnce σ ρ J.val) (allowed ps ls vs) <
          count (SeenOnce σ ρ (append J p (MaybeEvent.some (a.ev σ ρ))).val)
            (allowed ps ls vs)) →
      rank σ ρ Q H₀ ps ls vs J <
        rank σ ρ Q H₀ ps ls vs (append J p (MaybeEvent.some (a.ev σ ρ))) := by
    intro hne hstrict
    have hnp : ¬ IsPromise σ ((p, MaybeEvent.some (a.ev σ ρ), J.val) : World P S.EventType) :=
      fun ⟨y, hy⟩ => hne y (Act.ev_inj hS.distinct (MaybeEvent.some.inj hy))
    have hSm := count_mono (fun pa => seenSat_step (ρ := ρ) (Q := Q) (pa := pa) hnp)
      (allowed ps ls vs)
    unfold rank
    omega
  have once : a.Once → ¬ Has J.val p (a.ev σ ρ) →
      rank σ ρ Q H₀ ps ls vs J <
        rank σ ρ Q H₀ ps ls vs (append J p (MaybeEvent.some (a.ev σ ρ))) := by
    intro ho hno
    refine other (fun y hy => ?_) (Or.inr (count_strict
      (fun pa => seenOnce_mono (σ := σ) (ρ := ρ) (pa := pa) hsub) hmem
      ⟨ho, _, hnewmem, rfl, rfl⟩ (fun h => hno h.2)))
    subst hy
    exact ho
  cases a with
  | echo x => exact once trivial (fun h => hen.2 ⟨x, h⟩)
  | direct l x => exact once trivial hen.2.2.2.2
  | deliver l x => exact once trivial hen.2.2
  | prelim l x =>
    refine other (fun y hy => Act.noConfusion hy) (Or.inl ?_)
    have hnp : ¬ IsPromise σ
        ((p, MaybeEvent.some ((Act.prelim l x).ev σ ρ), J.val) : World P S.EventType) :=
      fun ⟨y, hy⟩ => prelim_ne_promise (MaybeEvent.some.inj hy)
    exact count_strict (fun pa => seenSat_step (ρ := ρ) (Q := Q) (pa := pa) hnp) hmem
      ⟨_, hnewmem, rfl, rfl, fresh_new hnp l⟩ hen.2.2.2.2.2
  | decisive l x =>
    refine other (fun y hy => Act.noConfusion hy) (Or.inl ?_)
    have hnp : ¬ IsPromise σ
        ((p, MaybeEvent.some ((Act.decisive l x).ev σ ρ), J.val) : World P S.EventType) :=
      fun ⟨y, hy⟩ => σ.decisive_ne_promise (MaybeEvent.some.inj hy)
    exact count_strict (fun pa => seenSat_step (ρ := ρ) (Q := Q) (pa := pa) hnp) hmem
      ⟨_, hnewmem, rfl, rfl, fresh_new hnp l⟩ hen.2.2.2.2.2
  | promise x =>
    have hnot : ¬ SeenProm σ H₀ J.val p := by
      rintro ⟨g, hgJ, hgnew, hgp, y, hgev⟩
      obtain ⟨hsy, hcy⟩ := hg.prom g hgJ hgnew y hgev
      have hyx : y = x := hg.uniq hS hp hsy hen.1
      subst hyx
      exact hen.2 (by rw [← hgp]; exact hcy)
    have hstrict := count_strict (fun q => seenProm_mono (σ := σ) (H₀ := H₀) (p := q) hsub) hp
      ⟨_, hnewmem, hg.fresh hp _, rfl, x, rfl⟩ hnot
    have hmul := Nat.mul_le_mul_right ((allowed ps ls vs).length + 1) (Nat.succ_le_of_lt hstrict)
    rw [Nat.succ_mul] at hmul
    have hO' := hO
    unfold rank
    omega

end Rank

/-! ## The completion -/

section Completion

variable {σ : Symbols S} {ρ : S.EventSymb} {Q : S.Value → Set P}
  {row : PreHistory P S.EventType → S.Value → Prop}

/-- The visible part of the given history is a visible history of the kind
considered. -/
theorem good_init {H₀ : History P S.EventType} {ps : List P} {ls vs : List S.Value}
    (hS : Setup σ ρ Q row H₀ ps ls vs) (hR : Rules σ ρ Q row H₀)
    (Vis : Set (World P S.EventType))
    (hdown : ∀ t ∈ H₀.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hvis : ∀ t : World P S.EventType, t ∈ H₀.val → t.place ∈ ps → t ∈ Vis) :
    Good σ ρ Q row H₀ Vis ps vs (filterHist H₀ Vis hdown) := by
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
    (hS : Setup σ ρ Q row H₀ ps ls vs) (hR : Rules σ ρ Q row H₀)
    (Vis : Set (World P S.EventType))
    (hdown : ∀ t ∈ H₀.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hvis : ∀ t : World P S.EventType, t ∈ H₀.val → t.place ∈ ps → t ∈ Vis) :
    ∃ J : History P S.EventType, Good σ ρ Q row H₀ Vis ps vs J ∧
      ∀ p, p ∈ ps → ∀ a : Act S, ¬ Enabled σ ρ Q row ls J.val p a := by
  obtain ⟨J, hg, hmax⟩ := bounded_max (Good σ ρ Q row H₀ Vis ps vs) (rank σ ρ Q H₀ ps ls vs)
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
theorem completion (hd : Distinct σ ρ) {H₀ : History P S.EventType}
    (hR : Rules σ ρ Q row H₀) (hC : EnvF Q row H₀) (ps : List P)
    (hps : ∀ p, p ∈ ps → isSequential (Event := S.EventType) p H₀.val) (ls : List S.Value)
    (Vis : Set (World P S.EventType))
    (hdown : ∀ t ∈ H₀.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hvis : ∀ t : World P S.EventType, t ∈ H₀.val → t.place ∈ ps → t ∈ Vis) :
    ∃ H' : History P S.EventType, H₀.val ⊆ H'.val ∧ Rules σ ρ Q row H' ∧ EnvF Q row H' ∧
      Fair H' (fun p => p ∈ ps) ∧
      Forward σ ρ Q row H' (fun p => p ∈ ps) (fun l => l ∈ ls) ∧
      (∀ p, isSequential (Event := S.EventType) p H'.val ↔
        isSequential (Event := S.EventType) p H₀.val) ∧
      ∀ w : World P S.EventType, w ∈ H'.val → w ∉ H₀.val → w.place ∈ ps ∧
        (∀ x, w.event ≠ MaybeEvent.some (σ.propose x)) ∧
        (∀ x, w.event = MaybeEvent.some (σ.echo x) →
          ∃ s : World P S.EventType, s ≪ w ∧ s.event = MaybeEvent.some (σ.propose x)) ∧
        ∀ u : World P S.EventType, u ≪ w → u ∈ H₀.val → u ∈ Vis := by
  classical
  let vs : List S.Value := ls ++ H₀.val.toList.flatMap (fun w =>
    match w.event with
    | MaybeEvent.some E => E.args
    | MaybeEvent.none => [])
  have hS : Setup σ ρ Q row H₀ ps ls vs :=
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
  have only : ∀ {p : P}, p ∈ ps → ∀ {x : S.Value}, Cur σ J.val p x →
      ∀ y, Sup σ ρ Q row J.val y → y = x := by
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
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht htp x hprop
      obtain ⟨p, hp, rfl⟩ := terminal_tick ht htp
      refine Classical.byContradiction fun hno => hsat p hp (Act.echo x) ⟨hprop, ?_⟩
      exact fun ⟨y, hy⟩ => hno ⟨y, hy.mono hJsub⟩
    · intro t ht htp l x hl hpQ hq hnp
      obtain ⟨p, hp, rfl⟩ := terminal_tick ht htp
      exact Classical.byContradiction fun hno =>
        hsat p hp (Act.direct l x) ⟨hl, hpQ, hq, hnp, fun h => hno (h.mono hJsub)⟩
    · intro t ht htp x hsup _
      obtain ⟨p, hp, rfl⟩ := terminal_tick ht htp
      exact Classical.byContradiction fun hno => hsat p hp (Act.promise x) ⟨hsup, hno⟩
    · intro t ht htp l x hl hpQ hrow hall
      obtain ⟨p, hp, rfl⟩ := terminal_tick ht htp
      exact Classical.byContradiction fun hno =>
        hsat p hp (Act.prelim l x) ⟨hl, hpQ, hrow, hall, only hp (hall p hpQ).2, hno⟩
    · intro t ht htp l x hl hpQ hrow hall
      obtain ⟨p, hp, rfl⟩ := terminal_tick ht htp
      exact Classical.byContradiction fun hno =>
        hsat p hp (Act.decisive l x) ⟨hl, hpQ, hrow, hall, only hp (hall p hpQ).2.1, hno⟩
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

/-- **Liveness 2, end to end.** If `a` has a certificate for `u`, `b` is
correlated with `a`, and the quorum of `b` is live, then the history extends,
by live participants only and without a new proposal, to one in which every
live participant has delivered `u` for `b`. -/
theorem completion_delivers (hd : Distinct σ ρ) {H₀ : History P S.EventType}
    (hR : Rules σ ρ Q row H₀) (hC : EnvF Q row H₀) (ps : List P)
    (hps : ∀ p, p ∈ ps → isSequential (Event := S.EventType) p H₀.val) (ls : List S.Value)
    {a b u : S.Value} (hcorr : a = b ∨ (row H₀.val a ∧ row H₀.val b))
    (ha : Delivered σ Q H₀.val a u) (hb : b ∈ ls) (hlive : ∀ m, m ∈ Q b → m ∈ ps) :
    ∃ H' : History P S.EventType, H₀.val ⊆ H'.val ∧ Rules σ ρ Q row H' ∧ EnvF Q row H' ∧
      (∀ p, isSequential (Event := S.EventType) p H'.val ↔
        isSequential (Event := S.EventType) p H₀.val) ∧
      (∀ w : World P S.EventType, w ∈ H'.val → w ∉ H₀.val → w.place ∈ ps ∧
        ∀ x, w.event ≠ MaybeEvent.some (σ.propose x)) ∧
      ∀ p, p ∈ ps → Has H'.val p (σ.deliver b u) := by
  obtain ⟨H', hsub, hR', hC', hF, hFw, hseq, hnew⟩ := completion hd hR hC ps hps ls
    (fun _ => True) (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial)
  refine ⟨H', hsub, hR', hC', hseq,
    fun w hw hw0 => ⟨(hnew w hw hw0).1, (hnew w hw hw0).2.1⟩, fun p hp => ?_⟩
  have hcorr' : a = b ∨ (row H'.val a ∧ row H'.val b) :=
    hcorr.imp id (fun h => ⟨hC.rowExp (fun q hq => (hseq q).mpr hq) h.1,
      hC.rowExp (fun q hq => (hseq q).mpr hq) h.2⟩)
  exact livenessTwo hR' hC' hF hFw hcorr' (ha.mono hsub) hb hlive hp

/-- **Liveness 1, end to end.** If every echo so far has its proposal in its
past, every proposal so far is for `x`, a live participant has seen one, and the
quorum of `l` is live, then the history extends, by live participants only and
without a new proposal, to one in which every live participant has delivered `x`
for `l`. -/
theorem completion_delivers_proposal (hd : Distinct σ ρ) {H₀ : History P S.EventType}
    (hR : Rules σ ρ Q row H₀) (hC : EnvF Q row H₀) (ps : List P)
    (hps : ∀ p, p ∈ ps → isSequential (Event := S.EventType) p H₀.val) (ls : List S.Value)
    {x : S.Value}
    (hecho : ∀ {t : World P S.EventType} {y : S.Value}, t ∈ H₀.val →
      t.event = MaybeEvent.some (σ.echo y) →
      ∃ s : World P S.EventType, s ≪ t ∧ s.event = MaybeEvent.some (σ.propose y))
    (huniq : ∀ {s : World P S.EventType} {y : S.Value}, s ∈ H₀.val →
      s.event = MaybeEvent.some (σ.propose y) → y = x)
    (hobs : ∃ e s : World P S.EventType, e ∈ H₀.val ∧ e.place ∈ ps ∧ s ≪ e ∧
      s.event = MaybeEvent.some (σ.propose x))
    {l : S.Value} (hl : l ∈ ls) (hlive : ∀ m, m ∈ Q l → m ∈ ps) :
    ∃ H' : History P S.EventType, H₀.val ⊆ H'.val ∧ Rules σ ρ Q row H' ∧ EnvF Q row H' ∧
      (∀ p, isSequential (Event := S.EventType) p H'.val ↔
        isSequential (Event := S.EventType) p H₀.val) ∧
      (∀ w : World P S.EventType, w ∈ H'.val → w ∉ H₀.val → w.place ∈ ps ∧
        ∀ y, w.event ≠ MaybeEvent.some (σ.propose y)) ∧
      ∀ p, p ∈ ps → Has H'.val p (σ.deliver l x) := by
  obtain ⟨H', hsub, hR', hC', hF, hFw, hseq, hnew⟩ := completion hd hR hC ps hps ls
    (fun _ => True) (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial)
  refine ⟨H', hsub, hR', hC', hseq,
    fun w hw hw0 => ⟨(hnew w hw hw0).1, (hnew w hw hw0).2.1⟩, fun p hp => ?_⟩
  have hecho' : ∀ {t : World P S.EventType} {y : S.Value}, t ∈ H'.val →
      t.event = MaybeEvent.some (σ.echo y) →
      ∃ s : World P S.EventType, s ≪ t ∧ s.event = MaybeEvent.some (σ.propose y) := by
    intro t y ht hev
    exact Classical.byCases (fun h0 : t ∈ H₀.val => hecho h0 hev)
      (fun hn => (hnew t ht hn).2.2.1 y hev)
  have huniq' : ∀ {s : World P S.EventType} {y : S.Value}, s ∈ H'.val →
      s.event = MaybeEvent.some (σ.propose y) → y = x := by
    intro s y hs hev
    exact Classical.byCases (fun h0 : s ∈ H₀.val => huniq h0 hev)
      (fun hn => absurd hev ((hnew s hs hn).2.1 y))
  obtain ⟨e, s, he, hep, hs, hsev⟩ := hobs
  exact livenessOne hR' hC' @hecho' hF hFw @huniq' ⟨e, s, hsub _ he, hep, hs, hsev⟩
    hl hlive hp

end Completion

end ModalDistribution.LowerBound.BRF
