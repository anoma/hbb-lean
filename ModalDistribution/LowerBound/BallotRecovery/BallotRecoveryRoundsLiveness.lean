import ModalDistribution.LowerBound.BallotRecovery.BallotRecoveryRounds

/-!
# Ballot recovery for `B` row changes: obligations and liveness

The obligations of `BallotRecoveryFreeLiveness.lean`, round by round: at its
last tuple a live participant has echoed; has cast, for the learners of `Λ`,
the direct vote of round `0` on an echo quorum and of round `i + 1 ≤ b` on round
`i` from the whole quorum; has the one supported value as current promise; and
has cast the recovery vote of round `0` on the current promises and of round
`j + 1 ≤ b + 1` on round `j`, each with every promise of the quorum in view in
its past.

Fairness is `BR.Fair`. The two liveness properties are proved as before; the
rounds are climbed by induction.
-/

namespace ModalDistribution.LowerBound.BRK

open ModalDistribution.LowerBound.BR
  (Symbols Has IsPromise Cur Shows DeadT AliveT DQuorum TData TQuorum Delivered MoverD MoverT
    time_sub mem_of_acc acc_trans time_sub_of_acc acc_asymm seq_mono trichotomy
    Terminal IsReal Fair cur_transfer delivered_at_terminal)
open scoped PreHistory

set_option autoImplicit false

variable {S : Signature} {P : Type}

section Defs

variable (τ : Syms S) (b : Nat) (Q : S.Value → Set P)
  (row : PreHistory P S.EventType → S.Value → Prop)

/-- What live participants are obliged to do, judged at their last tuple, for the
learners in `Λ`. -/
structure Forward (H : History P S.EventType) (Live : Set P) (Λ : Set S.Value) : Prop where
  /-- Echo, if a proposal is in view. -/
  echo! : ∀ {t : World P S.EventType}, Terminal H t → t.place ∈ Live → ∀ {x : S.Value},
    (∃ s : World P S.EventType, s ≪ t ∧ s.event = MaybeEvent.some ((τ.base b).propose x)) →
    ∃ y, Has H.val t.place ((τ.base b).echo y)
  /-- Cast the direct vote of round `0` on an echo quorum, unless another value has
  been promised. -/
  dir0! : ∀ {t : World P S.EventType}, Terminal H t → t.place ∈ Live → ∀ {l x : S.Value},
    l ∈ Λ → t.place ∈ Q l → (∀ m, m ∈ Q l → Has t.time m ((τ.base b).echo x)) →
    (¬ ∃ y, y ≠ x ∧ Has t.time t.place ((τ.base b).promise y)) →
    Has H.val t.place (τ.dir 0 l x)
  /-- Cast the direct vote of round `i + 1 ≤ b` on round `i` from the whole quorum,
  unless another value has been promised. -/
  dirS! : ∀ {t : World P S.EventType}, Terminal H t → t.place ∈ Live → ∀ {i : Nat}
    {l x : S.Value}, i < b → l ∈ Λ → t.place ∈ Q l → (∀ m, m ∈ Q l → Has t.time m (τ.dir i l x)) →
    (¬ ∃ y, y ≠ x ∧ Has t.time t.place ((τ.base b).promise y)) →
    Has H.val t.place (τ.dir (i + 1) l x)
  /-- Have as current promise the one supported value. -/
  promise! : ∀ {t : World P S.EventType}, Terminal H t → t.place ∈ Live → ∀ {x : S.Value},
    Sup τ b Q row t.time x → (∀ y, Sup τ b Q row t.time y → y = x) →
    Cur (τ.base b) t.time t.place x
  /-- Cast the recovery vote of round `0` on the promises in view, when the whole
  quorum has current promise `x`. -/
  rcv0! : ∀ {t : World P S.EventType}, Terminal H t → t.place ∈ Live → ∀ {l x : S.Value},
    l ∈ Λ → t.place ∈ Q l → row t.time l →
    (∀ r, r ∈ Q l → isSequential (Event := S.EventType) r t.time ∧ Cur (τ.base b) t.time r x) →
    ∃ e : World P S.EventType, e ≪ t ∧ e.place = t.place ∧
      e.event = MaybeEvent.some (τ.rcv 0 l x) ∧ Fresh τ b Q t.time l e
  /-- Cast the recovery vote of round `j + 1 ≤ b + 1` on the promises in view, when
  the whole quorum has such a vote of round `j`. -/
  rcvS! : ∀ {t : World P S.EventType}, Terminal H t → t.place ∈ Live → ∀ {j : Nat}
    {l x : S.Value}, j ≤ b → l ∈ Λ → t.place ∈ Q l → row t.time l →
    (∀ r, r ∈ Q l → isSequential (Event := S.EventType) r t.time ∧ Cur (τ.base b) t.time r x ∧
      ∃ s : World P S.EventType, s ≪ t ∧ s.place = r ∧
        s.event = MaybeEvent.some (τ.rcv j l x) ∧ Fresh τ b Q t.time l s) →
    ∃ e : World P S.EventType, e ≪ t ∧ e.place = t.place ∧
      e.event = MaybeEvent.some (τ.rcv (j + 1) l x) ∧ Fresh τ b Q t.time l e
  /-- Deliver on a certificate. -/
  deliver! : ∀ {t : World P S.EventType}, Terminal H t → t.place ∈ Live → ∀ {l x : S.Value},
    l ∈ Λ → Delivered (τ.base b) Q t.time l x → Has H.val t.place ((τ.base b).deliver l x)

end Defs

section Liveness

variable {τ : Syms S} {b : Nat} {Q : S.Value → Set P}
  {row : PreHistory P S.EventType → S.Value → Prop} {rk : PreHistory P S.EventType → Nat}
  {H : History P S.EventType}

/-- If a decisive direct vote for `(a, u)` is dead in a view where `a` is in the
row, somebody honest in the quorum of `a` promised another value there. -/
theorem moverD_of_dead (hR : Rules τ b Q row H) (hE : EnvK b Q row rk H) {a u : S.Value}
    {w : World P S.EventType} (hw : w ∈ H.val) (hrow : row w.time a)
    {d : World P S.EventType} (hd : d ≪ w) (hdev : d.event = MaybeEvent.some (τ.dir b a u))
    (hdead : DeadD τ row w.time u) :
    ∃ g, MoverD (τ.base b) Q row H a u g ∧ g ≪ w := by
  obtain ⟨c, y, hyu, hrowc, e, he, _, j, heev⟩ := hdead
  obtain ⟨s, hs, hsev⟩ := prelim_of_rcv hR j hw he heev
  have hpin : Pin τ b Q w.time a u b :=
    (pin_of_dir hR (mem_of_acc hw hd) hdev).mono (time_sub_of_acc hw hd)
  have hlvl : rk w.time = rk H.val ∨ rk w.time ≤ b := by
    have h1 := hE.rk_le hw
    have h2 := hE.rkBound
    exact Classical.byCases (fun h : rk w.time = rk H.val => Or.inl h)
      (fun h => Or.inr (by omega))
  exact stepD hR hE _ (Nat.lt_succ_self _) hw hs hsev hyu hrow hrowc hpin hlvl

/-- **A delivered value stays supported.** For a learner in the common row at
the end whose delivering quorum has a live member, the delivered value is
supported in the last view of every live participant. -/
theorem sup_of_delivered (hR : Rules τ b Q row H) (hE : EnvK b Q row rk H) {Live : Set P}
    (hF : Fair H Live) {a u : S.Value} (hrow : row H.val a)
    (ha : Delivered (τ.base b) Q H.val a u) {m : P} (hma : m ∈ Q a) (hmL : m ∈ Live)
    {t : World P S.EventType} (ht : Terminal H t) (htL : t.place ∈ Live) :
    Sup τ b Q row t.time u := by
  have hsub := time_sub ht.1
  have hrowt : row t.time a := hE.rowAnti hsub hrow
  rcases ha with hD | ⟨e, he⟩
  · obtain ⟨d, hdH, hdp, hdev⟩ := hD m hma
    have hdev' : d.event = MaybeEvent.some (τ.dir b a u) := hdev
    have hdt : d ≪ t := hF.sees ht htL hdH (hdp ▸ hmL) ⟨_, hdev⟩
    refine ⟨a, Or.inl ⟨hrowt, ⟨m, seq_mono hsub (hF.seq m hmL), d, hdt, hdp, hdev'⟩, ?_⟩⟩
    intro hdead
    obtain ⟨g, hg, _⟩ := moverD_of_dead hR hE ht.1 hrowt hdt hdev' hdead
    exact no_moverD hR hE hD hg
  · obtain ⟨hemH, hemp, hemev⟩ := he.mem m hma
    have hemt : e m ≪ t := hF.sees ht htL hemH (by rw [hemp]; exact hmL) ⟨_, hemev⟩
    refine ⟨a, Or.inr ⟨hrowt, e m, hemt, by rw [hemp]; exact seq_mono hsub (hF.seq m hmL),
      hemev, ?_⟩⟩
    intro hdead
    obtain ⟨g, hg, _⟩ := stepS hR hE he ht.1 hrowt hma hemt hdead
    exact no_moverT hR hE he hg

/-! ### Liveness 2 -/

/-- **Liveness 2 (Cascade Termination).** In a fair history that satisfies the
rules and the obligations: if a learner has a certificate for `u`, then every
live participant delivers `u` for every learner of `Λ` that is correlated with
it at the end and whose quorum is live. -/
theorem livenessTwo (hR : Rules τ b Q row H) (hE : EnvK b Q row rk H)
    {Live : Set P} {Λ : Set S.Value} (hF : Fair H Live) (hFw : Forward τ b Q row H Live Λ)
    {a c u : S.Value} (hcorr : a = c ∨ (row H.val a ∧ row H.val c))
    (ha : Delivered (τ.base b) Q H.val a u) (hc : c ∈ Λ) (hlive : ∀ m, m ∈ Q c → m ∈ Live)
    {p : P} (hp : p ∈ Live) : Has H.val p ((τ.base b).deliver c u) := by
  obtain ⟨t, ht, htp⟩ := hF.terminal p hp
  have htL : t.place ∈ Live := htp ▸ hp
  refine htp ▸ hFw.deliver! ht htL hc ?_
  rcases hcorr with rfl | ⟨hrowa, hrowc⟩
  · exact delivered_at_terminal hF ha hlive ht htL
  · -- the common member is live and holds a vote of the certificate
    obtain ⟨m, hma, hmc, _⟩ := hE.meet a c (Or.inr ⟨hrowa, hrowc⟩)
    have hmL := hlive m hmc
    -- so every live participant comes to promise `u`
    have hcur : ∀ {t' : World P S.EventType}, Terminal H t' → t'.place ∈ Live →
        Cur (τ.base b) t'.time t'.place u := fun ht' ht'L =>
      hFw.promise! ht' ht'L (sup_of_delivered hR hE hF hrowa ha hma hmL ht' ht'L)
        (fun y hy => sup_unique hR hE ht'.1 hy
          (sup_of_delivered hR hE hF hrowa ha hma hmL ht' ht'L))
    have hcurAll : ∀ {t' : World P S.EventType}, Terminal H t' → t'.place ∈ Live →
        ∀ r, r ∈ Q c → isSequential (Event := S.EventType) r t'.time ∧
          Cur (τ.base b) t'.time r u := by
      intro t' ht' ht'L r hr
      obtain ⟨tr, htr, htrp⟩ := hF.terminal r (hlive r hr)
      exact ⟨seq_mono (time_sub ht'.1) (hF.seq r (hlive r hr)),
        cur_transfer hF (hlive r hr) htr htrp (htrp ▸ hcur htr (htrp ▸ hlive r hr)) ht' ht'L⟩
    -- every member of the quorum of `c` casts recovery votes of every round on those promises
    have hrcv : ∀ j, j ≤ b + 1 → ∀ r, r ∈ Q c → ∃ s : World P S.EventType, s ∈ H.val ∧
        s.place = r ∧ s.event = MaybeEvent.some (τ.rcv j c u) ∧
        ∀ r', r' ∈ Q c → ∀ g : World P S.EventType, g ∈ H.val → g.place = r' →
          IsPromise (τ.base b) g → g ≪ s := by
      intro j
      induction j with
      | zero =>
        intro _ r hr
        obtain ⟨tr, htr, htrp⟩ := hF.terminal r (hlive r hr)
        have htrL : tr.place ∈ Live := htrp ▸ hlive r hr
        obtain ⟨s, hs, hsp, hsev, hfresh⟩ := hFw.rcv0! htr htrL hc (htrp ▸ hr)
          (hE.rowAnti (time_sub htr.1) hrowc) (hcurAll htr htrL)
        refine ⟨s, mem_of_acc htr.1 hs, hsp.trans htrp, hsev, fun r' hr' g hgH hgp hgP => ?_⟩
        obtain ⟨z, hz⟩ := hgP
        exact hfresh r' hr' g (hF.sees htr htrL hgH (hgp ▸ hlive r' hr') ⟨_, hz⟩) hgp ⟨z, hz⟩
      | succ j ih =>
        intro hj r hr
        obtain ⟨tr, htr, htrp⟩ := hF.terminal r (hlive r hr)
        have htrL : tr.place ∈ Live := htrp ▸ hlive r hr
        have hprem : ∀ r', r' ∈ Q c → isSequential (Event := S.EventType) r' tr.time ∧
            Cur (τ.base b) tr.time r' u ∧ ∃ s : World P S.EventType, s ≪ tr ∧ s.place = r' ∧
              s.event = MaybeEvent.some (τ.rcv j c u) ∧ Fresh τ b Q tr.time c s := by
          intro r' hr'
          obtain ⟨s, hsH, hsp, hsev, hsfresh⟩ := ih (by omega) r' hr'
          exact ⟨(hcurAll htr htrL r' hr').1, (hcurAll htr htrL r' hr').2, s,
            hF.sees htr htrL hsH (by rw [hsp]; exact hlive r' hr') ⟨_, hsev⟩, hsp, hsev,
            fun r'' hr'' g hg hgp hgP => hsfresh r'' hr'' g (mem_of_acc htr.1 hg) hgp hgP⟩
        obtain ⟨e, he, hep, heev, hfresh⟩ := hFw.rcvS! htr htrL (by omega) hc (htrp ▸ hr)
          (hE.rowAnti (time_sub htr.1) hrowc) hprem
        refine ⟨e, mem_of_acc htr.1 he, hep.trans htrp, heev, fun r' hr' g hgH hgp hgP => ?_⟩
        obtain ⟨z, hz⟩ := hgP
        exact hfresh r' hr' g (hF.sees htr htrL hgH (hgp ▸ hlive r' hr') ⟨_, hz⟩) hgp ⟨z, hz⟩
    -- the decisive round gives the certificate
    have hvote : ∀ r : P, ∃ e : World P S.EventType, r ∈ Q c →
        e ∈ H.val ∧ e.place = r ∧ e.event = MaybeEvent.some ((τ.base b).decisive c u) ∧
        ∀ r', r' ∈ Q c → ∀ g : World P S.EventType, g ∈ H.val → g.place = r' →
          IsPromise (τ.base b) g → g ≪ e := by
      intro r
      refine Classical.byCases (p := r ∈ Q c) (fun hr => ?_) (fun hr => ⟨t, fun h => absurd h hr⟩)
      obtain ⟨e, h⟩ := hrcv (b + 1) (Nat.le_refl _) r hr
      exact ⟨e, fun _ => h⟩
    refine Or.inr ⟨fun r => Classical.choose (hvote r),
      ⟨fun r hr => ?_, fun r r' r'' hr hr' hr'' g hgp hgP => ?_⟩⟩
    · obtain ⟨heH, hep, heev, _⟩ := Classical.choose_spec (hvote r) hr
      exact ⟨hF.sees ht htL heH (by rw [hep]; exact hlive r hr) ⟨_, heev⟩, hep, heev⟩
    · obtain ⟨heH, _, _, hfresh⟩ := Classical.choose_spec (hvote r) hr
      obtain ⟨heH', _, _, hfresh'⟩ := Classical.choose_spec (hvote r') hr'
      exact ⟨fun h => hfresh' r'' hr'' g (mem_of_acc heH h) hgp hgP,
        fun h => hfresh r'' hr'' g (mem_of_acc heH' h) hgp hgP⟩

/-! ### Liveness 1 -/

/-- Every promise is for a proposed value. -/
theorem proposed_of_promise (hR : Rules τ b Q row H) (hE : EnvK b Q row rk H)
    (hecho : ∀ {t : World P S.EventType} {x : S.Value}, t ∈ H.val →
      t.event = MaybeEvent.some ((τ.base b).echo x) →
      ∃ s : World P S.EventType, s ≪ t ∧ s.event = MaybeEvent.some ((τ.base b).propose x))
    {g : World P S.EventType} (hg : g ∈ H.val) {y : S.Value}
    (hgev : g.event = MaybeEvent.some ((τ.base b).promise y)) :
    ∃ s : World P S.EventType, s ∈ H.val ∧ s.event = MaybeEvent.some ((τ.base b).propose y) := by
  obtain ⟨d, l, hd, hdev, _⟩ :=
    direct_of_sup hR hE _ (Nat.lt_succ_self _) hg (hR.promise? hg hgev).1
  have hdH := mem_of_acc hg hd
  obtain ⟨hdQ, _⟩ := hR.dirNP hdH hdev
  obtain ⟨ε, hε, _, hεev⟩ := echo_of_dir hR b hdH hdev d.place hdQ
  have hεH := mem_of_acc hdH hε
  obtain ⟨s, hs, hsev⟩ := hecho hεH hεev
  exact ⟨s, mem_of_acc hεH hs, hsev⟩

/-- **Liveness 1 (Happy Termination).** In a fair history that satisfies the
rules and the obligations: if only `x` is proposed and some live participant has
a tuple with the proposal in its past, then every live participant delivers `x`
for every learner of `Λ` whose quorum is live. -/
theorem livenessOne (hR : Rules τ b Q row H) (hE : EnvK b Q row rk H)
    (hecho : ∀ {t : World P S.EventType} {x : S.Value}, t ∈ H.val →
      t.event = MaybeEvent.some ((τ.base b).echo x) →
      ∃ s : World P S.EventType, s ≪ t ∧ s.event = MaybeEvent.some ((τ.base b).propose x))
    {Live : Set P} {Λ : Set S.Value} (hF : Fair H Live) (hFw : Forward τ b Q row H Live Λ)
    {x : S.Value}
    (huniq : ∀ {s : World P S.EventType} {y : S.Value}, s ∈ H.val →
      s.event = MaybeEvent.some ((τ.base b).propose y) → y = x)
    (hobs : ∃ e s : World P S.EventType, e ∈ H.val ∧ e.place ∈ Live ∧ s ≪ e ∧
      s.event = MaybeEvent.some ((τ.base b).propose x))
    {l : S.Value} (hl : l ∈ Λ) (hlive : ∀ m, m ∈ Q l → m ∈ Live)
    {p : P} (hp : p ∈ Live) : Has H.val p ((τ.base b).deliver l x) := by
  -- a live participant that sees a proposal echoes `x`
  have hechoes : ∀ {t : World P S.EventType}, Terminal H t → t.place ∈ Live →
      (∃ s : World P S.EventType, s ≪ t ∧
        ∃ y, s.event = MaybeEvent.some ((τ.base b).propose y)) →
      Has H.val t.place ((τ.base b).echo x) := by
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
      ε.event = MaybeEvent.some ((τ.base b).echo x) := by
    intro q hq
    obtain ⟨tq, htq, htqp⟩ := hF.terminal q hq
    have hε₀t : ε₀ ≪ tq := hF.sees htq (htqp ▸ hq) hε₀H (hε₀p ▸ ht₀p ▸ he₀L) ⟨_, hε₀ev⟩
    exact htqp ▸ hechoes htq (htqp ▸ hq) ⟨s₁, acc_trans htq.1 hs₁ hε₀t, x, hs₁ev⟩
  -- nobody live has promised another value
  have hnoprom : ∀ {tm : World P S.EventType}, Terminal H tm →
      ¬ ∃ y, y ≠ x ∧ Has tm.time tm.place ((τ.base b).promise y) := by
    rintro tm htm ⟨y, hy, g, hg, _, hgev⟩
    obtain ⟨s, hsH, hsev⟩ := proposed_of_promise hR hE hecho (mem_of_acc htm.1 hg) hgev
    exact hy (huniq hsH hsev)
  -- so the quorum of `l` casts direct votes of every round, and everybody sees them
  have hdirect : ∀ i, i ≤ b → ∀ m, m ∈ Q l → Has H.val m (τ.dir i l x) := by
    intro i
    induction i with
    | zero =>
      intro _ m hm
      obtain ⟨tm, htm, htmp⟩ := hF.terminal m (hlive m hm)
      have htmL : tm.place ∈ Live := htmp ▸ hlive m hm
      refine htmp ▸ hFw.dir0! htm htmL hl (htmp ▸ hm) (fun m' hm' => ?_) (hnoprom htm)
      obtain ⟨ε, hεH, hεp, hεev⟩ := hechoAll m' (hlive m' hm')
      exact ⟨ε, hF.sees htm htmL hεH (hεp ▸ hlive m' hm') ⟨_, hεev⟩, hεp, hεev⟩
    | succ i ih =>
      intro hi m hm
      obtain ⟨tm, htm, htmp⟩ := hF.terminal m (hlive m hm)
      have htmL : tm.place ∈ Live := htmp ▸ hlive m hm
      refine htmp ▸ hFw.dirS! htm htmL (by omega) hl (htmp ▸ hm) (fun m' hm' => ?_) (hnoprom htm)
      obtain ⟨d, hdH, hdp, hdev⟩ := ih (by omega) m' hm'
      exact ⟨d, hF.sees htm htmL hdH (hdp ▸ hlive m' hm') ⟨_, hdev⟩, hdp, hdev⟩
  obtain ⟨t, ht, htp⟩ := hF.terminal p hp
  have htL : t.place ∈ Live := htp ▸ hp
  have hquorum : DQuorum (τ.base b) Q H.val l x := hdirect b (Nat.le_refl _)
  exact htp ▸ hFw.deliver! ht htL hl (delivered_at_terminal hF (Or.inl hquorum) hlive ht htL)

end Liveness

end ModalDistribution.LowerBound.BRK
