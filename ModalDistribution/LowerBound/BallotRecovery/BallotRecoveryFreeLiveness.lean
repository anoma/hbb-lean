import ModalDistribution.LowerBound.BallotRecovery.BallotRecoveryFree

/-!
# Ballot recovery with exposures that change no row: obligations and liveness

The obligations of `BallotRecoveryLiveness.lean`, for the rules of
`BallotRecoveryFree.lean`: at its last tuple a live participant has echoed,
cast its direct votes, has the one supported value as current promise, and has
cast, for the learners of `Λ`, a preliminary vote and then a decisive vote that
have every promise of the quorum in view in their past.

Fairness is `BR.Fair`, unchanged: the last tuple of a live participant sees
every tuple of a live participant that carries an event.

The two liveness properties are proved as before. What changes is why a
delivered value stays supported (`sup_of_delivered`): the vote of a live member
of the delivering quorum can only be dead if somebody honest moved (`stepD`,
`stepS`), and nobody did (`no_moverD`, `no_moverT`).
-/

namespace ModalDistribution.LowerBound.BRF

open ModalDistribution.LowerBound.BR
  (Symbols Has IsPromise Cur Shows DeadT AliveT DQuorum TData TQuorum Delivered MoverD MoverT
    time_sub mem_of_acc acc_trans time_sub_of_acc acc_asymm seq_mono trichotomy
    Terminal IsReal Fair cur_transfer delivered_at_terminal)
open scoped PreHistory

set_option autoImplicit false

variable {S : Signature} {P : Type}

section Defs

variable (σ : Symbols S) (ρ : S.EventSymb) (Q : S.Value → Set P)
  (row : PreHistory P S.EventType → S.Value → Prop)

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
    Sup σ ρ Q row t.time x → (∀ y, Sup σ ρ Q row t.time y → y = x) → Cur σ t.time t.place x
  /-- Cast `S₁(l, x)` on the promises in view, when the whole quorum has current
  promise `x`. -/
  prelim! : ∀ {t : World P S.EventType}, Terminal H t → t.place ∈ Live → ∀ {l x : S.Value},
    l ∈ Λ → t.place ∈ Q l → row t.time l →
    (∀ r, r ∈ Q l → isSequential (Event := S.EventType) r t.time ∧ Cur σ t.time r x) →
    ∃ e : World P S.EventType, e ≪ t ∧ e.place = t.place ∧
      e.event = MaybeEvent.some (prelim ρ l x) ∧ Fresh σ Q t.time l e
  /-- Cast `S₂(l, x)` on the promises in view, when the whole quorum has such a
  preliminary vote. -/
  decisive! : ∀ {t : World P S.EventType}, Terminal H t → t.place ∈ Live → ∀ {l x : S.Value},
    l ∈ Λ → t.place ∈ Q l → row t.time l →
    (∀ r, r ∈ Q l → isSequential (Event := S.EventType) r t.time ∧ Cur σ t.time r x ∧
      ∃ s : World P S.EventType, s ≪ t ∧ s.place = r ∧
        s.event = MaybeEvent.some (prelim ρ l x) ∧ Fresh σ Q t.time l s) →
    ∃ e : World P S.EventType, e ≪ t ∧ e.place = t.place ∧
      e.event = MaybeEvent.some (σ.decisive l x) ∧ Fresh σ Q t.time l e
  /-- Deliver on a certificate. -/
  deliver! : ∀ {t : World P S.EventType}, Terminal H t → t.place ∈ Live → ∀ {l x : S.Value},
    l ∈ Λ → Delivered σ Q t.time l x → Has H.val t.place (σ.deliver l x)

end Defs

section Liveness

variable {σ : Symbols S} {ρ : S.EventSymb} {Q : S.Value → Set P}
  {row : PreHistory P S.EventType → S.Value → Prop} {H : History P S.EventType}

/-- **A delivered value stays supported.** For a learner in the common row at
the end whose delivering quorum has a live member, the delivered value is
supported in the last view of every live participant. -/
theorem sup_of_delivered (hR : Rules σ ρ Q row H) (hE : EnvF Q row H) {Live : Set P}
    (hF : Fair H Live) {a u : S.Value} (hrow : row H.val a) (ha : Delivered σ Q H.val a u)
    {m : P} (hma : m ∈ Q a) (hmL : m ∈ Live) {t : World P S.EventType} (ht : Terminal H t)
    (htL : t.place ∈ Live) : Sup σ ρ Q row t.time u := by
  have hsub := time_sub ht.1
  have hrowt : row t.time a := hE.rowAnti hsub hrow
  rcases ha with hD | ⟨e, he⟩
  · obtain ⟨d, hdH, hdp, hdev⟩ := hD m hma
    have hdt : d ≪ t := hF.sees ht htL hdH (hdp ▸ hmL) ⟨_, hdev⟩
    refine ⟨a, Or.inl ⟨hrowt, ⟨m, seq_mono hsub (hF.seq m hmL), d, hdt, hdp, hdev⟩, ?_⟩⟩
    intro hdead
    obtain ⟨g, hg, _⟩ := stepD hR hE ht.1 hrowt hdt hdev hdead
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
theorem livenessTwo (hR : Rules σ ρ Q row H) (hE : EnvF Q row H)
    {Live : Set P} {Λ : Set S.Value} (hF : Fair H Live) (hFw : Forward σ ρ Q row H Live Λ)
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
        (fun y hy => sup_unique hR hE ht'.1 hy
          (sup_of_delivered hR hE hF hrowa ha hma hmL ht' ht'L))
    have hcurAll : ∀ {t' : World P S.EventType}, Terminal H t' → t'.place ∈ Live →
        ∀ r, r ∈ Q b → isSequential (Event := S.EventType) r t'.time ∧ Cur σ t'.time r u := by
      intro t' ht' ht'L r hr
      obtain ⟨tr, htr, htrp⟩ := hF.terminal r (hlive r hr)
      exact ⟨seq_mono (time_sub ht'.1) (hF.seq r (hlive r hr)),
        cur_transfer hF (hlive r hr) htr htrp (htrp ▸ hcur htr (htrp ▸ hlive r hr)) ht' ht'L⟩
    -- every member of the quorum of `b` casts a preliminary vote on those promises
    have hpre : ∀ r, r ∈ Q b → ∃ s : World P S.EventType, s ∈ H.val ∧ s.place = r ∧
        s.event = MaybeEvent.some (prelim ρ b u) ∧
        ∀ r', r' ∈ Q b → ∀ g : World P S.EventType, g ∈ H.val → g.place = r' →
          IsPromise σ g → g ≪ s := by
      intro r hr
      obtain ⟨tr, htr, htrp⟩ := hF.terminal r (hlive r hr)
      have htrL : tr.place ∈ Live := htrp ▸ hlive r hr
      obtain ⟨s, hs, hsp, hsev, hfresh⟩ := hFw.prelim! htr htrL hb (htrp ▸ hr)
        (hE.rowAnti (time_sub htr.1) hrowb) (hcurAll htr htrL)
      refine ⟨s, mem_of_acc htr.1 hs, hsp.trans htrp, hsev, fun r' hr' g hgH hgp hgP => ?_⟩
      obtain ⟨z, hz⟩ := hgP
      exact hfresh r' hr' g (hF.sees htr htrL hgH (hgp ▸ hlive r' hr') ⟨_, hz⟩) hgp ⟨z, hz⟩
    -- and then a decisive vote
    have hvote : ∀ r : P, ∃ e : World P S.EventType, r ∈ Q b →
        e ∈ H.val ∧ e.place = r ∧ e.event = MaybeEvent.some (σ.decisive b u) ∧
        ∀ r', r' ∈ Q b → ∀ g : World P S.EventType, g ∈ H.val → g.place = r' →
          IsPromise σ g → g ≪ e := by
      intro r
      refine Classical.byCases (p := r ∈ Q b) (fun hr => ?_) (fun hr => ⟨t, fun h => absurd h hr⟩)
      obtain ⟨tr, htr, htrp⟩ := hF.terminal r (hlive r hr)
      have htrL : tr.place ∈ Live := htrp ▸ hlive r hr
      have hprem : ∀ r', r' ∈ Q b → isSequential (Event := S.EventType) r' tr.time ∧
          Cur σ tr.time r' u ∧ ∃ s : World P S.EventType, s ≪ tr ∧ s.place = r' ∧
            s.event = MaybeEvent.some (prelim ρ b u) ∧ Fresh σ Q tr.time b s := by
        intro r' hr'
        obtain ⟨s, hsH, hsp, hsev, hsfresh⟩ := hpre r' hr'
        exact ⟨(hcurAll htr htrL r' hr').1, (hcurAll htr htrL r' hr').2, s,
          hF.sees htr htrL hsH (by rw [hsp]; exact hlive r' hr') ⟨_, hsev⟩, hsp, hsev,
          fun r'' hr'' g hg hgp hgP => hsfresh r'' hr'' g (mem_of_acc htr.1 hg) hgp hgP⟩
      obtain ⟨e, he, hep, heev, hfresh⟩ := hFw.decisive! htr htrL hb (htrp ▸ hr)
        (hE.rowAnti (time_sub htr.1) hrowb) hprem
      refine ⟨e, fun _ => ⟨mem_of_acc htr.1 he, hep.trans htrp, heev,
        fun r' hr' g hgH hgp hgP => ?_⟩⟩
      obtain ⟨z, hz⟩ := hgP
      exact hfresh r' hr' g (hF.sees htr htrL hgH (hgp ▸ hlive r' hr') ⟨_, hz⟩) hgp ⟨z, hz⟩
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
theorem proposed_of_promise (hR : Rules σ ρ Q row H) (hE : EnvF Q row H)
    (hecho : ∀ {t : World P S.EventType} {x : S.Value}, t ∈ H.val →
      t.event = MaybeEvent.some (σ.echo x) →
      ∃ s : World P S.EventType, s ≪ t ∧ s.event = MaybeEvent.some (σ.propose x))
    {g : World P S.EventType} (hg : g ∈ H.val) {y : S.Value}
    (hgev : g.event = MaybeEvent.some (σ.promise y)) :
    ∃ s : World P S.EventType, s ∈ H.val ∧ s.event = MaybeEvent.some (σ.propose y) := by
  obtain ⟨d, l, hd, hdev, _⟩ :=
    direct_of_sup hR hE _ (Nat.lt_succ_self _) hg (hR.promise? hg hgev).1
  have hdH := mem_of_acc hg hd
  obtain ⟨hdQ, hquorum, _⟩ := hR.direct? hdH hdev
  obtain ⟨ε, hε, _, hεev⟩ := hquorum d.place hdQ
  have hεH := mem_of_acc hdH hε
  obtain ⟨s, hs, hsev⟩ := hecho hεH hεev
  exact ⟨s, mem_of_acc hεH hs, hsev⟩

/-- **Liveness 1 (Happy Termination).** In a fair history that satisfies the
rules and the obligations: if only `x` is proposed and some live participant has
a tuple with the proposal in its past, then every live participant delivers `x`
for every learner of `Λ` whose quorum is live. -/
theorem livenessOne (hR : Rules σ ρ Q row H) (hE : EnvF Q row H)
    (hecho : ∀ {t : World P S.EventType} {x : S.Value}, t ∈ H.val →
      t.event = MaybeEvent.some (σ.echo x) →
      ∃ s : World P S.EventType, s ≪ t ∧ s.event = MaybeEvent.some (σ.propose x))
    {Live : Set P} {Λ : Set S.Value} (hF : Fair H Live) (hFw : Forward σ ρ Q row H Live Λ)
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

end ModalDistribution.LowerBound.BRF
