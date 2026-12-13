import ModalDistribution.LowerBound.BallotRecovery.BallotRecoveryQuorums

/-!
# Ballot recovery for learners with several quorums: obligations and liveness

The obligations of `BallotRecoveryFreeLiveness.lean`, for the rules of
`BallotRecoveryQuorums.lean`. At its last tuple a live participant has echoed,
has cast the direct vote for every learner an echo quorum of which it sees, has
the one supported value as current promise, and, **for every quorum a recovery
vote is in order for**, has cast that vote with every promise of the quorum in
view in its past. For the decisive vote this asks for a vote that is itself in
order for that quorum: a participant casts the vote again when a further quorum
becomes ready.

Fairness is `BR.Fair`, unchanged.

Liveness is stated for a learner with *some* live quorum. A certificate for a
learner in the common row is carried to the live quorum of a correlated learner
by the recovery path, also when the two learners are the same. For a learner
outside the row the certificate restricts to its least quorum, which is part of
every live quorum.
-/

namespace ModalDistribution.LowerBound.BRM

open ModalDistribution.LowerBound.BR
  (Symbols Has IsPromise Cur Shows time_sub mem_of_acc acc_trans time_sub_of_acc acc_asymm
    seq_mono trichotomy Terminal IsReal Fair cur_transfer)
open ModalDistribution.LowerBound.BRF (prelim prelim_ne_promise IsRecovery DeadD)
open scoped PreHistory

set_option autoImplicit false

variable {S : Signature} {P : Type}

section Defs

variable (σ : Symbols S) (ρ : S.EventSymb) (Qs : S.Value → Set (Set P))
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
    l ∈ Λ → EchoQ σ Qs t.time l x →
    (¬ ∃ y, y ≠ x ∧ Has t.time t.place (σ.promise y)) → Has H.val t.place (σ.direct l x)
  /-- Have as current promise the one supported value. -/
  promise! : ∀ {t : World P S.EventType}, Terminal H t → t.place ∈ Live → ∀ {x : S.Value},
    Sup σ ρ Qs row t.time x → (∀ y, Sup σ ρ Qs row t.time y → y = x) → Cur σ t.time t.place x
  /-- Cast `S₁(l, x)` on the promises in view, for every quorum it is in order
  for. -/
  prelim! : ∀ {t : World P S.EventType}, Terminal H t → t.place ∈ Live →
    ∀ {l x : S.Value} {O : Set P}, l ∈ Λ → RecOK σ Qs row O t l x →
    ∃ e : World P S.EventType, e ≪ t ∧ e.place = t.place ∧
      e.event = MaybeEvent.some (prelim ρ l x) ∧ Fresh σ O t.time e
  /-- Cast `S₂(l, x)` on the promises in view, in order for every quorum it is in
  order for now. -/
  decisive! : ∀ {t : World P S.EventType}, Terminal H t → t.place ∈ Live →
    ∀ {l x : S.Value} {O : Set P}, l ∈ Λ → DecOK σ ρ Qs row O t l x →
    ∃ e : World P S.EventType, e ≪ t ∧ e.place = t.place ∧
      e.event = MaybeEvent.some (σ.decisive l x) ∧ DecOK σ ρ Qs row O e l x ∧
      Fresh σ O t.time e
  /-- Deliver on a certificate. -/
  deliver! : ∀ {t : World P S.EventType}, Terminal H t → t.place ∈ Live → ∀ {l x : S.Value},
    l ∈ Λ → Delivered σ ρ Qs row t.time l x → Has H.val t.place (σ.deliver l x)

end Defs

section Liveness

variable {σ : Symbols S} {ρ : S.EventSymb} {Qs : S.Value → Set (Set P)}
  {row : PreHistory P S.EventType → S.Value → Prop} {H : History P S.EventType}

/-- A decisive vote that is in order for a quorum is in order for every smaller
quorum that contains the voter. -/
theorem DecOK.restrict {O O₀ : Set P} {t : World P S.EventType} {l x : S.Value}
    (h : DecOK σ ρ Qs row O t l x) (hO₀ : O₀ ∈ Qs l) (hsub : ∀ m, m ∈ O₀ → m ∈ O)
    (hp : t.place ∈ O₀) : DecOK σ ρ Qs row O₀ t l x := by
  obtain ⟨⟨_, _, hrow, hall⟩, hpre⟩ := h
  refine ⟨⟨hO₀, hp, hrow, fun r hr => hall r (hsub r hr)⟩, fun r hr => ?_⟩
  obtain ⟨s, hs, hsp, hsev, hfresh⟩ := hpre r (hsub r hr)
  exact ⟨s, hs, hsp, hsev, fun r' hr' g hg hgp hgP => hfresh r' (hsub r' hr') g hg hgp hgP⟩

/-- **A delivered value stays supported.** For a learner in the common row at
the end whose delivering quorum has a live member, the delivered value is
supported in the last view of every live participant. -/
theorem sup_of_delivered (hR : Rules σ ρ Qs row H) (hE : EnvM Qs row H) {Live : Set P}
    (hF : Fair H Live) {a u : S.Value} (hrow : row H.val a) {O : Set P} (hO : O ∈ Qs a)
    (ha : DQuorum σ H.val O a u ∨ ∃ e, TData σ ρ Qs row H.val O e a u)
    {m : P} (hma : m ∈ O) (hmL : m ∈ Live) {t : World P S.EventType} (ht : Terminal H t)
    (htL : t.place ∈ Live) : Sup σ ρ Qs row t.time u := by
  have hsub := time_sub ht.1
  have hrowt : row t.time a := hE.rowAnti hsub hrow
  rcases ha with hD | ⟨e, he⟩
  · obtain ⟨d, hdH, hdp, hdev⟩ := hD m hma
    have hdt : d ≪ t := hF.sees ht htL hdH (hdp ▸ hmL) ⟨_, hdev⟩
    refine ⟨a, Or.inl ⟨hrowt, ⟨m, seq_mono hsub (hF.seq m hmL), d, hdt, hdp, hdev⟩, ?_⟩⟩
    intro hdead
    obtain ⟨g, hg, _⟩ := stepD hR hE hO ht.1 hrowt hdt hdev hdead
    exact no_moverD hR hE hO hD hg
  · obtain ⟨hemH, hemp, hemev, _⟩ := he.mem m hma
    have hemt : e m ≪ t := hF.sees ht htL hemH (by rw [hemp]; exact hmL) ⟨_, hemev⟩
    refine ⟨a, Or.inr ⟨hrowt, e m, hemt, by rw [hemp]; exact seq_mono hsub (hF.seq m hmL),
      hemev, ?_⟩⟩
    intro hdead
    obtain ⟨g, hg, _⟩ := stepS hR hE hO he ht.1 hrowt hma hemt hdead
    exact no_moverT hR hE hO he hg

/-! ### Liveness 2 -/

/-- **Liveness 2 (Cascade Termination).** In a fair history that satisfies the
rules and the obligations: if a learner has a certificate for `u`, then every
live participant delivers `u` for every learner of `Λ` that is correlated with
it at the end and has a live quorum. -/
theorem livenessTwo (hR : Rules σ ρ Qs row H) (hE : EnvM Qs row H)
    {Live : Set P} {Λ : Set S.Value} (hF : Fair H Live) (hFw : Forward σ ρ Qs row H Live Λ)
    {a b u : S.Value} (hcorr : a = b ∨ (row H.val a ∧ row H.val b))
    (ha : Delivered σ ρ Qs row H.val a u) (hb : b ∈ Λ) {Ob : Set P} (hOb : Ob ∈ Qs b)
    (hlive : ∀ m, m ∈ Ob → m ∈ Live) {p : P} (hp : p ∈ Live) :
    Has H.val p (σ.deliver b u) := by
  obtain ⟨t, ht, htp⟩ := hF.terminal p hp
  have htL : t.place ∈ Live := htp ▸ hp
  refine htp ▸ hFw.deliver! ht htL hb ?_
  obtain ⟨Oa, hOa, hcert⟩ := ha
  -- either both learners are in the row at the end, or they are one learner outside it
  have hcases : (row H.val a ∧ row H.val b) ∨ (a = b ∧ ¬ row H.val a) := by
    rcases hcorr with rfl | h
    · exact Classical.byCases (p := row H.val a) (fun h => Or.inl ⟨h, h⟩)
        (fun h => Or.inr ⟨rfl, h⟩)
    · exact Or.inl h
  rcases hcases with ⟨hrowa, hrowb⟩ | ⟨rfl, hna⟩
  · -- the common member is live and holds a vote of the certificate
    obtain ⟨m, hma, hmb, _⟩ := hE.meet (Or.inr ⟨hrowa, hrowb⟩) Oa Ob hOa hOb
    have hmL := hlive m hmb
    -- so every live participant comes to promise `u`
    have hcur : ∀ {t' : World P S.EventType}, Terminal H t' → t'.place ∈ Live →
        Cur σ t'.time t'.place u := fun ht' ht'L =>
      hFw.promise! ht' ht'L (sup_of_delivered hR hE hF hrowa hOa hcert hma hmL ht' ht'L)
        (fun y hy => sup_unique hR hE ht'.1 hy
          (sup_of_delivered hR hE hF hrowa hOa hcert hma hmL ht' ht'L))
    have hcurAll : ∀ {t' : World P S.EventType}, Terminal H t' → t'.place ∈ Live →
        ∀ r, r ∈ Ob → isSequential (Event := S.EventType) r t'.time ∧ Cur σ t'.time r u := by
      intro t' ht' ht'L r hr
      obtain ⟨tr, htr, htrp⟩ := hF.terminal r (hlive r hr)
      exact ⟨seq_mono (time_sub ht'.1) (hF.seq r (hlive r hr)),
        cur_transfer hF (hlive r hr) htr htrp (htrp ▸ hcur htr (htrp ▸ hlive r hr)) ht' ht'L⟩
    have hrec : ∀ {t' : World P S.EventType}, Terminal H t' → t'.place ∈ Live →
        t'.place ∈ Ob → RecOK σ Qs row Ob t' b u := fun ht' ht'L ht'O =>
      ⟨hOb, ht'O, hE.rowAnti (time_sub ht'.1) hrowb, hcurAll ht' ht'L⟩
    -- every member of the live quorum casts a preliminary vote on those promises
    have hpre : ∀ r, r ∈ Ob → ∃ s : World P S.EventType, s ∈ H.val ∧ s.place = r ∧
        s.event = MaybeEvent.some (prelim ρ b u) ∧
        ∀ r', r' ∈ Ob → ∀ g : World P S.EventType, g ∈ H.val → g.place = r' →
          IsPromise σ g → g ≪ s := by
      intro r hr
      obtain ⟨tr, htr, htrp⟩ := hF.terminal r (hlive r hr)
      have htrL : tr.place ∈ Live := htrp ▸ hlive r hr
      obtain ⟨s, hs, hsp, hsev, hfresh⟩ := hFw.prelim! htr htrL hb (hrec htr htrL (htrp ▸ hr))
      refine ⟨s, mem_of_acc htr.1 hs, hsp.trans htrp, hsev, fun r' hr' g hgH hgp hgP => ?_⟩
      obtain ⟨z, hz⟩ := hgP
      exact hfresh r' hr' g (hF.sees htr htrL hgH (hgp ▸ hlive r' hr') ⟨_, hz⟩) hgp ⟨z, hz⟩
    -- and then a decisive vote that is in order for the live quorum
    have hvote : ∀ r : P, ∃ e : World P S.EventType, r ∈ Ob →
        e ∈ H.val ∧ e.place = r ∧ e.event = MaybeEvent.some (σ.decisive b u) ∧
        DecOK σ ρ Qs row Ob e b u ∧
        ∀ r', r' ∈ Ob → ∀ g : World P S.EventType, g ∈ H.val → g.place = r' →
          IsPromise σ g → g ≪ e := by
      intro r
      refine Classical.byCases (p := r ∈ Ob) (fun hr => ?_) (fun hr => ⟨t, fun h => absurd h hr⟩)
      obtain ⟨tr, htr, htrp⟩ := hF.terminal r (hlive r hr)
      have htrL : tr.place ∈ Live := htrp ▸ hlive r hr
      have hprem : DecOK σ ρ Qs row Ob tr b u := by
        refine ⟨hrec htr htrL (htrp ▸ hr), fun r' hr' => ?_⟩
        obtain ⟨s, hsH, hsp, hsev, hsfresh⟩ := hpre r' hr'
        exact ⟨s, hF.sees htr htrL hsH (by rw [hsp]; exact hlive r' hr') ⟨_, hsev⟩, hsp, hsev,
          fun r'' hr'' g hg hgp hgP => hsfresh r'' hr'' g (mem_of_acc htr.1 hg) hgp hgP⟩
      obtain ⟨e, he, hep, heev, hdec, hfresh⟩ := hFw.decisive! htr htrL hb hprem
      refine ⟨e, fun _ => ⟨mem_of_acc htr.1 he, hep.trans htrp, heev, hdec,
        fun r' hr' g hgH hgp hgP => ?_⟩⟩
      obtain ⟨z, hz⟩ := hgP
      exact hfresh r' hr' g (hF.sees htr htrL hgH (hgp ▸ hlive r' hr') ⟨_, hz⟩) hgp ⟨z, hz⟩
    refine ⟨Ob, hOb, Or.inr ⟨fun r => Classical.choose (hvote r),
      ⟨fun r hr => ?_, fun r r' r'' hr hr' hr'' g hgp hgP => ?_⟩⟩⟩
    · obtain ⟨heH, hep, heev, hdec, _⟩ := Classical.choose_spec (hvote r) hr
      exact ⟨hF.sees ht htL heH (by rw [hep]; exact hlive r hr) ⟨_, heev⟩, hep, heev, hdec⟩
    · obtain ⟨heH, _, _, _, hfresh⟩ := Classical.choose_spec (hvote r) hr
      obtain ⟨heH', _, _, _, hfresh'⟩ := Classical.choose_spec (hvote r') hr'
      exact ⟨fun h => hfresh' r'' hr'' g (mem_of_acc heH h) hgp hgP,
        fun h => hfresh r'' hr'' g (mem_of_acc heH' h) hgp hgP⟩
  · -- one learner outside the row: the certificate restricts to its least quorum
    obtain ⟨O₀, hO₀, hleast, _⟩ := hE.least a hna
    have hinA : ∀ m, m ∈ O₀ → m ∈ Oa := hleast Oa hOa
    have hL : ∀ m, m ∈ O₀ → m ∈ Live := fun m hm => hlive m (hleast Ob hOb m hm)
    refine ⟨O₀, hO₀, ?_⟩
    rcases hcert with hD | ⟨e, he⟩
    · refine Or.inl fun m hm => ?_
      obtain ⟨d, hdH, hdp, hdev⟩ := hD m (hinA m hm)
      exact ⟨d, hF.sees ht htL hdH (hdp ▸ hL m hm) ⟨_, hdev⟩, hdp, hdev⟩
    · refine Or.inr ⟨e, ⟨fun m hm => ?_, fun m m' r hm hm' hr =>
        he.same m m' r (hinA m hm) (hinA m' hm') (hinA r hr)⟩⟩
      obtain ⟨hemH, hemp, hemev, hdec⟩ := he.mem m (hinA m hm)
      exact ⟨hF.sees ht htL hemH (by rw [hemp]; exact hL m hm) ⟨_, hemev⟩, hemp, hemev,
        hdec.restrict hO₀ hinA (by rw [hemp]; exact hm)⟩

/-! ### Liveness 1 -/

/-- Every promise is for a proposed value. -/
theorem proposed_of_promise (hR : Rules σ ρ Qs row H) (hE : EnvM Qs row H)
    (hecho : ∀ {t : World P S.EventType} {x : S.Value}, t ∈ H.val →
      t.event = MaybeEvent.some (σ.echo x) →
      ∃ s : World P S.EventType, s ≪ t ∧ s.event = MaybeEvent.some (σ.propose x))
    {g : World P S.EventType} (hg : g ∈ H.val) {y : S.Value}
    (hgev : g.event = MaybeEvent.some (σ.promise y)) :
    ∃ s : World P S.EventType, s ∈ H.val ∧ s.event = MaybeEvent.some (σ.propose y) := by
  obtain ⟨d, l, hd, hdev, _⟩ :=
    direct_of_sup hR hE _ (Nat.lt_succ_self _) hg (hR.promise? hg hgev).1
  have hdH := mem_of_acc hg hd
  obtain ⟨⟨O, hO, hquorum⟩, _⟩ := hR.direct? hdH hdev
  obtain ⟨n, hn⟩ := hE.ne l O hO
  obtain ⟨ε, hε, _, hεev⟩ := hquorum n hn
  have hεH := mem_of_acc hdH hε
  obtain ⟨s, hs, hsev⟩ := hecho hεH hεev
  exact ⟨s, mem_of_acc hεH hs, hsev⟩

/-- **Liveness 1 (Happy Termination).** In a fair history that satisfies the
rules and the obligations: if only `x` is proposed and some live participant has
a tuple with the proposal in its past, then every live participant delivers `x`
for every learner of `Λ` that has a live quorum. -/
theorem livenessOne (hR : Rules σ ρ Qs row H) (hE : EnvM Qs row H)
    (hecho : ∀ {t : World P S.EventType} {x : S.Value}, t ∈ H.val →
      t.event = MaybeEvent.some (σ.echo x) →
      ∃ s : World P S.EventType, s ≪ t ∧ s.event = MaybeEvent.some (σ.propose x))
    {Live : Set P} {Λ : Set S.Value} (hF : Fair H Live) (hFw : Forward σ ρ Qs row H Live Λ)
    {x : S.Value}
    (huniq : ∀ {s : World P S.EventType} {y : S.Value}, s ∈ H.val →
      s.event = MaybeEvent.some (σ.propose y) → y = x)
    (hobs : ∃ e s : World P S.EventType, e ∈ H.val ∧ e.place ∈ Live ∧ s ≪ e ∧
      s.event = MaybeEvent.some (σ.propose x))
    {l : S.Value} (hl : l ∈ Λ) {O : Set P} (hO : O ∈ Qs l) (hlive : ∀ m, m ∈ O → m ∈ Live)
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
  -- so every live participant casts the direct vote, on the echoes of the live quorum
  have hdirect : ∀ m, m ∈ Live → Has H.val m (σ.direct l x) := by
    intro m hm
    obtain ⟨tm, htm, htmp⟩ := hF.terminal m hm
    have htmL : tm.place ∈ Live := htmp ▸ hm
    refine htmp ▸ hFw.direct! htm htmL hl ⟨O, hO, fun m' hm' => ?_⟩ ?_
    · obtain ⟨ε, hεH, hεp, hεev⟩ := hechoAll m' (hlive m' hm')
      exact ⟨ε, hF.sees htm htmL hεH (hεp ▸ hlive m' hm') ⟨_, hεev⟩, hεp, hεev⟩
    · rintro ⟨y, hy, g, hg, _, hgev⟩
      obtain ⟨s, hsH, hsev⟩ := proposed_of_promise hR hE hecho (mem_of_acc htm.1 hg) hgev
      exact hy (huniq hsH hsev)
  obtain ⟨t, ht, htp⟩ := hF.terminal p hp
  have htL : t.place ∈ Live := htp ▸ hp
  refine htp ▸ hFw.deliver! ht htL hl ⟨O, hO, Or.inl fun m hm => ?_⟩
  obtain ⟨d, hdH, hdp, hdev⟩ := hdirect m (hlive m hm)
  exact ⟨d, hF.sees ht htL hdH (hdp ▸ hlive m hm) ⟨_, hdev⟩, hdp, hdev⟩

end Liveness

end ModalDistribution.LowerBound.BRM
