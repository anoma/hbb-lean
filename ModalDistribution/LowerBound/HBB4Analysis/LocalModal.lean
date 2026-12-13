import ModalDistribution.LowerBound.HBB4Analysis.LocalCompletion

/-!
# The last-tuple obligations, stated with the existing modalities

`LocalFairness.lean` asks the voting obligations at a participant's last tuple.
This file states the same obligations without mentioning a last tuple, using
only `↕` (at some tuple of mine), `⇕` (at every tuple of mine) and `♢↓`.

`UoO(l, v)` is built from two kinds of atom: "I have seen `Vote_n(l', v')`" and
"`l' ⋈ l`". Along the tuples of one sequential participant the first only ever
becomes true and the second only ever becomes false. So the value of an atom at
the last tuple is `↕♢↓Vote_n(l', v')` for the first kind and `⇕(l' ⋈ l)` for the
second, and both can be asked at any tuple of the participant. `UoOEver` is
`UoO` with its atoms read this way:

  `∀ l'. ⇕(l' ⋈ l) ⇒ ∀ v' ≠ v. ∀ n. ↕♢↓Vote_n(l', v') ⇒
     ∃ l''. ⇕(l'' ⋈ l) ∧ ∃ m > n. ↕♢↓Vote_m(l'', v)`

The voting rules of `ModalForwardRules` are then

  `↕(live ∧ certificate) ⇒ UoOEver(l, v) ⇒ ↕Vote(l, v)`

and `modal_iff` proves that, in models of `ThyLive` and the environment rules,
they are equivalent to the last-tuple rules of `LocalFairness.lean`.
-/

namespace ModalDistribution.LowerBound.HBB4.Local

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable {M : Model S P} {σ : ThyHBB4C.ProtocolSignature S} {Λ : Set S.Value}

/-- `UoO(l, v)` over everything the participant ever sees: each observation is
read as `↕♢↓`, each correlation as `⇕`. It depends only on the participant. -/
def UoOEver (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S)
    (w : World P S.EventType) (l v : S.Value) : Prop :=
  ∀ b u n, (⟪w⟫ ⊨[M] ⇕ᶠ (σ.correlation b l)) → u ≠ v →
    (⟪w⟫ ⊨[M] ↕ᶠ (♢ᶠ↓[[]] (σ.vote b u n))) →
    ∃ c m, n < m ∧ (⟪w⟫ ⊨[M] ⇕ᶠ (σ.correlation c l)) ∧
      (⟪w⟫ ⊨[M] ↕ᶠ (♢ᶠ↓[[]] (σ.vote c v m)))

/-- The forward rules of `ThyHBB4C` with `UoO` replaced by `UoOEver` and taken
out of the scope of `↕`. No rule mentions a last tuple or the end of time. The
obligations to vote and to deliver are for the learners `l ∈ Λ`. -/
structure ModalForwardRules (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S)
    (Λ : Set S.Value) : Prop where
  /-- `Echo!`, unchanged. -/
  echo! : ∀ {w}, w.time ⪯ M.history.val → ∀ {v},
    (⟪w⟫ ⊨[M] ↕ᶠ (σ.live ∧ᶠ ♢ᶠ↓[[]] (σ.propose v))) →
    ∃ u, (⟪w⟫ ⊨[M] ↕ᶠ (σ.echo u))
  /-- `Vote0E!`: `↕(live ∧ □↓[l] Echo(v)) ⇒ UoOEver(l, v) ⇒ ↕Vote_0(l, v)`. -/
  vote0E! : ∀ {w}, w.time ⪯ M.history.val → ∀ {l v}, l ∈ Λ →
    (⟪w⟫ ⊨[M] ↕ᶠ (σ.live ∧ᶠ σ.echoCertificate l v)) → UoOEver M σ w l v →
    (⟪w⟫ ⊨[M] ↕ᶠ (σ.vote l v 0))
  /-- `Vote0V!`:
  `↕(live ∧ ♢↓ Vote_{D(l')}(l', v)) ⇒ UoOEver(l, v) ⇒ ⇕(l ⋈ l') ⇒ ↕Vote_0(l, v)`. -/
  vote0V! : ∀ {w}, w.time ⪯ M.history.val → ∀ {l s v}, l ∈ Λ →
    (⟪w⟫ ⊨[M] ↕ᶠ (σ.live ∧ᶠ ♢ᶠ↓[[]] (σ.vote s v (σ.depthBound s)))) →
    UoOEver M σ w l v → (⟪w⟫ ⊨[M] ⇕ᶠ (σ.correlation l s)) →
    (⟪w⟫ ⊨[M] ↕ᶠ (σ.vote l v 0))
  /-- `VoteN!`: for `n < D(l)`,
  `↕(live ∧ □↓[l] Vote_n(l, v)) ⇒ UoOEver(l, v) ⇒ ↕Vote_{n+1}(l, v)`. -/
  voteN! : ∀ {w}, w.time ⪯ M.history.val → ∀ {l v n}, l ∈ Λ → n < σ.depthBound l →
    (⟪w⟫ ⊨[M] ↕ᶠ (σ.live ∧ᶠ σ.voteCertificate l v n)) → UoOEver M σ w l v →
    (⟪w⟫ ⊨[M] ↕ᶠ (σ.vote l v (n + 1)))
  /-- `DeliverSlow!`, for `l ∈ Λ`. -/
  deliverSlow! : ∀ {w}, w.time ⪯ M.history.val → ∀ {l v}, l ∈ Λ →
    (⟪w⟫ ⊨[M] ↕ᶠ (σ.live ∧ᶠ σ.voteCertificate l v (σ.depthBound l))) →
    (⟪w⟫ ⊨[M] ↕ᶠ (σ.deliverSlow l v))
  /-- `DeliverFast!`, for `l ∈ Λ`. -/
  deliverFast! : ∀ {w}, w.time ⪯ M.history.val → ∀ {l v}, l ∈ Λ →
    (⟪w⟫ ⊨[M] ↕ᶠ (σ.live ∧ᶠ σ.seqEchoes v)) →
    (⟪w⟫ ⊨[M] ↕ᶠ (σ.deliverFast l v))

/-! ## The atoms at a last tuple -/

/-- "At every tuple of mine" is "at my last tuple", for a correlation. -/
theorem everytime_correlation_iff (he : EnvRules M σ) {t w : World P S.EventType}
    (ht : Terminal M t) (hw : w.place = t.place) {a b : S.Value} :
    (⟪w⟫ ⊨[M] ⇕ᶠ (σ.correlation a b)) ↔ Correlated M σ.correlationSymb t a b := by
  constructor
  · intro h
    exact (Sat.everytime M w _).mp h t ht.1 hw.symm
  · intro h
    apply (Sat.everytime M w _).mpr
    intro u hu hup
    rcases ht.2 u hu (hup.trans hw) with hlt | rfl
    · exact he.correlationPast (M.time_le_of_mem ht.1) h hlt (hup.trans hw)
    · exact h

/-- "At some tuple of mine I have seen it" is "at my last tuple I have seen it". -/
theorem sometime_observed_iff {t w : World P S.EventType}
    (ht : Terminal M t) (hw : w.place = t.place) {φ : Formula S} :
    (⟪w⟫ ⊨[M] ↕ᶠ (♢ᶠ↓[[]] φ)) ↔ ObservedAt M t φ := by
  constructor
  · intro h
    obtain ⟨u, hu, hup, hs⟩ := (Sat.sometime M w _).mp h
    exact observed_at_terminal ht.1 (ht.2 u hu (hup.trans hw)) (observedAt_iff.mpr hs)
  · intro h
    exact (Sat.sometime M w _).mpr ⟨t, ht.1, hw.symm, observedAt_iff.mp h⟩

/-- `UoOEver` is `UoO` at the last tuple. -/
theorem uooEver_iff (he : EnvRules M σ) {t w : World P S.EventType}
    (ht : Terminal M t) (hw : w.place = t.place) {l v : S.Value} :
    UoOEver M σ w l v ↔ UncontestedOrOutranked M σ t l v := by
  constructor
  · intro h b u n hb hne ho
    obtain ⟨c, m, hm, hc, hobs⟩ := h b u n ((everytime_correlation_iff he ht hw).mpr hb) hne
      ((sometime_observed_iff ht hw).mpr ho)
    exact ⟨c, m, hm, (everytime_correlation_iff he ht hw).mp hc,
      (sometime_observed_iff ht hw).mp hobs⟩
  · intro h b u n hb hne ho
    obtain ⟨c, m, hm, hc, hobs⟩ := h b u n ((everytime_correlation_iff he ht hw).mp hb) hne
      ((sometime_observed_iff ht hw).mp ho)
    exact ⟨c, m, hm, (everytime_correlation_iff he ht hw).mpr hc,
      (sometime_observed_iff ht hw).mpr hobs⟩

/-- A participant that is live at some tuple has a last tuple, at or after that
one, and is live there. -/
theorem terminal_of_sometime_live (hLive : M ⊨ᵀ ThyLive σ.liveSymb)
    {w : World P S.EventType} {φ : Formula S}
    (hs : ⟪w⟫ ⊨[M] ↕ᶠ (σ.live ∧ᶠ φ)) :
    ∃ t₀ t, (⟪t₀⟫ ⊨[M] φ) ∧ Terminal M t ∧ w.place = t.place ∧
      (t₀ ≪ t ∨ t₀ = t) ∧ (⟪t⟫ ⊨[M] σ.live) := by
  obtain ⟨t₀, ht₀, htp, hboth⟩ := (Sat.sometime M w _).mp hs
  obtain ⟨hl, hφ⟩ := (Sat.and M t₀ _ _).mp hboth
  have hEnd := Sat.iff_mp M t₀ (thyLive_liveAlways hLive (M.time_le_of_mem ht₀)) hl
  have hfinal : ⟪finalWorld M t₀.place⟫ ⊨[M] σ.live := (Sat.atEnd M t₀ _).mp hEnd
  obtain ⟨t, hterm, hp, hle⟩ := exists_terminal (sequential_of_live hLive hfinal) ht₀ rfl
  exact ⟨t₀, t, hφ, hterm, (hp.trans htp).symm, hle, live_at_event hLive hfinal hterm.1 hp⟩

/-- A certificate seen at a tuple is seen at every later one. -/
theorem certificate_at_terminal {t₀ t : World P S.EventType} (ht : t ∈ M.history.val)
    (hle : t₀ ≪ t ∨ t₀ = t) {a : S.Value} {φ : Formula S}
    (hc : ⟪t₀⟫ ⊨[M] □ᶠ↓[[a]] φ) : ⟪t⟫ ⊨[M] □ᶠ↓[[a]] φ := by
  rcases hle with hlt | rfl
  · exact quorum_lift (M.time_le_of_mem ht) hlt hc
  · exact hc

/-- `↕ψ` depends only on the participant. -/
theorem sometime_transfer {t w : World P S.EventType} (hw : w.place = t.place)
    {ψ : Formula S} (h : ⟪t⟫ ⊨[M] ↕ᶠ ψ) : ⟪w⟫ ⊨[M] ↕ᶠ ψ := by
  obtain ⟨e, he, hep, hv⟩ := (Sat.sometime M t _).mp h
  exact (Sat.sometime M w _).mpr ⟨e, he, hep.trans hw.symm, hv⟩

/-! ## Equivalence -/

/-- In models of `ThyLive` and the environment rules, the rules stated with `↕`,
`⇕` and `♢↓` alone are equivalent to the rules asked at the last tuple. -/
theorem modal_iff (hLive : M ⊨ᵀ ThyLive σ.liveSymb) (he : EnvRules M σ) :
    ModalForwardRules M σ Λ ↔ ForwardRules M σ Λ := by
  constructor
  · intro h
    exact
      { echo! := h.echo!
        vote0E! := by
          intro t ht l v hΛ hl hu hc
          exact h.vote0E! (M.time_le_of_mem ht.1) hΛ
            ((Sat.sometime M t _).mpr ⟨t, ht.1, rfl, Sat.and_intro M t hl hc⟩)
            ((uooEver_iff he ht rfl).mpr hu)
        vote0V! := by
          intro t ht l s v hΛ hl hu hcorr ho
          exact h.vote0V! (M.time_le_of_mem ht.1) hΛ
            ((Sat.sometime M t _).mpr ⟨t, ht.1, rfl, Sat.and_intro M t hl ho⟩)
            ((uooEver_iff he ht rfl).mpr hu)
            ((everytime_correlation_iff he ht rfl).mpr hcorr)
        voteN! := by
          intro t ht l v n hΛ hn hl hu hc
          exact h.voteN! (M.time_le_of_mem ht.1) hΛ hn
            ((Sat.sometime M t _).mpr ⟨t, ht.1, rfl, Sat.and_intro M t hl hc⟩)
            ((uooEver_iff he ht rfl).mpr hu)
        deliverSlow! := h.deliverSlow!
        deliverFast! := h.deliverFast! }
  · intro h
    exact
      { echo! := h.echo!
        vote0E! := by
          intro w _ l v hΛ hs hu
          obtain ⟨t₀, t, hc, hterm, hw, hle, hl⟩ := terminal_of_sometime_live hLive hs
          exact sometime_transfer hw (h.vote0E! hterm hΛ hl ((uooEver_iff he hterm hw).mp hu)
            (certificate_at_terminal hterm.1 hle hc))
        vote0V! := by
          intro w _ l s v hΛ hs hu hcorr
          obtain ⟨t₀, t, ho, hterm, hw, hle, hl⟩ := terminal_of_sometime_live hLive hs
          exact sometime_transfer hw (h.vote0V! hterm hΛ hl ((uooEver_iff he hterm hw).mp hu)
            ((everytime_correlation_iff he hterm hw).mp hcorr)
            (observedAt_iff.mp (observed_at_terminal hterm.1 hle (observedAt_iff.mpr ho))))
        voteN! := by
          intro w _ l v n hΛ hn hs hu
          obtain ⟨t₀, t, hc, hterm, hw, hle, hl⟩ := terminal_of_sometime_live hLive hs
          exact sometime_transfer hw (h.voteN! hterm hΛ hn hl ((uooEver_iff he hterm hw).mp hu)
            (certificate_at_terminal hterm.1 hle hc))
        deliverSlow! := h.deliverSlow!
        deliverFast! := h.deliverFast! }

/-- Every fair execution of `LocalFairness.lean` satisfies the modal rules; in
particular the fair completions built in `LocalCompletion.lean` do. -/
theorem modal_of_fair (he : Env σ M) (hf : Fair σ Λ M) : ModalForwardRules M σ Λ :=
  (modal_iff hf.1 he.1).mpr hf.2

/-- The modal rules, with `ThyLive` and the other rules, give `ProtocolRules`, so
`agreement`, `livenessOne` and `livenessTwo` apply to them. -/
theorem rules_of_modal (hb : BackwardRules M σ) (he : Env σ M)
    (hLive : M ⊨ᵀ ThyLive σ.liveSymb) (hf : ModalForwardRules M σ Λ) :
    ProtocolRules M σ Λ :=
  toRules hb he ⟨hLive, (modal_iff hLive he.1).mp hf⟩

end ModalDistribution.LowerBound.HBB4.Local
