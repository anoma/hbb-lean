import ModalDistribution.LowerBound.HBB4Analysis.B0Analysis

/-! # At most two voted values on a fuse topology -/

namespace ModalDistribution.LowerBound.HBB4

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable {M : Model S P} {σ : ProtocolSignature S}

/-- Every vote descends from an echo certificate of the same value. Transfers
may change target and rank, but strictly decrease causal height. -/
theorem echo_certificate_origin (hb : BackwardRules M σ)
    {l v : S.Value} {n : Nat} (hv : Occurs M (σ.vote l v n)) :
    ∃ a, ⊨[M] σ.echoCertificate a v := by
  have liftCert : ∀ {w : World P S.EventType} {a : S.Value},
      w.time ⪯ M.history.val → (⟪w⟫ ⊨[M] σ.echoCertificate a v) →
      ⊨[M] σ.echoCertificate a v := by
    intro w a hw hc p
    obtain ⟨Q,hQ,hall⟩ := quorum_exists_iff.mp hc
    apply quorum_exists_iff.mpr
    refine ⟨Q,hQ,fun q hq => ?_⟩
    obtain ⟨t,ht,htp,he⟩ := hall q hq
    exact ⟨t,past_mem hw ht,htp,he⟩
  have go : ∀ k, ∀ w : World P S.EventType, worldDepth w = k →
      w.time ⪯ M.history.val → ∀ a m,
      (⟪w⟫ ⊨[M] σ.vote a v m) → ∃ b, ⊨[M] σ.echoCertificate b v := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro w hk hw a m hv
      cases m with
      | zero =>
        rcases hb.vote0? hw hv with hc | ⟨b,j,_,ho⟩
        · exact ⟨a,liftCert hw hc⟩
        · obtain ⟨t,ht,he⟩ := observedAt_iff.mpr ho
          exact ih _ (hk ▸ worldDepth_lt_of_accessible ht) t rfl
            (predecessor_possible hw ht) b j he
      | succ m =>
        obtain ⟨t,ht,he⟩ := quorum_witness (hb.voteN? hw hv)
        exact ih _ (hk ▸ worldDepth_lt_of_accessible ht) t rfl
          (predecessor_possible hw ht) a m he
  obtain ⟨w,hw,hv⟩ := hv
  exact go _ w rfl (M.time_le_of_mem hw) l n hv

/-- Three voted values on a fuse topology cannot be pairwise different. This
form makes no inhabited-value assumption and covers prefixes with no votes. -/
theorem three_vote_values (π : Params S P)
    (hb : BackwardRules M σ) (he : Env σ M)
    (hT : M.learner = π.T) (hκ : corrOf σ.toBase M = π.κ)
    {a b c v u z : S.Value} {n k j : Nat}
    (hv : Occurs M (σ.vote a v n)) (hu : Occurs M (σ.vote b u k))
    (hz : Occurs M (σ.vote c z j)) : v = u ∨ v = z ∨ u = z := by
  obtain ⟨hhub,i,hi,hfuse⟩ := π.envOKAt_of_envOK hT hκ he.1.correlationSeq
    (PreHistory.happensBeforeEq_refl _)
  have signer : ∀ {l w : S.Value}, (⊨[M] σ.echoCertificate l w) →
      ∀ p ∈ π.base l, ∃ e ∈ M.history.val,
        e.place = p ∧ (⟪e⟫ ⊨[M] σ.echo w) := by
    intro l w hc p hp
    obtain ⟨Q,hQ,hall⟩ := quorum_exists_iff.mp (hc p)
    rw [hT] at hQ
    exact hall p (hQ p hp)
  have same : ∀ {l m v u : S.Value} {p : P},
      isSequential (Event := S.EventType) p M.history.val →
      p ∈ π.base l → p ∈ π.base m →
      (⊨[M] σ.echoCertificate l v) → (⊨[M] σ.echoCertificate m u) → v = u := by
    intro l m v u p hs hl hm hv hu
    obtain ⟨e,he,hep,hev⟩ := signer hv p hl
    obtain ⟨f,hf,hfp,hfu⟩ := signer hu p hm
    rcases hs e f he hf hep hfp with hef | hfe | rfl
    · exact (hb.echoNE (M.time_le_of_mem hf) hfu
        ((Sat.past M f _).mpr ⟨e,hef,hep.trans hfp.symm,hev⟩)).symm
    · exact hb.echoNE (M.time_le_of_mem he) hev
        ((Sat.past M e _).mpr ⟨f,hfe,hfp.trans hep.symm,hfu⟩)
    · exact echo_value_eq hev hfu
  have main : ∀ {v u : S.Value}, (⊨[M] σ.echoCertificate (π.g 0) v) →
      (⊨[M] σ.echoCertificate (π.g 0) u) → v = u := by
    intro v u hv hu
    exact same hfuse (Or.inr ⟨i,hi,rfl,Or.inl rfl⟩)
      (Or.inr ⟨i,hi,rfl,Or.inl rfl⟩) hv hu
  have side : ∀ {l m v u : S.Value}, l ≠ π.g 0 → m ≠ π.g 0 →
      (⊨[M] σ.echoCertificate l v) → (⊨[M] σ.echoCertificate m u) → v = u := by
    intro l m v u hl hm hv hu
    exact same hhub (Or.inl ⟨hl,rfl⟩) (Or.inl ⟨hm,rfl⟩) hv hu
  obtain ⟨l,hl⟩ := echo_certificate_origin hb hv
  obtain ⟨m,hm⟩ := echo_certificate_origin hb hu
  obtain ⟨o,ho⟩ := echo_certificate_origin hb hz
  by_cases hl0 : l = π.g 0
  · subst l
    by_cases hm0 : m = π.g 0
    · subst m
      exact Or.inl (main hl hm)
    · by_cases ho0 : o = π.g 0
      · subst o
        exact Or.inr (Or.inl (main hl ho))
      · exact Or.inr (Or.inr (side hm0 ho0 hm ho))
  · by_cases hm0 : m = π.g 0
    · subst m
      by_cases ho0 : o = π.g 0
      · subst o
        exact Or.inr (Or.inr (main hm ho))
      · exact Or.inr (Or.inl (side hl0 ho0 hl ho))
    · exact Or.inl (side hl0 hm0 hl hm)

/-- info: 'ModalDistribution.LowerBound.HBB4.three_vote_values' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms three_vote_values

end ModalDistribution.LowerBound.HBB4
