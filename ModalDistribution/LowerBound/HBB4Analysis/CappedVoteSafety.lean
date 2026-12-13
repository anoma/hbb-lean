import ModalDistribution.LowerBound.HBB4Analysis.CertificateSafety

/-!
# Vote conflicts without forward rules or a protocol completion assumption

A rank-capped voting fragment can use two forbidden vote ranks as auxiliary
delivery symbols. This supplies the existing strict conflict-chain theorem
without assuming the fragment's own delivery threshold dominates depth.
-/

namespace ModalDistribution.LowerBound.HBB4.CappedVoteSafety

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]

noncomputable def auxiliarySymbols (σ : ThyHBB4C.ProtocolSignature S) (K : Nat) (M : Model S P) :
    ThyHBB4C.ProtocolSignature S :=
  { σ with deliverSlowSymb := σ.voteSymb (K + 1)
           deliverFastSymb := σ.voteSymb (K + 2)
           depthBound := fun a => maxDepth M (Correlated M σ.correlationSymb) a }

theorem safety_vm (σ : ThyHBB4C.ProtocolSignature S) (K : Nat)
    (hdist : DistinctSymbols σ) {M : Model S P} (hb : BackwardRules M σ)
    (hE : EnvOK σ.toBase M) (hC : Coherent σ.toBase M)
    (hcap : ∀ {w : World P S.EventType} {l v : S.Value} {n : Nat},
      (⟪w⟫ ⊨[M] σ.vote l v n) → n ≤ K) :
    ProtocolVM (stripLive (auxiliarySymbols σ K M) M) (auxiliarySymbols σ K M) := by
  have hd : DistinctSymbols (auxiliarySymbols σ K M) :=
    ⟨hdist.propose_ne_echo, hdist.propose_ne_vote,
      hdist.propose_ne_vote (K + 1), hdist.propose_ne_vote (K + 2)⟩
  have hback : BackwardRules M (auxiliarySymbols σ K M) := by
    refine ⟨hb.echo?, hb.vote0?, hb.voteN?, ?_, ?_, hb.echoNE, hb.voteNE⟩
    · intro w _ l v hdel
      have hc := hcap hdel
      change K + 1 ≤ K at hc
      omega
    · intro w _ l v hdel
      have hc := hcap hdel
      change K + 2 ≤ K at hc
      omega
  have henv : Env (auxiliarySymbols σ K M) M :=
    ⟨⟨fun _ => Nat.le_refl _, hE, hC.symm, hC.trans, hC.past⟩, hC.mono⟩
  exact Stable.safety_model hd hback henv

/-- The conflict lemma for capped backward-valid histories, with neither
fairness nor any correctness/completion theorem as a premise. -/
theorem conflict_yields_strict_depth_chain
    (σ : ThyHBB4C.ProtocolSignature S) (K : Nat) (hdist : DistinctSymbols σ)
    {M : Model S P} (hback : BackwardRules M σ)
    (hE : EnvOK σ.toBase M) (hC : Coherent σ.toBase M)
    (hcap : ∀ {w : World P S.EventType} {l v : S.Value} {n : Nat},
      (⟪w⟫ ⊨[M] σ.vote l v n) → n ≤ K)
    {w : World P S.EventType} (hw : w.time ⪯ M.history.val)
    {a b c v u : S.Value} {r n k : Nat}
    (hb : Correlated M σ.correlationSymb w a b)
    (hc : Correlated M σ.correlationSymb w a c) (hne : v ≠ u)
    (hrn : r ≤ n) (hrk : r ≤ k)
    (hv : ObservedAt M w (σ.vote b v n))
    (hu : ObservedAt M w (σ.vote c u k)) :
    StrictEndingDepthChain M (Correlated M σ.correlationSymb) a w (r + 1) := by
  let τ := auxiliarySymbols σ K M
  have hsafe := safety_vm σ K hdist hback hE hC hcap
  have hchain := ThyHBB4C.VM.conflict_yields_strict_depth_chain hsafe hw
    ((stripLive_correlated M _ w a b).mpr hb)
    ((stripLive_correlated M _ w a c).mpr hc) hne hrn hrk hv hu
  change StrictEndingDepthChain M (Correlated (stripLive τ M) τ.correlationSymb) a w (r + 1)
    at hchain
  rw [stripLive_correlated_eq] at hchain
  exact hchain

/-- On a fuse topology a strict chain ending at an actual local view counts
fuses already exposed in that view, rather than only in the final history. -/
theorem exposed_of_strict_chain (π : Params S P) (σ : ThyHBB4C.ProtocolSignature S)
    {M : Model S P} (hκ : corrOf σ.toBase M = π.κ)
    {a : S.Value} {w : World P S.EventType} {n : Nat}
    (hc : StrictEndingDepthChain M (Correlated M σ.correlationSymb) a w n) :
    n ≤ π.exposed w.time := by
  obtain ⟨ws, hp, hchain, hrows, _, hend⟩ := hc
  have step : ∀ i j : Fin (n + 1), i < j →
      π.exposed (ws i).time < π.exposed (ws j).time := by
    intro i j hij
    have hsub := Params.time_subset_of_accessible (hp j) (hchain i j hij)
    apply π.exposed_lt hsub
    apply Classical.byContradiction
    intro hno
    have heq := π.row_eq_of_agree hκ (u := ws i) (w := ws j) (fun k hk =>
      ⟨fun hki => Classical.byContradiction (fun hkj => hno ⟨k, hk, hki, hkj⟩),
        fun hkj => Params.isSequential_mono hsub hkj⟩) a
    obtain ⟨b, hbi, hbj⟩ := (hrows i j hij).2
    exact hbj (Eq.mp (congrFun heq b) hbi)
  have lower : ∀ k (hk : k < n + 1), k ≤ π.exposed (ws ⟨k, hk⟩).time := by
    intro k
    induction k with
    | zero => intro hk; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hi := ih (by omega)
      have hs := step ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by show k < k + 1; omega)
      omega
  have hh := lower n (Nat.lt_succ_self n)
  have he : ws ⟨n, Nat.lt_succ_self n⟩ = w := hend
  simpa only [he] using hh

/-- The driver's conflict lemma in local exposure form: two differently valued
votes of ranks at least `r` in one local row expose at least `r + 1` fuses.
Only backward validity, the correlation environment, and the rank cap are used. -/
theorem conflict_exposes_fuses (π : Params S P) (σ : ThyHBB4C.ProtocolSignature S)
    (K : Nat) (hdist : DistinctSymbols σ) {M : Model S P}
    (hback : BackwardRules M σ) (hE : EnvOK σ.toBase M)
    (hκ : corrOf σ.toBase M = π.κ)
    (hcap : ∀ {w : World P S.EventType} {l v : S.Value} {n : Nat},
      (⟪w⟫ ⊨[M] σ.vote l v n) → n ≤ K)
    {w : World P S.EventType} (hw : w.time ⪯ M.history.val)
    {a b c v u : S.Value} {r n k : Nat}
    (hb : Correlated M σ.correlationSymb w a b)
    (hc : Correlated M σ.correlationSymb w a c) (hne : v ≠ u)
    (hrn : r ≤ n) (hrk : r ≤ k)
    (hv : ObservedAt M w (σ.vote b v n))
    (hu : ObservedAt M w (σ.vote c u k)) : r + 1 ≤ π.exposed w.time :=
  exposed_of_strict_chain π σ hκ (conflict_yields_strict_depth_chain σ K hdist
    hback hE (π.coherent hκ) hcap hw hb hc hne hrn hrk hv hu)

end ModalDistribution.LowerBound.HBB4.CappedVoteSafety
