import ModalDistribution.LowerBound.HBB4Analysis.BudgetDepth

/-!
# Causal depth added by a same-rank voting order

A certificate observer is later than every vote used in its certificate.
If one of those votes must follow another vote at the same rank, the observer
has depth at least `rank + 5`, rather than the unrestricted `rank + 4`.
This matters when testing an early-delivery protocol by imposing static
voting orders: correctness of such an order does not imply the proposed
depth `B + 3` on a quorum that includes a required follower at rank `B - 1`.

The proof uses only the event prerequisites and strict causal accessibility.
It assumes neither fairness nor an environment or a bound on correlation rows.
-/

namespace ModalDistribution.LowerBound.OrderedCertificateDepth

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples.ThyHBB4C
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable {M : Model S P} {σ : ProtocolSignature S}

/-- Only the prerequisites of normal echoes and votes. Delivery permissions,
non-equivocation, fairness and environment predicates are unrestricted. -/
structure NormalPrerequisites (M : Model S P) (σ : ProtocolSignature S) : Prop where
  echo : ∀ {w}, w.time ⪯ M.history.val → ∀ {v},
    (⟪w⟫ ⊨[M] σ.echo v) → (⟪w⟫ ⊨[M] ♢ᶠ↓[[]] (σ.propose v))
  zero : ∀ {w}, w.time ⪯ M.history.val → ∀ {l v},
    (⟪w⟫ ⊨[M] σ.vote l v 0) →
    (⟪w⟫ ⊨[M] σ.echoCertificate l v) ∨
      ∃ s m, Correlated M σ.correlationSymb w l s ∧
        (⟪w⟫ ⊨[M] ♢ᶠ↓[[]] (σ.vote s v m))
  successor : ∀ {w}, w.time ⪯ M.history.val → ∀ {l v n},
    (⟪w⟫ ⊨[M] σ.vote l v (n+1)) → (⟪w⟫ ⊨[M] σ.voteCertificate l v n)

theorem NormalPrerequisites.of_backward (h : BackwardRules M σ) :
    NormalPrerequisites M σ := ⟨h.echo?, h.vote0?, h.voteN?⟩

theorem echo_depth (h : NormalPrerequisites M σ) {w : World P S.EventType}
    (hw : w.time ⪯ M.history.val) {v : S.Value}
    (he : ⟪w⟫ ⊨[M] σ.echo v) : 2 ≤ worldDepth w := by
  obtain ⟨u, hu, _⟩ := observedAt_iff.mpr (h.echo hw he)
  have := worldDepth_lt_of_accessible hu
  have := worldDepth_pos u
  omega

theorem vote_depth (h : NormalPrerequisites M σ) {w : World P S.EventType}
    (hw : w.time ⪯ M.history.val) {l v : S.Value} {n : Nat}
    (hv : ⟪w⟫ ⊨[M] σ.vote l v n) : n+3 ≤ worldDepth w := by
  have go : ∀ k, ∀ w : World P S.EventType, worldDepth w = k →
      w.time ⪯ M.history.val → ∀ l v n,
      (⟪w⟫ ⊨[M] σ.vote l v n) → n+3 ≤ worldDepth w := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro w hk hw l v n hv
      cases n with
      | zero =>
        rcases h.zero hw hv with he | ⟨s,m,_,ht⟩
        · obtain ⟨u,hu,he⟩ := quorum_witness he
          have := echo_depth h (predecessor_possible hw hu) he
          have := worldDepth_lt_of_accessible hu
          omega
        · obtain ⟨u,hu,hv'⟩ := observedAt_iff.mpr ht
          have := ih _ (hk ▸ worldDepth_lt_of_accessible hu) u rfl
            (predecessor_possible hw hu) s v m hv'
          have := worldDepth_lt_of_accessible hu
          omega
      | succ n =>
        obtain ⟨u,hu,hv'⟩ := quorum_witness (h.successor hw hv)
        have := ih _ (hk ▸ worldDepth_lt_of_accessible hu) u rfl
          (predecessor_possible hw hu) l v n hv'
        have := worldDepth_lt_of_accessible hu
        omega
  exact go _ w rfl hw l v n hv

/-- Observing a rank-`n` vote that follows another rank-`n` vote costs two
strict causal steps above the earlier vote. -/
theorem observer_depth (h : NormalPrerequisites M σ)
    {d e f : World P S.EventType} (hd : d.time ⪯ M.history.val)
    (hed : e ≪ d) (hfe : f ≪ e) {l v : S.Value} {n : Nat}
    (hf : ⟪f⟫ ⊨[M] σ.vote l v n) : n + 5 ≤ worldDepth d := by
  have hp := predecessor_possible (predecessor_possible hd hed) hfe
  have hv := vote_depth h hp hf
  have h₁ := worldDepth_lt_of_accessible hfe
  have h₂ := worldDepth_lt_of_accessible hed
  omega

/-- If every quorum used for a certificate has a follower whose same-rank
predecessor must already have voted, every certificate observer has the
additional causal step. The predecessor may be a member of another quorum;
only the stated causal requirement is used. -/
theorem certificate_depth (h : NormalPrerequisites M σ)
    {d : World P S.EventType} (hd : d.time ⪯ M.history.val)
    {l v : S.Value} {n : Nat}
    (hc : ⟪d⟫ ⊨[M] σ.voteCertificate l v n)
    (horder : ∀ Q ∈ (M.learner l).quorums, ∃ p ∈ Q,
      ∀ e : World P S.EventType, e ≪ d → e.place = p →
        (⟪e⟫ ⊨[M] σ.vote l v n) →
        ∃ f, f ≪ e ∧ (⟪f⟫ ⊨[M] σ.vote l v n)) :
    n + 5 ≤ worldDepth d := by
  obtain ⟨Q, hQ, hv⟩ := quorum_exists_iff.mp hc
  obtain ⟨p, hp, hbefore⟩ := horder Q hQ
  obtain ⟨e, hed, hep, he⟩ := hv p hp
  obtain ⟨f, hfe, hf⟩ := hbefore e hed hep he
  exact observer_depth h hd hed hfe hf

/-- At positive budget `B`, an obligatory same-rank follower at decision
rank `B - 1` prevents a certificate-based delivery of depth `B + 3`. -/
theorem early_certificate_depth (h : NormalPrerequisites M σ)
    {B : Nat} (hB : 1 ≤ B)
    {d : World P S.EventType} (hd : d.time ⪯ M.history.val)
    {l v : S.Value}
    (hc : ⟪d⟫ ⊨[M] σ.voteCertificate l v (B - 1))
    (horder : ∀ Q ∈ (M.learner l).quorums, ∃ p ∈ Q,
      ∀ e : World P S.EventType, e ≪ d → e.place = p →
        (⟪e⟫ ⊨[M] σ.vote l v (B - 1)) →
        ∃ f, f ≪ e ∧ (⟪f⟫ ⊨[M] σ.vote l v (B - 1))) :
    B + 4 ≤ worldDepth d := by
  have hdepth := certificate_depth h hd hc horder
  omega

end ModalDistribution.LowerBound.OrderedCertificateDepth
