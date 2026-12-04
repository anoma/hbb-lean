import ModalDistribution.LowerBound.Recovery.HeterogeneousRecoverySafety

/-!
# Sealing a class after a uniform budget is exhausted

Every learner has budget `r+1`. A normal decision uses a quorum of direct
rank-`r` votes or of rank-`r+1` votes. These are the constant-rank instances of
the learner-specific statements in `HeterogeneousRecoverySafety`.
-/

namespace ModalDistribution.LowerBound.HBB4.FrozenRecovery

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]
variable {M : Model S P} {σ : ThyHBB4C.ProtocolSignature S}

abbrev DecisionCert (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S) (r : Nat) :=
  HeterogeneousRecovery.DecisionCert M σ (fun _ => r)

abbrev Handoff (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S) (r : Nat) :=
  HeterogeneousRecovery.Handoff M σ (fun _ => r)

abbrev Nominates (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S) (r : Nat) :=
  HeterogeneousRecovery.Nominates M σ (fun _ => r)

abbrev RecoveryRules (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S) (r : Nat) :=
  HeterogeneousRecovery.RecoveryRules M σ (fun _ => r)

abbrev Outcome (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S) (r : Nat) :=
  HeterogeneousRecovery.Outcome M σ (fun _ => r)

variable {r : Nat} {w : World P S.EventType} {C : Set S.Value}
variable {R : Set (World P S.EventType)} {d : Band} {a v u : S.Value}

/-- All members of the tag have exactly this row at every subsequent observer. -/
theorem frozen_class (h : ProtocolVM M σ) (hCM : CausalMonotonicity M σ)
    {r : Nat} (hdepth : ∀ k, maxDepth M (Correlated M σ.correlationSymb) k ≤ r+1)
    {w t : World P S.EventType} (hw : w.time ⪯ M.history.val) (ht : t.time ⪯ M.history.val)
    (hwt : w ≪ t) {a : S.Value} {C : Set S.Value} (htr : Trigger M σ r w a C)
    {b : S.Value} (hb : b ∈ C) : Row M σ t b = C :=
  HeterogeneousRecovery.frozen_class (rank := fun _ => r) h hCM hdepth hw ht hwt htr hb

/-- A whole quorum of seals nominates precisely the value of any normal
decision in the class. The reports need not see the decision or its quorum. -/
theorem handoff_iff_decided (h : ProtocolVM M σ) (hw : w.time ⪯ M.history.val)
    (hdepth : ∀ k ∈ C, maxDepth M (Correlated M σ.correlationSymb) k ≤ r+1)
    (hc : ∀ i ∈ C, ∀ j ∈ C, Row M σ w i j) (hh : Handoff M σ r w C R)
    (ha : a ∈ C) (hv : DecisionCert M σ r d w a v) :
    Nominates M σ r C R u ↔ u = v :=
  HeterogeneousRecovery.handoff_iff_decided h hw hdepth hc hh ha hv

/-- Cross-mode agreement. The two recovery tags are allowed to be different:
the proof derives their equality when their target learners are correlated. -/
theorem outcomes_agree (h : ProtocolVM M σ) (hCM : CausalMonotonicity M σ)
    (rules : RecoveryRules M σ r) (hw : w.time ⪯ M.history.val)
    (hdepth : ∀ k, maxDepth M (Correlated M σ.correlationSymb) k ≤ r+1) {b : S.Value}
    (hab : Row M σ w a b) (hv : Outcome M σ r rules w a v) (hu : Outcome M σ r rules w b u) :
    v = u :=
  HeterogeneousRecovery.outcomes_agree h hCM rules hw hdepth hab hv hu

end ModalDistribution.LowerBound.HBB4.FrozenRecovery
