import ModalDistribution.LowerBound.Recovery.HeterogeneousRecoveryLiveness
import ModalDistribution.LowerBound.Recovery.FrozenRecoveryProtocol

/-! # Terminal knowledge and progress of frozen-row recovery with a uniform budget

These are the uniform-budget instances of `HeterogeneousRecoveryLiveness`.
-/

namespace ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete.Progress

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open HeterogeneousRecovery.Concrete.Progress (Live here SharedTag)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] {code : Code V} {r : Nat} {M : Model (signature V) P}

theorem disseminate (hf : Fair code r M) {p q : P} (hp : Live r M p) (hq : Live r M q)
    {E : (signature V).EventType} (hE : OccursAt M q (Formula.ofEvent E)) :
    Seen (here hf p hp) E :=
  HeterogeneousRecovery.Concrete.Progress.disseminate hf hp hq hE

theorem live_quorum_cert (hf : Fair code r M) {p : P} (hp : Live r M p)
    {l : V} {Q : Set P} (hQ : Q ∈ (M.learner l).quorums) (hl : ∀ q ∈ Q, Live r M q)
    {E : (signature V).EventType} (occ : ∀ q ∈ Q, OccursAt M q (Formula.ofEvent E)) :
    Cert M.learner (here hf p hp) l E :=
  HeterogeneousRecovery.Concrete.Progress.live_quorum_cert hf hp hQ hl occ

theorem livenessOne (hb : Executions code r M) (he : Env (symbols (r+1)) M) (hf : Fair code r M)
    {b v : V} (hQ : ∃ Q ∈ (M.learner b).quorums, ∀ q ∈ Q, Live r M q)
    (hunique : UniqueOccurrence M (symbols r).propose)
    (hseen : ∃ e ∈ M.history.val, (⟪e⟫ ⊨[M] (symbols r).live) ∧ ObservedAt M e ((symbols r).propose v))
    {p : P} (hp : Live r M p) : OccursAt M p ((symbols r).deliverSlow b v) :=
  HeterogeneousRecovery.Concrete.Progress.livenessOne (fun _ => Nat.le_refl r) hb he hf hQ hunique hseen hp

theorem normal_no_tag (hb : Executions code r M) (he : Env (symbols (r+1)) M) (hf : Fair code r M)
    {a b v : V} {n : Nat} (hn : r ≤ n)
    (corr : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    {Q : Set P} (hQ : Q ∈ (M.learner b).quorums) (hl : ∀ q ∈ Q, Live r M q)
    {q : P} (hq : Live r M q) (hsrc : OccursAt M q (Formula.ofEvent ⟨.vote n,[a,v]⟩))
    (none : ∀ C, b ∈ C → ¬ SharedTag hf C)
    {p} (hp : Live r M p) : OccursAt M p ((symbols r).deliverSlow b v) :=
  HeterogeneousRecovery.Concrete.Progress.normal_no_tag (fun _ => Nat.le_refl r) hb he hf hn corr hQ hl hq
    hsrc none hp

theorem livenessTwo (hb : Executions code r M) (he : Env (symbols (r+1)) M) (hf : Fair code r M)
    {a b v : V} (corr : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    (hQ : ∃ Q ∈ (M.learner b).quorums, ∀ q ∈ Q, Live r M q)
    (hdel : Occurs M ((symbols r).deliverSlow a v))
    {p} (hp : Live r M p) : OccursAt M p ((symbols r).deliverSlow b v) :=
  HeterogeneousRecovery.Concrete.Progress.livenessTwo (fun _ => Nat.le_refl r) hb he hf corr hQ hdel hp

/-- info: 'ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete.Progress.livenessOne'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms livenessOne
/-- info: 'ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete.Progress.livenessTwo'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms livenessTwo

end ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete.Progress
