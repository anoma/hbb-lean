import ModalDistribution.LowerBound.Recovery.HeterogeneousPooledLiveness
import ModalDistribution.LowerBound.Recovery.PooledRecoveryProtocol

/-! # Terminal knowledge and progress of pooled frozen-row recovery with a uniform budget

These are the uniform-budget instances of `HeterogeneousPooledLiveness`.
-/

namespace ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled.Progress

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open HeterogeneousRecovery.Concrete.Progress (Live)
open HeterogeneousRecovery.Pooled.Progress (here SharedTag)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] {code : Code V} {r : Nat} {M : Model (signature V) P}

theorem live_quorum_cert (hf : Fair code r M) {p : P} (hp : Live r M p)
    {l : V} {Q : Set P} (hQ : Q ∈ (M.learner l).quorums) (hl : ∀ q ∈ Q, Live r M q)
    {E : (signature V).EventType} (occ : ∀ q ∈ Q, OccursAt M q (Formula.ofEvent E)) :
    Cert M.learner (here hf p hp) l E :=
  HeterogeneousRecovery.Pooled.Progress.live_quorum_cert hf hp hQ hl occ

theorem livenessOne (hb : Executions code r M) (he : Env (symbols (r+1)) M) (hf : Fair code r M)
    {b v : V} (good : b ∈ code.targets) (hQ : ∃ Q ∈ (M.learner b).quorums, ∀ q ∈ Q, Live r M q)
    (hunique : UniqueOccurrence M (symbols r).propose)
    (hseen : ∃ e ∈ M.history.val, (⟪e⟫ ⊨[M] (symbols r).live) ∧ ObservedAt M e ((symbols r).propose v))
    {p : P} (hp : Live r M p) : OccursAt M p ((symbols r).deliverSlow b v) :=
  HeterogeneousRecovery.Pooled.Progress.livenessOne (fun _ _ => Nat.le_refl r) hb he hf good hQ hunique
    hseen hp

theorem normal_no_tag (hb : Executions code r M) (he : Env (symbols (r+1)) M) (hf : Fair code r M)
    (rows : ∀ p h a b, corrOf (symbols r).toBase M p h a b → b ∈ code.targets)
    {a b v : V} (good : b ∈ code.targets) {n : Nat} (hn : r ≤ n)
    (corr : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    {Q : Set P} (hQ : Q ∈ (M.learner b).quorums) (hl : ∀ q ∈ Q, Live r M q)
    {q : P} (hq : Live r M q) (hsrc : OccursAt M q (Formula.ofEvent ⟨.vote n,[a,v]⟩))
    (none : ∀ C, b ∈ C → ¬ SharedTag hf C)
    {p} (hp : Live r M p) : OccursAt M p ((symbols r).deliverSlow b v) :=
  HeterogeneousRecovery.Pooled.Progress.normal_no_tag (fun _ _ => Nat.le_refl r) hb he hf rows good hn corr
    hQ hl hq hsrc none hp

theorem livenessTwo (hb : Executions code r M) (he : Env (symbols (r+1)) M) (hf : Fair code r M)
    (rows : ∀ p h a b, corrOf (symbols r).toBase M p h a b → b ∈ code.targets)
    {a b v : V} (good : b ∈ code.targets) (corr : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    (hQ : ∃ Q ∈ (M.learner b).quorums, ∀ q ∈ Q, Live r M q)
    (hdel : Occurs M ((symbols r).deliverSlow a v))
    {p} (hp : Live r M p) : OccursAt M p ((symbols r).deliverSlow b v) :=
  HeterogeneousRecovery.Pooled.Progress.livenessTwo (fun _ _ => Nat.le_refl r) hb he hf rows good corr hQ
    hdel hp

/-- info: 'ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled.Progress.livenessOne'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms livenessOne
/-- info: 'ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled.Progress.livenessTwo'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms livenessTwo

end ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled.Progress
