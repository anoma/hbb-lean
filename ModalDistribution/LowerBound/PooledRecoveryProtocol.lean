import ModalDistribution.LowerBound.HeterogeneousPooledProtocol

/-!
# Pooled frozen-row recovery with one uniform budget

Every learner has budget `r+1`, so its decision ranks are `r` and `r+1`. The
local permissions and their safety are the uniform instances of the
learner-specific statements in `HeterogeneousPooledProtocol`.
-/

namespace ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open FrozenRecovery.Concrete (safeSymbols safeModel)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

/-- The code giving every learner the budget `r+1`. -/
abbrev Code.uniform (code : Code V) (r : Nat) : HeterogeneousRecovery.Pooled.Code V :=
  { code with budget := fun _ => r+1 }

abbrev Permitted (code : Code V) (T : Topology (signature V) P) {r : Nat} (p : P)
    (x : View P V) (act : Action V r) : Prop :=
  HeterogeneousRecovery.Pooled.Permitted (code.uniform r) T p x act

abbrev Enabled (code : Code V) (T : Topology (signature V) P) {r : Nat} (p : P)
    (x : View P V) (act : Action V r) : Prop :=
  HeterogeneousRecovery.Pooled.Enabled (code.uniform r) T p x act

abbrev Allowed (code : Code V) (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (r : Nat) (w : World P (signature V).EventType) : Prop :=
  HeterogeneousRecovery.Pooled.Allowed (code.uniform r) T κ r w

abbrev Executions (code : Code V) (r : Nat) (M : Model (signature V) P) : Prop :=
  HeterogeneousRecovery.Pooled.Executions (code.uniform r) r M

abbrev Fair (code : Code V) (r : Nat) (M : Model (signature V) P) : Prop :=
  HeterogeneousRecovery.Pooled.Fair (code.uniform r) r M

variable {r : Nat} {code : Code V} {M : Model (signature V) P}

theorem safetyVM (hb : Executions code r M) (he : Env (symbols (r+1)) M) :
    ProtocolVM (safeModel r M) (safeSymbols r M) :=
  HeterogeneousRecovery.Pooled.safetyVM hb he

/-- Agreement for the concrete external delivery symbol and all three permissions. -/
theorem agreement (hb : Executions code r M) (he : Env (symbols (r+1)) M)
    {a b v u : V} (hc : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    (hv : Occurs M ((symbols r).deliverSlow a v)) (hu : Occurs M ((symbols r).deliverSlow b u)) : v = u :=
  HeterogeneousRecovery.Pooled.agreement hb he hc hv hu

end ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled
