import ModalDistribution.LowerBound.HeterogeneousRecoveryProtocol
import ModalDistribution.LowerBound.FrozenRecoverySafety

/-!
# Frozen-row recovery with one uniform budget

Every learner has budget `r+1`, so its decision ranks are `r` and `r+1`. The
local permissions and their safety are the uniform instances of the
learner-specific statements in `HeterogeneousRecoveryProtocol`.
-/

namespace ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

/-- The code giving every learner the budget `r+1`. -/
abbrev Code.uniform (code : Code V) (r : Nat) : HeterogeneousRecovery.Concrete.Code V :=
  { code with budget := fun _ => r+1 }

abbrev Support (T : Topology (signature V) P) (r : Nat) :=
  HeterogeneousRecovery.Concrete.Support T (fun _ : V => r)

abbrev Permitted (code : Code V) (T : Topology (signature V) P) {r : Nat} (p : P)
    (x : View P V) (act : Action V r) : Prop :=
  HeterogeneousRecovery.Concrete.Permitted (code.uniform r) T p x act

abbrev Enabled (code : Code V) (T : Topology (signature V) P) {r : Nat} (p : P)
    (x : View P V) (act : Action V r) : Prop :=
  HeterogeneousRecovery.Concrete.Enabled (code.uniform r) T p x act

abbrev Allowed (code : Code V) (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (r : Nat) (w : World P (signature V).EventType) : Prop :=
  HeterogeneousRecovery.Concrete.Allowed (code.uniform r) T κ r w

abbrev Executions (code : Code V) (r : Nat) (M : Model (signature V) P) : Prop :=
  HeterogeneousRecovery.Concrete.Executions (code.uniform r) r M

abbrev Fair (code : Code V) (r : Nat) (M : Model (signature V) P) : Prop :=
  HeterogeneousRecovery.Concrete.Fair (code.uniform r) r M

variable {r : Nat} {code : Code V} {M : Model (signature V) P}
variable {w : World P (signature V).EventType}

/-- Actual normal votes satisfy the original local rules under an auxiliary
vocabulary whose two delivery symbols are absent from this particular history. -/
theorem auxiliary_backward (hb : Executions code r M) :
    BackwardRules M (CertificateSafety.safetySymbols r M) :=
  HeterogeneousRecovery.Concrete.auxiliary_backward hb

theorem safetyVM (hb : Executions code r M) (he : Env (symbols (r+1)) M) :
    ProtocolVM (safeModel r M) (safeSymbols r M) :=
  HeterogeneousRecovery.Concrete.safetyVM hb he

/-- An observed recovery ready carries an actual trigger for its exact class tag. -/
theorem ready_trigger (hb : Executions code r M) {C : Set V} {v : V}
    (hw : w.time ⪯ M.history.val)
    (hr : Seen (ctx r M w) ((Action.readyR C v : Action V r).atom code)) :
    ∃ a, Seen (ctx r M w) ((Action.trigger C a : Action V r).atom code) :=
  HeterogeneousRecovery.Concrete.ready_trigger hb hw hr

/-- Agreement for the concrete external delivery symbol and all three permissions. -/
theorem agreement (hb : Executions code r M) (he : Env (symbols (r+1)) M)
    {a b v u : V} (hc : ∀ p, Correlated M (symbols r).correlationSymb (finalWorld M p) a b)
    (hv : Occurs M ((symbols r).deliverSlow a v)) (hu : Occurs M ((symbols r).deliverSlow b u)) : v = u :=
  HeterogeneousRecovery.Concrete.agreement hb he hc hv hu

end ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete
