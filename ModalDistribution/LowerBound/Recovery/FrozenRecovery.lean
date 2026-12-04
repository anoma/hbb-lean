import ModalDistribution.LowerBound.Recovery.FrozenRecoveryCompletion
import ModalDistribution.LowerBound.Recovery.FrozenRecoveryLiveness
import ModalDistribution.LowerBound.Recovery.FrozenRecoveryWitness

/-! # A complete frozen-row recovery protocol

For positive budget `B = r+1`, this protocol retains the original standard
environment and `ThyLive`, has ordinary and hiding completion, and satisfies
Agreement and both termination properties. The accompanying witness is an
external slow delivery at depth `B+3`, with one proposal event and an honest
quorum-only causal cone. The hypotheses on environment stability are stated
explicitly, separately from local permissions and correctness.
-/

namespace ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

theorem protocol_correct (code : Code V) (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (r : Nat)
    (hstable : EnvStable T κ r) (htick : Local.Hiding.TickInvariant κ)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    (protocol code T κ r hstable htick participants hparticipants values hvalues).Correct := by
  refine ⟨?_, ?_, ?_⟩
  · intro M hb he a b v u hc hv hu
    exact agreement hb he.1 hc hv hu
  · intro M hb he hf a v hQ hU hO p hp
    exact Progress.livenessOne hb he.1 hf hQ hU hO hp
  · intro M hb he hf a b v hc hQ hv p hp
    exact Progress.livenessTwo hb he.1 hf hc hQ hv hp

/-- The measured decision is an ordinary external slow-delivery event.
The original fast-delivery symbol is never permitted. -/
theorem no_fast {code : Code V} {r : Nat} {M : Model (signature V) P}
    (hb : Executions code r M) {w : World P (signature V).EventType}
    (hw : w ∈ M.history.val) (a v : V) : w.event ≠ .some ⟨.deliverFast, [a,v]⟩ :=
  HeterogeneousRecovery.Concrete.no_fast hb hw a v

end ModalDistribution.LowerBound.HBB4.FrozenRecovery.Concrete
