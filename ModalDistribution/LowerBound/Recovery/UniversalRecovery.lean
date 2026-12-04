import ModalDistribution.LowerBound.Recovery.HeterogeneousPooledRecovery

/-! # A protocol family on every environment admitting HBB4CLocal

The protocol is chosen once from the fixed topology and correlation. On the
delivery-invariant class it is the combined recovery protocol. Otherwise it
is HBB4CLocal itself. This makes the domain of the family identical to the
original domain without asserting the false universal `B+3` bound for clocks
that inspect delivery depth. No execution mixes the two rule sets.
-/

namespace ModalDistribution.LowerBound.HBB4.UniversalRecovery

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open FrozenRecovery.Pooled (pool)
open FrozenRecovery.Concrete (GoodCase)
open HeterogeneousRecovery.Concrete (LocalEnvStable Environment)
open HeterogeneousRecovery.Pooled (FastGuarantees)
open Stable.Construction (distinct_symbols)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

def localSymbols (B : V → Nat) : ThyHBB4C.ProtocolSignature (signature V) :=
  { symbols 0 with depthBound := B }

theorem localSymbols_distinct (B : V → Nat) : DistinctSymbols (localSymbols B) := by
  constructor <;> intros <;> simp [localSymbols,symbols]

def hbb4cLocal (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (learners : List V)
    (comp : Local.Completion (localSymbols B) (pool learners) T κ) :
    Protocol (signature V) P (symbols 0).toBase :=
  Local.localProtocol (localSymbols B) (pool learners) (localSymbols_distinct B) T κ comp

/-- Sufficient hypotheses for selecting recovery, checked once for the fixed
interpretations. They are not inferred merely from HBB4CLocal working. -/
def Accelerable (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) : Prop :=
  FrozenRecovery.Concrete.DeliveryInvariant.Invariant κ ∧ LocalEnvStable T κ B ∧
    Local.Hiding.TickInvariant κ ∧ ∃ M, Environment B T κ 0 M

/-- Literal entire-domain version: no generic stability, tick or nonemptiness
premise is imposed on the old domain. All extra hypotheses occur only in the
conditional improvement guarantee. Outside it the result is HBB4CLocal. -/
theorem exists_protocol_everywhere (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V)
    (comp : Local.Completion (localSymbols B) (pool learners) T κ)
    (hide : (hbb4cLocal T κ B learners comp).HidingCompletion) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      Local.CorrectOn Proto (pool learners) ∧ Proto.HidingCompletion ∧
      Proto.env = Environment B T κ 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      (Accelerable T κ B → FastGuarantees Proto (pool learners) ∧
        ∀ a ∈ learners, ∀ (v : V) Q, Q ∈ (T a).quorums →
          ∀ p q, p ∈ Q → q ∈ Q → p ≠ q → GoodCase (r := B a-1) Proto T κ Q q a v) ∧
      (¬ Accelerable T κ B → Proto = hbb4cLocal T κ B learners comp) := by
  by_cases accel : Accelerable T κ B
  · obtain ⟨inv,stable,tick,seed⟩ := accel
    obtain ⟨Proto,hc,hfast,hh,he,hfair,hgood⟩ :=
      HeterogeneousRecovery.Pooled.Run.exists_protocol_of_deliveryInvariant
        T κ B participants allP learners inv stable tick seed
    exact ⟨Proto,hc,hh,he,hfair,fun _ => ⟨hfast,hgood⟩,fun hn => (hn ⟨inv,stable,tick,seed⟩).elim⟩
  · refine ⟨hbb4cLocal T κ B learners comp,?_,hide,rfl,fun _ hf => hf.1,?_,fun _ => rfl⟩
    · exact Local.localProtocol_correctOn (localSymbols B) (pool learners) (localSymbols_distinct B) T κ comp
    · exact fun h => (accel h).elim

/-- On the original generic-stability-and-tick subclass, only delivery
invariance remains conditional. The improvement implication
has the exact sufficient invariance premise, with HBB4CLocal retained in
the complementary case. -/
theorem exists_protocol (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : V → Nat) (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V)
    (stable : LocalEnvStable T κ B) (tick : Local.Hiding.TickInvariant κ)
    (seed : ∃ M, Environment B T κ 0 M)
    (comp : Local.Completion (localSymbols B) (pool learners) T κ)
    (hide : (hbb4cLocal T κ B learners comp).HidingCompletion) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      Local.CorrectOn Proto (pool learners) ∧ Proto.HidingCompletion ∧
      Proto.env = Environment B T κ 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      (FrozenRecovery.Concrete.DeliveryInvariant.Invariant κ →
        FastGuarantees Proto (pool learners) ∧
        ∀ a ∈ learners, ∀ (v : V) Q, Q ∈ (T a).quorums →
          ∀ p q, p ∈ Q → q ∈ Q → p ≠ q → GoodCase (r := B a-1) Proto T κ Q q a v) ∧
      (¬ FrozenRecovery.Concrete.DeliveryInvariant.Invariant κ → Proto = hbb4cLocal T κ B learners comp) := by
  by_cases inv : FrozenRecovery.Concrete.DeliveryInvariant.Invariant κ
  · obtain ⟨Proto,hc,hfast,hh,he,hfair,hgood⟩ :=
      HeterogeneousRecovery.Pooled.Run.exists_protocol_of_deliveryInvariant
        T κ B participants allP learners inv stable tick seed
    exact ⟨Proto,hc,hh,he,hfair,fun _ => ⟨hfast,hgood⟩,fun hn => (hn inv).elim⟩
  · refine ⟨hbb4cLocal T κ B learners comp,?_,hide,rfl,fun _ hf => hf.1,?_,fun _ => rfl⟩
    · exact Local.localProtocol_correctOn (localSymbols B) (pool learners) (localSymbols_distinct B) T κ comp
    · intro h
      exact (inv h).elim

/-- At a constant budget the original stability theorem already supplies the
HBB4CLocal's completion and hiding premises. No further premise is needed. -/
theorem exists_protocol_constant (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : Nat) (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V)
    (stable : Local.Hiding.EnvStable T κ B) (tick : Local.Hiding.TickInvariant κ)
    (seed : ∃ M, Environment (fun _ => B) T κ 0 M) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      Local.CorrectOn Proto (pool learners) ∧ Proto.HidingCompletion ∧
      Proto.env = Environment (fun _ => B) T κ 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      (FrozenRecovery.Concrete.DeliveryInvariant.Invariant κ →
        FastGuarantees Proto (pool learners) ∧
        ∀ a ∈ learners, ∀ (v : V) Q, Q ∈ (T a).quorums →
          ∀ p q, p ∈ Q → q ∈ Q → p ≠ q → GoodCase (r := B-1) Proto T κ Q q a v) := by
  have comp := Local.Hiding.completion (Λ := pool learners)
    stable tick participants allP learners (fun _ h => h)
  have hide := Local.Hiding.hidingCompletion (Λ := pool learners)
    stable tick participants allP learners (fun _ h => h) comp
  obtain ⟨Proto,hc,hh,he,hfair,hgood,_⟩ := exists_protocol T κ (fun _ => B)
    participants allP learners stable tick seed comp hide
  exact ⟨Proto,hc,hh,he,hfair,hgood⟩

/-- info: 'ModalDistribution.LowerBound.HBB4.UniversalRecovery.exists_protocol'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_protocol

/-- info: 'ModalDistribution.LowerBound.HBB4.UniversalRecovery.exists_protocol_everywhere'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_protocol_everywhere

/-- info: 'ModalDistribution.LowerBound.HBB4.UniversalRecovery.exists_protocol_constant'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_protocol_constant

end ModalDistribution.LowerBound.HBB4.UniversalRecovery
