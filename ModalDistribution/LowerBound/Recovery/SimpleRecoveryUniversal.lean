import ModalDistribution.LowerBound.Recovery.UniversalRecovery
import ModalDistribution.LowerBound.Recovery.SimpleRecoveryRecovery

/-! # The simplified recovery protocol as one named protocol

`HeterogeneousRecovery.Simple` is frozen-row recovery with learners `L`,
participants `P` and values `X` as separate types, one message type fewer
than `HeterogeneousRecovery.Pooled`, recovery messages tagged by a learner, and
shorter rules (see `SimpleRecoveryProtocol.lean`).

Here the protocol is named, its executions are shown to be exactly the
histories obeying the simplified permissions, and its guarantees are stated
for it. The last section states them for quorums `L → Semifilter P`, a
correlation between learners and a budget `L → Nat`.
-/

namespace ModalDistribution.LowerBound.HBB4.UniversalRecovery.Simple

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open FrozenRecovery.Pooled (pool)
open FrozenRecovery.Concrete (GoodCase)
open HeterogeneousRecovery.Concrete (LocalEnvStable Environment rankCeiling)
open HeterogeneousRecovery.Simple (Sig Val vB rk FastGuarantees)
open HeterogeneousRecovery.Simple.Run (Correct protocolOfExecutionStable
  executionStable_of_deliveryInvariant guarantees_of_executionStable)
open scoped Formula PreHistory

variable {P L X : Type} [Nonempty P]

/-- The simplified recovery protocol for fixed quorums, correlation and budgets. -/
noncomputable def simpleRecovery (T : Topology (Sig L X) P) (κ : Correlation (Sig L X) P)
    (B : L → Nat) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List L) (allL : ∀ a : L, a ∈ learners)
    (inv : FrozenRecovery.Concrete.DeliveryInvariant.Invariant κ)
    (stable : LocalEnvStable T κ (vB B)) (tick : Local.Hiding.TickInvariant κ) :
    Protocol (Sig L X) P (symbols 0).toBase :=
  protocolOfExecutionStable B T κ (rankCeiling B learners)
    (executionStable_of_deliveryInvariant B inv stable) tick participants allP learners allL

/-- Its executions are exactly the models all of whose tuples obey the
simplified permissions, its fair executions are those meeting the simplified
obligations, and its environment is that of `ThyHBB4C`. -/
theorem simpleRecovery_rules (T : Topology (Sig L X) P) (κ : Correlation (Sig L X) P)
    (B : L → Nat) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List L) (allL : ∀ a : L, a ∈ learners)
    (inv : FrozenRecovery.Concrete.DeliveryInvariant.Invariant κ)
    (stable : LocalEnvStable T κ (vB B)) (tick : Local.Hiding.TickInvariant κ) :
    (simpleRecovery T κ B participants allP learners allL inv stable tick).executions =
        HeterogeneousRecovery.Simple.Executions B (rankCeiling B learners) ∧
      (simpleRecovery T κ B participants allP learners allL inv stable tick).fair =
        HeterogeneousRecovery.Simple.Fair B (rankCeiling B learners) ∧
      (simpleRecovery T κ B participants allP learners allL inv stable tick).env =
        Environment (vB B) T κ 0 :=
  ⟨rfl,rfl,rfl⟩

/-- **The guarantees of the simplified protocol.** -/
theorem simpleRecovery_guarantees (T : Topology (Sig L X) P) (κ : Correlation (Sig L X) P)
    (B : L → Nat) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List L) (allL : ∀ a : L, a ∈ learners)
    (inv : FrozenRecovery.Concrete.DeliveryInvariant.Invariant κ)
    (stable : LocalEnvStable T κ (vB B)) (tick : Local.Hiding.TickInvariant κ)
    (seed : ∃ M, Environment (vB B) T κ 0 M) :
    Correct (simpleRecovery T κ B participants allP learners allL inv stable tick) ∧
      FastGuarantees (simpleRecovery T κ B participants allP learners allL inv stable tick) ∧
      (simpleRecovery T κ B participants allP learners allL inv stable tick).HidingCompletion ∧
      (∀ M, (simpleRecovery T κ B participants allP learners allL inv stable tick).fair M →
        M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ (a : L) (v : X) Q, Q ∈ (T (.inl a)).quorums → ∀ p q, p ∈ Q → q ∈ Q → p ≠ q →
        GoodCase (r := B a-1) (simpleRecovery T κ B participants allP learners allL inv stable tick)
          T κ Q q (.inl a) (.inr v) := by
  obtain ⟨hc,fast,hh,hl,hg⟩ := guarantees_of_executionStable T κ B participants allP learners allL
    (executionStable_of_deliveryInvariant B inv stable) tick seed
  exact ⟨hc,⟨fast.backward,fast.agreement,fast.cascade,fast.forward,fast.happy⟩,hh,hl,hg⟩

/-- A protocol that is correct for the learners `inl l` and all the framework's
values is correct in the sense of separate types. -/
theorem correct_of_correctOn {τ : ThyHBB4.ProtocolSignature (Sig L X)}
    {Proto : Protocol (Sig L X) P τ} {Λ : Set (Val L X)} (h : Local.CorrectOn Proto Λ)
    (all : ∀ l : L, Λ (.inl l)) : Correct Proto :=
  ⟨h.1,fun M hM he hf l v => h.2.1 M hM he hf (.inl l) (.inr v) (all l),
    fun M hM he hf a b v => h.2.2 M hM he hf (.inl a) (.inl b) (.inr v) (all b)⟩

/-- `UniversalRecovery.exists_protocol_everywhere`, with the accelerated case
pinned to the simplified protocol. -/
theorem exists_protocol_everywhere (T : Topology (Sig L X) P) (κ : Correlation (Sig L X) P)
    (B : L → Nat) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List L) (allL : ∀ a : L, a ∈ learners)
    (comp : Local.Completion (localSymbols (vB B)) (pool (learners.map Sum.inl)) T κ)
    (hide : (hbb4cLocal T κ (vB B) (learners.map Sum.inl) comp).HidingCompletion) :
    ∃ Proto : Protocol (Sig L X) P (symbols 0).toBase,
      Correct Proto ∧ Proto.HidingCompletion ∧
      Proto.env = Environment (vB B) T κ 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      (Accelerable T κ (vB B) → FastGuarantees Proto ∧
        ∀ (a : L) (v : X) Q, Q ∈ (T (.inl a)).quorums →
          ∀ p q, p ∈ Q → q ∈ Q → p ≠ q → GoodCase (r := B a-1) Proto T κ Q q (.inl a) (.inr v)) ∧
      (∀ acc : Accelerable T κ (vB B),
        Proto = simpleRecovery T κ B participants allP learners allL acc.1 acc.2.1 acc.2.2.1) ∧
      (¬ Accelerable T κ (vB B) → Proto = hbb4cLocal T κ (vB B) (learners.map Sum.inl) comp) := by
  by_cases accel : Accelerable T κ (vB B)
  · obtain ⟨hc,hfast,hh,hfair,hgood⟩ := simpleRecovery_guarantees T κ B participants allP
      learners allL accel.1 accel.2.1 accel.2.2.1 accel.2.2.2
    exact ⟨_,hc,hh,rfl,hfair,fun _ => ⟨hfast,hgood⟩,fun _ => rfl,fun hn => (hn accel).elim⟩
  · refine ⟨hbb4cLocal T κ (vB B) (learners.map Sum.inl) comp,?_,hide,rfl,fun _ hf => hf.1,?_,?_,
      fun _ => rfl⟩
    · exact correct_of_correctOn (Local.localProtocol_correctOn (localSymbols (vB B))
        (pool (learners.map Sum.inl)) (localSymbols_distinct _) T κ comp)
        (fun l => List.mem_map.mpr ⟨l,allL l,rfl⟩)
    · exact fun h => (accel h).elim
    · exact fun h => (accel h).elim

/-! ## Quorums, correlation and budgets on learners -/

/-- The quorums of the framework's values: those of a learner, and the trivial
system for a value that is not a learner. -/
noncomputable def topologyOf (T : L → Semifilter P) : Topology (Sig L X) P :=
  Sum.elim T (fun _ => HidingClockExclusion.principal Set.univ ⟨Classical.ofNonempty,trivial⟩)

/-- The correlation of the framework's values: that of two learners, and none
for a value that is not a learner. -/
def correlationOf (κ : P → PreHistory P (Sig L X).EventType → L → L → Prop) :
    Correlation (Sig L X) P :=
  fun p h a b => match a, b with
    | .inl l, .inl l' => κ p h l l'
    | _, _ => False

/-- The guarantees, for quorums, correlation and budgets given on learners. -/
theorem simpleRecovery_guarantees_of_learners (T : L → Semifilter P)
    (κ : P → PreHistory P (Sig L X).EventType → L → L → Prop)
    (B : L → Nat) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List L) (allL : ∀ a : L, a ∈ learners)
    (inv : FrozenRecovery.Concrete.DeliveryInvariant.Invariant (correlationOf κ))
    (stable : LocalEnvStable (topologyOf T) (correlationOf κ) (vB B))
    (tick : Local.Hiding.TickInvariant (correlationOf κ))
    (seed : ∃ M, Environment (vB B) (topologyOf T) (correlationOf κ) 0 M) :
    let Proto := simpleRecovery (topologyOf T) (correlationOf κ) B participants allP learners allL
      inv stable tick
    Correct Proto ∧ FastGuarantees Proto ∧ Proto.HidingCompletion ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ (a : L) (v : X) Q, Q ∈ (T a).quorums → ∀ p q, p ∈ Q → q ∈ Q → p ≠ q →
        GoodCase (r := B a-1) Proto (topologyOf T) (correlationOf κ) Q q (.inl a) (.inr v) :=
  simpleRecovery_guarantees (topologyOf T) (correlationOf κ) B participants allP learners allL
    inv stable tick seed

end ModalDistribution.LowerBound.HBB4.UniversalRecovery.Simple
