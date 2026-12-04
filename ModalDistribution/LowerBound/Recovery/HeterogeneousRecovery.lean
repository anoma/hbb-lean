import ModalDistribution.LowerBound.Recovery.HeterogeneousRecoveryWitness

/-! # One frozen-recovery protocol for an arbitrary assignment of learner budgets

The original depth restriction uses `B a` at learner `a`, including zero.
The protocol's quorum-only honest single-proposal good witness has depth
`max 1 (B a) + 3`. No ordering or compatibility among learners' budgets
is assumed.
-/

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Concrete

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open FrozenRecovery.Concrete (GoodCase finiteCode)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

noncomputable def finiteBudgetCode (values : List V) (allV : ∀ a, a ∈ values) (B : V → Nat) : Code V :=
  {finiteCode values allV with budget := B}

def rankCeiling (B : V → Nat) (values : List V) : Nat :=
  values.foldr (fun a n => max (B a - 1) n) 0

theorem rank_le_ceiling {B : V → Nat} {values : List V} {a : V} (ha : a ∈ values) :
    B a - 1 ≤ rankCeiling B values := by
  induction values with
  | nil => cases ha
  | cons c vs ih =>
    change B a - 1 ≤ max (B c - 1) (rankCeiling B vs)
    rcases List.mem_cons.mp ha with rfl | h
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih h) (Nat.le_max_right ..)

theorem witness_depth (B : Nat) : ((B-1)+1)+3 = max 1 B + 3 := by omega

/-- The caller may use the weakest completion premise: environment preservation
on histories satisfying the constructed protocol's own local action rules. -/
theorem exists_protocol_of_executionStable (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (stable : ExecutionStable (finiteBudgetCode values allV B) T κ (rankCeiling B values))
    (tick : Local.Hiding.TickInvariant κ) (seed : ∃ M, Environment B T κ 0 M) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      Proto.Correct ∧ Proto.HidingCompletion ∧ Proto.env = Environment B T κ 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ (a v : V) (Q : Set P), Q ∈ (T a).quorums → ∀ p q, p ∈ Q → q ∈ Q → p ≠ q →
        GoodCase (r := B a-1) Proto T κ Q q a v := by
  classical
  let code := finiteBudgetCode values allV B
  let r := rankCeiling B values
  have bound (a : V) : code.rank a ≤ r := rank_le_ceiling (allV a)
  let proto := protocolOfExecutionStable code T κ r stable tick participants allP values allV
  refine ⟨proto,?_,hidingOfExecutionStable code T κ r stable tick participants allP values allV,
    rfl,fun _ hf => hf.1,?_⟩
  · refine ⟨?_,?_,?_⟩
    · intro M hb he a b v u hc hv hu
      exact agreement hb he.1 hc hv hu
    · intro M hb he hf a v hQ hU hO p hp
      exact Progress.livenessOne bound hb he.1 hf hQ hU hO hp
    · intro M hb he hf a b v hc hQ hv p hp
      exact Progress.livenessTwo bound hb he.1 hf hc hQ hv hp
  · intro a v Q hQ p q hp hq hne
    let ps := participants.filter (fun k => decide (k ∈ Q))
    have hps (k : P) : k ∈ ps ↔ k ∈ Q := by simp [ps,allP]
    exact goodCase_of_executionStable ps p q a v r code stable tick participants allP
      values allV seed (bound a) hps hQ hp hq hne

/-- Action-independent environment preservation suffices for every assignment
of natural-valued budgets. -/
theorem exists_protocol (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (stable : EnvStable B T κ 0)
    (tick : Local.Hiding.TickInvariant κ) (seed : ∃ M, Environment B T κ 0 M) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      Proto.Correct ∧ Proto.HidingCompletion ∧ Proto.env = Environment B T κ 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ (a v : V) (Q : Set P), Q ∈ (T a).quorums → ∀ p q, p ∈ Q → q ∈ Q → p ≠ q →
        GoodCase (r := B a-1) Proto T κ Q q a v :=
  exists_protocol_of_executionStable T κ B participants allP values allV
    (fun M hm Live H _ keep => stable M hm Live H keep) tick seed

/-- info: 'ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Concrete.exists_protocol'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_protocol

end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Concrete
