import ModalDistribution.LowerBound.PayloadCutoff.FiniteUnaryCloneProtocol
import ModalDistribution.LowerBound.PayloadCutoff.SelectedPayloadDepth
import ModalDistribution.LowerBound.PayloadCutoff.SelectedUnaryProtocolExtraction

/-! # A finite payload threshold in the unchanged ambient protocol

The selected target list does not restrict free proposals, executions,
correctness, learner identifiers, or the exposure environment. The threshold
controls how many payloads need depth witnesses, with all other protocol
obligations quantified over the original ambient type.
-/

namespace ModalDistribution.LowerBound.SelectedPayloadCutoff

open FiniteUnaryProtocolExtraction (cutoff)

theorem fanBound_ge_succ (colors k : Nat) (positive : 1 ≤ colors) :
    k + 1 ≤ FiniteHomogeneousTriple.fanBound colors k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have step : FiniteHomogeneousTriple.fanBound colors k ≤
        colors * FiniteHomogeneousTriple.fanBound colors k := by
      simpa only [Nat.one_mul] using
        Nat.mul_le_mul_right (FiniteHomogeneousTriple.fanBound colors k) positive
    rw [FiniteHomogeneousTriple.fanBound]
    omega

theorem cutoff_ge_three (participants learners cap : Nat) : 3 ≤ cutoff participants learners cap := by
  let roots := FiniteUnaryProtocolExtraction.rootBound participants learners
  let nodes := FiniteUnaryExtraction.nodeBound participants roots cap
  let shapeCount := (FiniteUnaryDiagram.shapes participants learners nodes roots).length
  let colors := 2 ^ ((2 * nodes) * (2 * nodes))
  have positive : 1 ≤ colors := Nat.one_le_pow _ _ (by omega)
  have rows : 3 ≤ FiniteHomogeneousTriple.bound colors := by
    have enough := fanBound_ge_succ colors (colors + 1) positive
    unfold FiniteHomogeneousTriple.bound
    omega
  have shapes : 1 ≤ shapeCount := FiniteUnaryDiagram.shapes_positive participants learners nodes roots
  have count : FiniteHomogeneousTriple.bound colors ≤ shapeCount * FiniteHomogeneousTriple.bound colors := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (FiniteHomogeneousTriple.bound colors) shapes
  exact Nat.le_trans rows count

theorem two_distinct {V : Type} (payloads : List V) (distinct : payloads.Nodup)
    (long : 2 ≤ payloads.length) : ∃ a ∈ payloads, ∃ b ∈ payloads, a ≠ b := by
  cases payloads with
  | nil => simp only [List.length_nil] at long; omega
  | cons a rest =>
    cases rest with
    | nil => simp only [List.length_cons,List.length_nil] at long; omega
    | cons b rest =>
      refine ⟨a,List.mem_cons_self ..,b,List.mem_cons_of_mem _ (List.mem_cons_self ..),?_⟩
      intro equal
      exact (List.nodup_cons.mp distinct).1 (equal ▸ List.mem_cons_self ..)

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open TopologyDepth.Synthesis (Target Within)
open scoped Formula

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]

/-- A sufficiently large set of selected payload targets supplies one
protocol for all ambient payload targets at exactly the same cap. -/
theorem compiled
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners payloads : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) {cap : Nat}
    (realized : SelectedPayloadDepth.RealizableOn T (Environment B T (fromTable table) 0)
      learners payloads cap)
    (distinct : payloads.Nodup)
    (large : cutoff participants.length learners.length cap ≤ payloads.length) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧ Proto.HidingCompletion ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees Proto (fun a => a ∈ learners) ∧
      Proto.env = Environment B T (fromTable table) 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ x : Target T, x.learner ∈ learners →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within cap x M := by
  obtain ⟨v₀,_,v₁,_,different⟩ := two_distinct payloads distinct
    (Nat.le_trans (by decide : 2 ≤ 3) (Nat.le_trans (cutoff_ge_three ..) large))
  obtain ⟨F,families,normal,accepted,good,_,a,b,c,_,coherent⟩ :=
    SelectedUnaryProtocolExtraction.from_realizable T table B participants allP values allV learners
      payloads bases basis stable nonempty v₀ v₁ different realized distinct large
  obtain ⟨Proto,correct,hidden,fast,environment,network,targets⟩ :=
    FiniteUnaryCloneProtocol.compiled_of_coherent T table B participants allP values allV learners
      bases basis stable nonempty F v₀ cap families payloads good normal accepted coherent values
  exact ⟨Proto,correct,hidden,fast,environment,network,fun x member => targets x member (allV x.value)⟩

theorem full_of_selected
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners payloads : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) {cap : Nat}
    (realized : SelectedPayloadDepth.RealizableOn T (Environment B T (fromTable table) 0)
      learners payloads cap)
    (distinct : payloads.Nodup)
    (large : cutoff participants.length learners.length cap ≤ payloads.length) :
    SeedProtectedOptimum.RealizableOn T (Environment B T (fromTable table) 0) learners cap := by
  obtain ⟨Proto,correct,hidden,_,environment,network,targets⟩ :=
    compiled T table B participants allP values allV learners payloads bases basis stable nonempty
      realized distinct large
  exact ⟨Proto,correct,hidden,environment,network,targets⟩

theorem iff_full
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners payloads : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) (cap : Nat)
    (distinct : payloads.Nodup)
    (large : cutoff participants.length learners.length cap ≤ payloads.length) :
    SelectedPayloadDepth.RealizableOn T (Environment B T (fromTable table) 0) learners payloads cap ↔
      SeedProtectedOptimum.RealizableOn T (Environment B T (fromTable table) 0) learners cap :=
  ⟨fun realized => full_of_selected T table B participants allP values allV learners payloads bases basis
      stable nonempty realized distinct large,
    SelectedPayloadDepth.of_full T _ learners payloads⟩

omit [Nonempty P] [DecidableEq P] in
def testPayloads (participants learners cap : Nat) (values : List V) : List V :=
  (FiniteUnaryDiagram.distinct values).take (cutoff participants learners cap)

omit [Nonempty P] [DecidableEq P] in
theorem testPayloads_spec (participants learners cap : Nat) (values : List V)
    (allV : ∀ v, v ∈ values) :
    (testPayloads participants learners cap values).Nodup ∧
      (∀ v, v ∈ testPayloads participants learners cap values) ∨
    (testPayloads participants learners cap values).Nodup ∧
      cutoff participants learners cap ≤ (testPayloads participants learners cap values).length := by
  have distinct : (testPayloads participants learners cap values).Nodup :=
    List.Nodup.sublist (List.take_sublist ..) (FiniteUnaryDiagram.distinct_nodup values)
  by_cases large : cutoff participants learners cap ≤ (FiniteUnaryDiagram.distinct values).length
  · exact Or.inr ⟨distinct,by simpa only [testPayloads,List.length_take_of_le large] using Nat.le_refl _⟩
  · refine Or.inl ⟨distinct,?_⟩
    intro v
    rw [testPayloads,List.take_of_length_le (Nat.le_of_lt (Nat.lt_of_not_ge large))]
    exact (FiniteUnaryDiagram.mem_distinct v values).mpr (allV v)

/-- The runnable test list uses the threshold or all available payloads,
whichever is smaller. This covers empty and singleton ambient value types. -/
theorem testPayloads_iff_full
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) (cap : Nat) :
    SelectedPayloadDepth.RealizableOn T (Environment B T (fromTable table) 0) learners
      (testPayloads participants.length learners.length cap values) cap ↔
      SeedProtectedOptimum.RealizableOn T (Environment B T (fromTable table) 0) learners cap := by
  rcases testPayloads_spec participants.length learners.length cap values allV with ⟨_,covers⟩ | ⟨distinct,large⟩
  · exact SelectedPayloadDepth.iff_full T _ learners _ covers cap
  · exact iff_full T table B participants allP values allV learners _ bases basis stable nonempty cap distinct large

/-- info: 'ModalDistribution.LowerBound.SelectedPayloadCutoff.iff_full' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms iff_full

/-- info: 'ModalDistribution.LowerBound.SelectedPayloadCutoff.testPayloads_iff_full' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms testPayloads_iff_full

end ModalDistribution.LowerBound.SelectedPayloadCutoff
