import ModalDistribution.LowerBound.PayloadCutoff.SelectedUnarySeedFamilies
import ModalDistribution.LowerBound.PayloadCutoff.FiniteUnaryProtocolExtraction

/-! # Coherent prototypes from a large selected target set

The hypothesis scores only the explicitly supplied payload list. No target
witness is assumed outside that list. The extracted common seed retains the
original full ambient environment and completion obligations.
-/

namespace ModalDistribution.LowerBound.SelectedUnaryProtocolExtraction

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open ChangingExposureParameters (Parameters)
open UnarySeedFamilies (Family Spec keys)
open FiniteUnaryProtocolExtraction (rootBound cutoff select CoherentTriple)

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]

abbrev Hist (P V : Type) := History P (signature V).EventType

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem cutoff_positive (participants learners cap : Nat) : 0 < cutoff participants learners cap := by
  unfold cutoff FiniteUnaryExtraction.cutoff FiniteSlotCloning.extractionBound
  exact Nat.mul_pos (FiniteUnaryDiagram.shapes_positive ..)
    (FiniteHomogeneousTriple.fanBound_positive ..)

omit [Nonempty P] in
theorem select_complete (T : Topology (signature V) P) (F : Hist P V)
    (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V)
    (bases : V → List (List P)) (reference : V) (cap : Nat)
    (families : V → Family P V (keys participants learners bases reference))
    (payloads : List V) (good : ∀ v ∈ payloads, Spec T F learners cap v (families v))
    (distinct : payloads.Nodup)
    (large : cutoff participants.length learners.length cap ≤ payloads.length) :
    ∃ a b c, select participants learners bases reference cap families payloads = some (a,b,c) ∧
      CoherentTriple participants learners bases reference cap families payloads a b c := by
  obtain ⟨⟨a,b,c⟩,found⟩ := FiniteUnaryExtraction.select_complete participants allP learners
    (rootBound participants.length learners.length) cap
    (fun v => (families v).history) (fun v => (families v).roots) payloads distinct
    (fun v member => (good v member).covers)
    (fun v _ => (families v).roots_length ▸ UnarySeedFamilies.keys_length participants learners bases reference)
    (fun v member => (good v member).honest) (fun v member => (good v member).depth)
    (fun v member w present a u label => ((good v member).clean.2 w present a u label).1) large
  exact ⟨a,b,c,found,FiniteUnaryProtocolExtraction.select_sound participants learners bases reference
    cap families payloads found⟩

theorem from_realizable
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners payloads : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (v₀ v₁ : V) (different : v₀ ≠ v₁) {cap : Nat}
    (realized : SelectedPayloadDepth.RealizableOn T (Environment B T (fromTable table) 0)
      learners payloads cap)
    (distinct : payloads.Nodup)
    (large : cutoff participants.length learners.length cap ≤ payloads.length) :
    ∃ F : Hist P V, ∃ families : V → Family P V (keys participants learners bases v₀),
      GuardedLearnerFast.Compiler.NormalizedSeed F ∧
      Parameters T table B participants values learners bases F ∧
      (∀ v ∈ payloads, Spec T F learners cap v (families v)) ∧
      (∀ v u, GuardedLearnerFast.Compiler.NormalizedSeed
        (unionHist (families v).history (families u).history) ∧
        Parameters T table B participants values learners bases
          (unionHist (families v).history (families u).history)) ∧
      ∃ a b c, select participants learners bases v₀ cap families payloads = some (a,b,c) ∧
        CoherentTriple participants learners bases v₀ cap families payloads a b c := by
  have inhabited : ∃ v, v ∈ payloads := by
    have positive := Nat.lt_of_lt_of_le (cutoff_positive participants.length learners.length cap) large
    cases payloads with
    | nil => exact (Nat.lt_irrefl 0 positive).elim
    | cons v rest => exact ⟨v,List.mem_cons_self ..⟩
  obtain ⟨F,families,normal,parameters,good,pairs⟩ :=
    SelectedUnarySeedFamilies.from_realizable T table B participants allP values allV learners payloads
      inhabited bases basis stable nonempty v₀ v₁ different realized
  exact ⟨F,families,normal,parameters,good,pairs,
    select_complete T F participants allP learners bases v₀ cap families payloads good distinct large⟩

/-- info: 'ModalDistribution.LowerBound.SelectedUnaryProtocolExtraction.from_realizable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms from_realizable

end ModalDistribution.LowerBound.SelectedUnaryProtocolExtraction
