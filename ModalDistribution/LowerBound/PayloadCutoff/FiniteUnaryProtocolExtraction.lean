import ModalDistribution.LowerBound.PayloadCutoff.UnarySeedFamilies
import ModalDistribution.LowerBound.PayloadCutoff.FiniteUnaryExtraction

/-! # Coherent unary prototypes extracted from an original protocol

The bound below applies to arbitrary original realizability, with the
original exposure table, budgets, protected learners, and depth cap. The
extracted histories have executable finite diagram codes and come from one
accepted seed. In particular every extracted pair has the original finite
continuation parameters on its own anchors. This theorem extracts prototypes;
it does not yet extend the protocol to additional payloads.
-/

namespace ModalDistribution.LowerBound.FiniteUnaryProtocolExtraction

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open ChangingExposureParameters (Parameters)
open SeedProtectedOptimum (RealizableOn)
open UnarySeedFamilies (Family Spec keys targetCount)

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]

abbrev Hist (P V : Type) := History P (signature V).EventType

def rootBound (participantCount learnerCount : Nat) : Nat :=
  targetCount participantCount learnerCount

def nodeBound (participantCount learnerCount cap : Nat) : Nat :=
  FiniteUnaryExtraction.nodeBound participantCount (rootBound participantCount learnerCount) cap

def cutoff (participantCount learnerCount cap : Nat) : Nat :=
  FiniteUnaryExtraction.cutoff participantCount learnerCount
    (rootBound participantCount learnerCount) cap

def select (participants : List P) (learners : List V) (bases : V → List (List P))
    (reference : V) (cap : Nat)
    (families : V → Family P V (keys participants learners bases reference))
    (payloads : List V) : Option (V × V × V) :=
  FiniteUnaryExtraction.select participants learners
    (rootBound participants.length learners.length) cap
    (fun v => (families v).history) (fun v => (families v).roots) payloads

def CoherentTriple (participants : List P) (learners : List V) (bases : V → List (List P))
    (reference : V) (cap : Nat)
    (families : V → Family P V (keys participants learners bases reference))
    (payloads : List V) (a b c : V) : Prop :=
  let N := nodeBound participants.length learners.length cap
  a ∈ payloads ∧ b ∈ payloads ∧ c ∈ payloads ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    FiniteUnaryDiagram.encode participants learners (families a).history (families a).roots =
      FiniteUnaryDiagram.encode participants learners (families b).history (families b).roots ∧
    FiniteUnaryDiagram.encode participants learners (families a).history (families a).roots =
      FiniteUnaryDiagram.encode participants learners (families c).history (families c).roots ∧
    FiniteSlotCloning.Coherent (FiniteUnaryDiagram.slots N)
      (FiniteUnaryDiagram.token N (families a).history)
      (FiniteUnaryDiagram.token N (families b).history)
      (FiniteUnaryDiagram.token N (families c).history)

omit [Nonempty P] in
theorem select_sound (participants : List P) (learners : List V) (bases : V → List (List P))
    (reference : V) (cap : Nat)
    (families : V → Family P V (keys participants learners bases reference))
    (payloads : List V) {a b c : V}
    (found : select participants learners bases reference cap families payloads = some (a,b,c)) :
    CoherentTriple participants learners bases reference cap families payloads a b c :=
  FiniteUnaryExtraction.select_sound participants learners
    (rootBound participants.length learners.length) cap
    (fun v => (families v).history) (fun v => (families v).roots) payloads found

omit [Nonempty P] in
theorem select_complete (T : Topology (signature V) P) (F : Hist P V)
    (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V)
    (bases : V → List (List P)) (reference : V) (cap : Nat)
    (families : V → Family P V (keys participants learners bases reference))
    (good : ∀ v, Spec T F learners cap v (families v))
    (payloads : List V) (distinct : payloads.Nodup)
    (large : cutoff participants.length learners.length cap ≤ payloads.length) :
    ∃ a b c, select participants learners bases reference cap families payloads = some (a,b,c) ∧
      CoherentTriple participants learners bases reference cap families payloads a b c := by
  obtain ⟨⟨a,b,c⟩,found⟩ := FiniteUnaryExtraction.select_complete participants allP learners
    (rootBound participants.length learners.length) cap
    (fun v => (families v).history) (fun v => (families v).roots) payloads distinct
    (fun v _ => (good v).covers)
    (fun v _ => (families v).roots_length ▸ UnarySeedFamilies.keys_length participants learners bases reference)
    (fun v _ => (good v).honest) (fun v _ => (good v).depth)
    (fun v _ w member a u label => ((good v).clean.2 w member a u label).1) large
  exact ⟨a,b,c,found,select_sound participants learners bases reference cap families payloads found⟩

/-- Arbitrary original feasibility at a sufficiently large finite payload
set yields actual pair-compatible unary histories with a cloneable equality
matrix. The equality matrix includes auxiliary labels and exact predecessor
list identities; no raw-list-length bound is assumed. -/
theorem from_realizable
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (v₀ v₁ : V) (different : v₀ ≠ v₁) {cap : Nat}
    (realized : RealizableOn T (Environment B T (fromTable table) 0) learners cap)
    (payloads : List V) (distinct : payloads.Nodup)
    (large : cutoff participants.length learners.length cap ≤ payloads.length) :
    ∃ F : Hist P V, ∃ families : V → Family P V (keys participants learners bases v₀),
      GuardedLearnerFast.Compiler.NormalizedSeed F ∧
      Parameters T table B participants values learners bases F ∧
      (∀ v, Spec T F learners cap v (families v)) ∧
      (∀ v u, GuardedLearnerFast.Compiler.NormalizedSeed
        (unionHist (families v).history (families u).history) ∧
        Parameters T table B participants values learners bases
          (unionHist (families v).history (families u).history)) ∧
      ∃ a b c, select participants learners bases v₀ cap families payloads = some (a,b,c) ∧
        CoherentTriple participants learners bases v₀ cap families payloads a b c := by
  obtain ⟨F,families,normal,parameters,good,pairs⟩ :=
    UnarySeedFamilies.from_realizable T table B participants allP values allV learners bases basis
      stable nonempty v₀ v₁ different realized
  exact ⟨F,families,normal,parameters,good,pairs,
    select_complete T F participants allP learners bases v₀ cap families good payloads distinct large⟩

/-- info: 'ModalDistribution.LowerBound.FiniteUnaryProtocolExtraction.from_realizable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms from_realizable

end ModalDistribution.LowerBound.FiniteUnaryProtocolExtraction
