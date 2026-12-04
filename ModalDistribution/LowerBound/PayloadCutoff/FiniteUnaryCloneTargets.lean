import ModalDistribution.LowerBound.PayloadCutoff.FiniteUnaryCopies

/-! # Original good-case targets served by a unary copy

Only the target's payload field is changed. The learner, entire quorum,
designated deliverer, original one-proposal condition and depth cap are
preserved by the checked factored syntax transport.
-/

namespace ModalDistribution.LowerBound.FiniteUnaryCloneTargets

open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature)
open FiniteUnaryDiagram
open FiniteUnaryCopies (Clone)
open TopologyDepth.Synthesis (Target)
open HBB4.HeterogeneousRecovery.Concrete (LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open ChangingExposureParameters (Parameters)

variable {P V : Type} [DecidableEq P] [DecidableEq V]

def revalue {T : Topology (signature V) P} (target : Target T) (value : V) : Target T :=
  ⟨target.learner,value,target.quorum,target.quorum_ok,target.deliverer,target.member,target.other⟩

theorem serves {source target : H P V} {sourceValue : V}
    (copy : Clone source target sourceValue) (T : Topology (signature V) P)
    (learners : List V) (cap : Nat)
    (old : ∀ x : Target T, x.learner ∈ learners → x.value = sourceValue →
      SeedReady.SeedTarget source cap x) :
    ∀ x : Target T, x.learner ∈ learners → x.value = copy.value →
      SeedReady.SeedTarget copy.history cap x := by
  intro x learner value
  have sourceTarget := old (revalue x sourceValue) learner rfl
  have transported := FiniteSeedAcceptanceTransport.seed_target copy.lists copy.events copy.payload
    (FactoredSeedGeometry.image_members copy.lists copy.events copy.payload source) sourceTarget
  have equal : PayloadSeedTransport.target copy.payload (revalue x sourceValue) = x := by
    unfold PayloadSeedTransport.target revalue
    rw [copy.payload_value,← value]
  exact equal ▸ transported

theorem full_input {source target : H P V} {sourceValue : V}
    (copy : Clone source target sourceValue) (old : SeedReady.SeedInput source) :
    SeedReady.SeedInput copy.history :=
  FiniteSeedAcceptanceTransport.full_input copy.lists copy.events copy.payload
    (FactoredSeedGeometry.image_members copy.lists copy.events copy.payload source) old

variable [Nonempty P]

theorem parameters {source target : H P V} {sourceValue : V}
    (copy : Clone source target sourceValue)
    (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (normal : GuardedLearnerFast.Compiler.NormalizedSeed source)
    (accepted : Parameters T table B participants values learners bases source) :
    Parameters T table B participants values learners bases copy.history :=
  FiniteSeedAcceptanceTransport.parameters copy.lists copy.events copy.payload T table B
    participants allP values allV learners bases basis stable source copy.history
    (FactoredSeedGeometry.image_members copy.lists copy.events copy.payload source) normal accepted

/-- info: 'ModalDistribution.LowerBound.FiniteUnaryCloneTargets.serves' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms serves

end ModalDistribution.LowerBound.FiniteUnaryCloneTargets
