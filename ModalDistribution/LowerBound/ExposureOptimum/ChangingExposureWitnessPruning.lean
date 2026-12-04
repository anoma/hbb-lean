import ModalDistribution.LowerBound.SeedSearch.SeedWitnessPruning
import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerRecoveryCompiler
import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationChecksNecessary

/-! # Pruning changing-exposure seeds to unary target cones

The executable search can accept unused seed cones. Selecting one actual
witness for each target removes those cones. Relevant slow decisions in the
remaining history have exactly their delivered proposal value, and all
original continuation conditions are re-established through the already
checked explicit compiler.
-/

namespace ModalDistribution.LowerBound.ChangingExposureWitnessPruning

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open HonestExposureProvenance (EmptyRelated SeedInput)
open ChangingExposureParameters (Parameters)
open GuardedLearnerRecovery.Compiler (NormalizedSeed)
open SeedHistoryFinite (W H)
open SeedWitnessPruning (prune subset selected_mem selected_witness built permissions targets)
open TopologyDepth.Synthesis (Target)
open scoped Formula PreHistory

variable {P V : Type}

/-- Only a source row related at the empty history to a protected learner
requires unary proposal provenance. Learner identifiers remain unchanged. -/
def UnaryRelevant (κ : Correlation (signature V) P) (F : H P V) (learners : List V) : Prop :=
  ∀ d ∈ F.val, ∀ a u, d.event = .some ⟨.deliverSlow,[a,u]⟩ →
    (∃ b ∈ learners, EmptyRelated κ a b) →
    ∀ s ∈ cone d, ∀ z, s.event = .some ⟨.propose,[z]⟩ → z = u

variable [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (W P V) := ExposureSeedFiniteTest.Executable.worldDecidableEq

 theorem input (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (F : H P V) (cap : Nat)
    (κ : Correlation (signature V) P)
    (original : SeedInput κ F (fun a => a ∈ learners)) :
    SeedInput κ (prune participants values learners bases F cap) (fun a => a ∈ learners) :=
  fun d hd => original d (subset participants values learners bases F cap d hd)

 theorem unary (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (F : H P V) (cap : Nat)
    (κ : Correlation (signature V) P)
    (original : SeedInput κ F (fun a => a ∈ learners)) :
    UnaryRelevant κ (prune participants values learners bases F cap) learners := by
  intro d hd a u label relevant s sd v sl
  obtain ⟨root,listed,dr⟩ := (SeedHistoryFinite.build_sound
    (built participants values learners bases F cap)).1 d |>.mp hd
  have rootF := selected_mem participants values learners bases F cap listed
  obtain ⟨k,_,_,_,_,_,_,_,p,_,_,one⟩ :=
    selected_witness participants allP values allV learners bases F cap listed
  have within (w : W P V) (wd : w ∈ cone d) : w ∈ cone root := by
    rcases mem_cone.mp dr with rfl | before
    · exact wd
    · rcases mem_cone.mp wd with rfl | prior
      · exact mem_cone.mpr (Or.inr before)
      · exact mem_cone.mpr (Or.inr ((F.time_hered rootF).trans d.time
          ⟨d.place,d.event,before⟩ w prior))
  have dF := subset participants values learners bases F cap d hd
  obtain ⟨t,td,tl⟩ := original d dF a u label relevant
  have same : s = t := (one s (within s sd) v sl).trans
    (one t (within t (mem_cone.mpr (Or.inr td))) u tl).symm
  subst s
  simpa using congrArg Signature.Event.args (MaybeEvent.some.inj (sl.symm.trans tl))

 theorem normalized (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (F : H P V) (cap : Nat) (normal : NormalizedSeed F) :
    NormalizedSeed (prune participants values learners bases F cap) :=
  fun w hw => normal w (subset participants values learners bases F cap w hw)

variable [Nonempty P]

/-- Pruning changes neither the objective nor the input environment. The
continuation checks follow from a concrete already-correct protocol, without
an added acceptance hypothesis or an unknown optimizer. -/
theorem conditions (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (F : H P V) (cap : Nat) (normal : NormalizedSeed F)
    (parameters : Parameters T table B participants values learners bases F)
    (serves : ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget F cap x) :
    let G := prune participants values learners bases F cap
    NormalizedSeed G ∧ Parameters T table B participants values learners bases G ∧
      UnaryRelevant (fromTable table) G learners ∧
      ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget G cap x := by
  let cfg := GuardedLearnerRecovery.Compiler.config F T participants values allV learners bases table B
  let h := GuardedLearnerRecovery.Compiler.assumptions F T participants allP values allV learners
    bases basis table B stable normal parameters
  let Proto := GuardedLearnerRecovery.protocol h
  have correct := GuardedLearnerRecovery.protocol_correct h parameters.2.1
  have hide := GuardedLearnerRecovery.protocol_hiding h
  let G := prune participants values learners bases F cap
  have permitted := permissions Proto T (fromTable table) participants values learners bases F cap
    (GuardedLearnerRecovery.protocol_preserves_seed h)
  have anchors := InitialContinuationAnchors.permissions Proto T (fromTable table)
    participants values G permitted
  have agreement := SeedClass.originalSeedAgreement_of_extension Proto T (fromTable table) B
    correct.1 rfl G permitted
  have checks := FiniteContinuationChecks.checks_of_protocol Proto T participants allP values allV
    learners bases basis table B stable (InitialContinuationAnchors.anchors participants values G) G
    (InitialContinuationAnchors.seed_subset participants values G) anchors rfl correct hide
  exact ⟨normalized participants values learners bases F cap normal,
    ⟨input participants values learners bases F cap (fromTable table) parameters.1,agreement,checks⟩,
    unary participants allP values allV learners bases F cap (fromTable table) parameters.1,
    targets T participants allP values allV learners bases basis F cap serves⟩

/-- info: 'ModalDistribution.LowerBound.ChangingExposureWitnessPruning.conditions'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conditions

end ModalDistribution.LowerBound.ChangingExposureWitnessPruning
