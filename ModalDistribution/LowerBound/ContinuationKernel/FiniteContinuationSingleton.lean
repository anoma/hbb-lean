import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationChecks

/-! # Continuation guards when every payload is equal

Every represented node is safe in a subsingleton value type. The exact
successor coverage theorems show that all these nodes form a postfixed set,
so the computed kernel retains every one. This includes finite types with
zero or one value and does not require an inhabited value type.
-/

namespace ModalDistribution.LowerBound.FiniteContinuationSingleton

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open FiniteFrontierExtension FiniteContinuationKernel FiniteContinuationRepresentatives
open FiniteContinuationGuard FiniteContinuationReachability
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

abbrev Hist (P V : Type) := History P (signature V).EventType

def Represented (participants : List P) (A : Hist P V) (n : Node V) : Prop :=
  ∃ H, lookup participants A n.state = some H

omit [Nonempty P] in
theorem represented_mem (participants : List P) (values : List V) (allV : ∀ v, v ∈ values)
    (A : Hist P V) {n : Node V} (represented : Represented participants A n) :
    n ∈ nodes participants values A := by
  obtain ⟨H,found⟩ := represented
  obtain ⟨member,same⟩ := lookup_sound participants A found
  rw [← atHistory_eq participants A H n same]
  exact node_mem participants values A H member (allV _) (allV _)

omit [Nonempty P] in
theorem represented_successors (participants : List P) (allP : ∀ p, p ∈ participants)
    (values learners : List V) (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (A : Hist P V) {n : Node V} (represented : Represented participants A n) :
    ∀ target ∈ successors participants values learners bases table B A n,
      Represented participants A target := by
  obtain ⟨H,found⟩ := represented
  have member := (lookup_sound participants A found).1
  intro target edge
  simp only [successors,found] at edge
  rcases List.mem_append.mp edge with extension | normalization
  · obtain ⟨N,step,_,rfl⟩ :=
      (extensionNext_spec participants values bases table B A H _ _ target).mp extension
    exact next_covered participants allP A member step
  · obtain ⟨nonempty,live,_,kind⟩ :=
      (normalizationNext_spec participants learners bases table A H _ _ target).mp normalization
    have covered := normalized_representative participants allP A member nonempty live
    rcases kind with rfl | ⟨b,_,_,rfl⟩ <;> exact covered

variable [Subsingleton V]

theorem represented_check (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (A F : Hist P V) {n : Node V} (represented : Represented participants A n) :
    kernelCheck participants values learners bases table B A F n = true := by
  apply decide_eq_true
  apply FiniteSafetyKernel.greatest (nodes participants values A)
    (baseSafe participants values bases table B A F)
    (successors participants values learners bases table B A)
    (Represented participants A)
    (fun _ present => represented_mem participants values allV A present) _ n represented
  intro source present
  refine ⟨?_,represented_successors participants allP values learners bases table B A present⟩
  obtain ⟨H,found⟩ := present
  apply (baseSafe_spec T participants allP values allV bases basis table B stable A F found).mpr
  intro d hd a v label
  dsimp only
  exact fun _ _ => Subsingleton.elim _ _

theorem guarded (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (A F H : Hist P V) (initial : InitialAnchors A emptyHist H) (a v : V) :
    Guard participants values learners bases table B A F H a v :=
  represented_check T participants allP values allV learners bases basis table B stable A F
    (lookup_complete participants allP A H initial)

theorem checks (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (A F : Hist P V) :
    FiniteContinuationChecks.Checks T table B participants values learners bases A F := by
  constructor
  · intro H member live _ nonempty d hd a v _ b _
    dsimp only
    intro _ _ _ _ _
    exact guarded T participants allP values allV learners bases basis table B stable A F
      (normalized A H live) (normalized_initial (reps_initial participants A member) nonempty live) b v
  · intro H member live _ nonempty b _ v _ _ _ _
    exact guarded T participants allP values allV learners bases basis table B stable A F
      (normalized A H live) (normalized_initial (reps_initial participants A member) nonempty live) b v

/-- info: 'ModalDistribution.LowerBound.FiniteContinuationSingleton.checks' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checks

end ModalDistribution.LowerBound.FiniteContinuationSingleton
