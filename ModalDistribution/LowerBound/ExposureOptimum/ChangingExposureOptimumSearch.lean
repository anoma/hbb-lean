import ModalDistribution.LowerBound.ExposureOptimum.ChangingExposureParameters
import ModalDistribution.LowerBound.SeedSearch.SeedOptimumSearch

/-! # Finite seed search for changing exposure rows

The candidate space is the original bounded normalization space. Acceptance
uses proposal provenance, original seed agreement, the finite continuation
kernel obligations, and every original protected target. These definitions
compute a finite search; correctness of the generated continuation protocol
and completeness against arbitrary original protocols are separate theorems.
-/

namespace ModalDistribution.LowerBound.ChangingExposureOptimumSearch

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open SeedHistoryFinite
open SeedOptimumSearch (assignments Output targetsCheck targetsCheck_spec)
open ChangingExposureParameters (Parameters parametersCheck parametersCheck_spec)
open TopologyDepth.Synthesis (Target)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

def accept (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (cap : Nat) (seeds : List (W P V)) : Bool :=
  match build seeds with
  | none => false
  | some F => parametersCheck F participants values learners bases table B &&
      targetsCheck participants values learners bases F cap

def Accepted (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (values learners : List V) (bases : V → List (List P))
    (cap : Nat) (seeds : List (W P V)) : Prop :=
  ∃ F, build seeds = some F ∧ Parameters T table B participants values learners bases F ∧
    ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget F cap x

theorem accept_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (cap : Nat) (seeds : List (W P V)) :
    accept participants values learners bases table B cap seeds = true ↔
      Accepted T table B participants values learners bases cap seeds := by
  cases built : build seeds with
  | none =>
    constructor
    · intro passed
      simp only [accept,built,Bool.false_eq_true] at passed
    · rintro ⟨F,hF,_⟩
      rw [built] at hF
      cases hF
  | some F =>
    simp only [accept,built,Bool.and_eq_true,
      parametersCheck_spec T participants allP values allV learners bases basis table B stable,
      targetsCheck_spec T participants allP values allV learners bases basis F cap]
    constructor
    · rintro ⟨parameters,targets⟩
      exact ⟨F,built,parameters,targets⟩
    · rintro ⟨G,eq,parameters,targets⟩
      have same : F = G := Option.some.inj (built.symm.trans eq)
      subst G
      exact ⟨parameters,targets⟩

def select (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (cap : Nat) : Option (List (W P V)) :=
  (assignments participants values learners bases cap).find?
    (accept participants values learners bases table B cap)

theorem select_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (cap : Nat) :
    (select participants values learners bases table B cap).isSome = true ↔
      ∃ seeds ∈ assignments participants values learners bases cap,
        Accepted T table B participants values learners bases cap seeds := by
  simp only [select,List.find?_isSome,
    accept_spec T participants allP values allV learners bases basis table B stable]

theorem select_sound (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    {cap : Nat} {seeds : List (W P V)}
    (selected : select participants values learners bases table B cap = some seeds) :
    seeds ∈ assignments participants values learners bases cap ∧
      Accepted T table B participants values learners bases cap seeds :=
  ⟨List.mem_of_find?_eq_some selected,
    (accept_spec T participants allP values allV learners bases basis table B stable cap seeds).mp
      (List.find?_some selected)⟩

def firstCap (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (bound : Nat) : Option Nat :=
  (List.range (bound+1)).find? fun cap =>
    (select participants values learners bases table B cap).isSome

def synthesize (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (bound : Nat) : Option (Output P V) :=
  match firstCap participants values learners bases table B bound with
  | none => none
  | some cap => match select participants values learners bases table B cap with
    | none => none
    | some seeds => match build seeds with
      | none => none
      | some F => some ⟨cap,seeds,F⟩

omit [Nonempty P] in
theorem synthesize_depth (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (bound : Nat) :
    (synthesize participants values learners bases table B bound).map Output.depth =
      firstCap participants values learners bases table B bound := by
  cases depth : firstCap participants values learners bases table B bound with
  | none => simp only [synthesize,depth,Option.map_none]
  | some cap =>
    have accepted := (List.find?_range_eq_some.mp depth).1
    cases picked : select participants values learners bases table B cap with
    | none => rw [picked] at accepted; cases accepted
    | some seeds =>
      have pass := List.find?_some picked
      cases built : build seeds with
      | none => simp only [accept,built,Bool.false_eq_true] at pass
      | some F => simp only [synthesize,depth,picked,built,Option.map_some]

theorem synthesize_sound (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (bound : Nat) {output : Output P V}
    (result : synthesize participants values learners bases table B bound = some output) :
    firstCap participants values learners bases table B bound = some output.depth ∧
      output.depth ≤ bound ∧ build output.seeds = some output.history ∧
      Parameters T table B participants values learners bases output.history ∧
      ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget output.history output.depth x := by
  cases depth : firstCap participants values learners bases table B bound with
  | none => simp only [synthesize,depth] at result; cases result
  | some cap =>
    cases picked : select participants values learners bases table B cap with
    | none => simp only [synthesize,depth,picked] at result; cases result
    | some seeds =>
      cases built : build seeds with
      | none => simp only [synthesize,depth,picked,built] at result; cases result
      | some F =>
        have same : (⟨cap,seeds,F⟩ : Output P V) = output := by
          simpa only [synthesize,depth,picked,built,Option.some.injEq] using result
        subst output
        obtain ⟨_,G,hG,parameters,targets⟩ :=
          select_sound T participants allP values allV learners bases basis table B stable picked
        have equal : F = G := Option.some.inj (built.symm.trans hG)
        subst G
        have small := List.mem_range.mp (List.find?_range_eq_some.mp depth).2.1
        dsimp only
        exact ⟨rfl,by omega,built,parameters,targets⟩

/-- info: 'ModalDistribution.LowerBound.ChangingExposureOptimumSearch.synthesize_sound'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms synthesize_sound

end ModalDistribution.LowerBound.ChangingExposureOptimumSearch
