import ModalDistribution.LowerBound.SeedOptimumSearch
import ModalDistribution.LowerBound.SeedClassScopedExecutable
import ModalDistribution.LowerBound.SeedClassScopedTargets

/-! # Executable finite search with fixed protected and active rows

The candidate syntax is the same finite normalization space used by the
constant-total search. Acceptance checks class-local proposal provenance and original global
agreement, including early deliveries at uncoded learners. No search
over protocols or unbounded histories occurs in these definitions.
-/

namespace ModalDistribution.LowerBound.SeedClassScopedOptimumSearch

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open SeedHistoryFinite
open SeedOptimumSearch (assignments Output targetsCheck targetsCheck_spec)
open SeedClass (Code)
open SeedClass.Scoped.Executable (parametersCheck parametersCheck_spec)
open TopologyDepth.Synthesis (Target Within)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

def accept (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (code : Code V) (cap : Nat) (seeds : List (W P V)) : Bool :=
  match build seeds with
  | none => false
  | some F => parametersCheck F participants values learners bases table B code &&
      targetsCheck participants values learners bases F cap

def Accepted (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (code : Code V) (participants : List P) (values learners : List V)
    (cap : Nat) (seeds : List (W P V)) : Prop :=
  ∃ F, build seeds = some F ∧ SeedClass.SeedInput F (fun a => a ∈ learners) code ∧
    SeedClass.OriginalSeedAgreement F T κ B ∧
    ExposureSeedFiniteTest.Checks F participants values learners T κ B ∧
    ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget F cap x

theorem accept_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (code : Code V) (cap : Nat) (seeds : List (W P V)) :
    accept participants values learners bases table B code cap seeds = true ↔
      Accepted T (fromTable table) B code participants values learners cap seeds := by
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
    · rintro ⟨⟨input,agreement,checks⟩,targets⟩
      exact ⟨F,built,input,agreement,checks,targets⟩
    · rintro ⟨G,eq,input,agreement,checks,targets⟩
      have same : F = G := Option.some.inj (built.symm.trans eq)
      subst G
      exact ⟨⟨input,agreement,checks⟩,targets⟩

def select (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (code : Code V) (cap : Nat) : Option (List (W P V)) :=
  (assignments participants values learners bases cap).find?
    (accept participants values learners bases table B code cap)

theorem select_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (code : Code V) (cap : Nat) :
    (select participants values learners bases table B code cap).isSome = true ↔
      ∃ seeds ∈ assignments participants values learners bases cap,
        Accepted T (fromTable table) B code participants values learners cap seeds := by
  simp only [select,List.find?_isSome,
    accept_spec T participants allP values allV learners bases basis table B stable]

theorem select_sound (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (code : Code V) {cap : Nat} {seeds : List (W P V)}
    (selected : select participants values learners bases table B code cap = some seeds) :
    seeds ∈ assignments participants values learners bases cap ∧
      Accepted T (fromTable table) B code participants values learners cap seeds :=
  ⟨List.mem_of_find?_eq_some selected,
    (accept_spec T participants allP values allV learners bases basis table B stable code cap seeds).mp
      (List.find?_some selected)⟩

def firstCap (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (code : Code V) (bound : Nat) : Option Nat :=
  (List.range (bound+1)).find? fun cap =>
    (select participants values learners bases table B code cap).isSome

def synthesize (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (code : Code V) (bound : Nat) : Option (Output P V) :=
  match firstCap participants values learners bases table B code bound with
  | none => none
  | some cap => match select participants values learners bases table B code cap with
    | none => none
    | some seeds => match build seeds with
      | none => none
      | some F => some ⟨cap,seeds,F⟩

omit [Nonempty P] in
theorem synthesize_depth (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (code : Code V) (bound : Nat) :
    (synthesize participants values learners bases table B code bound).map Output.depth =
      firstCap participants values learners bases table B code bound := by
  cases depth : firstCap participants values learners bases table B code bound with
  | none => simp only [synthesize,depth,Option.map_none]
  | some cap =>
    have accepted := (List.find?_range_eq_some.mp depth).1
    cases picked : select participants values learners bases table B code cap with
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
    (code : Code V) (bound : Nat) {output : Output P V}
    (result : synthesize participants values learners bases table B code bound = some output) :
    firstCap participants values learners bases table B code bound = some output.depth ∧
      output.depth ≤ bound ∧ build output.seeds = some output.history ∧
      SeedClass.SeedInput output.history (fun a => a ∈ learners) code ∧
      SeedClass.OriginalSeedAgreement output.history T (fromTable table) B ∧
      ExposureSeedFiniteTest.Checks output.history participants values learners T (fromTable table) B ∧
      ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget output.history output.depth x := by
  cases depth : firstCap participants values learners bases table B code bound with
  | none => simp only [synthesize,depth] at result; cases result
  | some cap =>
    cases picked : select participants values learners bases table B code cap with
    | none => simp only [synthesize,depth,picked] at result; cases result
    | some seeds =>
      cases built : build seeds with
      | none => simp only [synthesize,depth,picked,built] at result; cases result
      | some F =>
        have same : (⟨cap,seeds,F⟩ : Output P V) = output := by
          simpa only [synthesize,depth,picked,built,Option.some.injEq] using result
        subst output
        obtain ⟨_,G,hG,input,agreement,checks,targets⟩ :=
          select_sound T participants allP values allV learners bases basis table B stable code picked
        have equal : F = G := Option.some.inj (built.symm.trans hG)
        subst G
        have small := List.mem_range.mp (List.find?_range_eq_some.mp depth).2.1
        dsimp only
        exact ⟨rfl,by omega,built,input,agreement,checks,targets⟩

/-- The class code and finite seed history determine runnable local rules. -/
def perform (output : Output P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (code : Code V)
    (past : H P V) (p : P) (event : (signature V).EventType) : Option (H P V) :=
  SeedClass.Executable.perform output.history participants values learners bases table B code past p event

/-- info: 'ModalDistribution.LowerBound.SeedClassScopedOptimumSearch.synthesize_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms synthesize_sound

end ModalDistribution.LowerBound.SeedClassScopedOptimumSearch
