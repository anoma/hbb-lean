import ModalDistribution.LowerBound.SeedHistoryFinite
import ModalDistribution.LowerBound.SeedTargetEnumeration

/-! # Finite search for seed-ready parameters and target depth

Every search space is an explicit finite list. A candidate assignment is
parsed as a hereditary seed history, checked against the exact seed compiler
conditions, and checked for all protected targets including quorum supersets.
The output supplies both the depth and the finite parameters of the runnable
local rules. Completeness is isolated from soundness so that normalization of
an arbitrary original protocol can be connected without a decision oracle.
-/

namespace ModalDistribution.LowerBound.SeedOptimumSearch

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open SeedHistoryFinite
open SeedTargetEnumeration (Key enumerate target Matches)
open SeedReady.Executable (parametersCheck parametersCheck_spec)
open TopologyDepth.Synthesis (Target Within Realizable)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

def targetsCheck (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (F : H P V) (cap : Nat) : Bool :=
  (enumerate participants values learners bases).all
    (SeedTargetEnumeration.seedTargetCheck participants values F cap)

theorem targetsCheck_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases) (F : H P V) (cap : Nat) :
    targetsCheck participants values learners bases F cap = true ↔
      ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget F cap x := by
  rw [targetsCheck,List.all_eq_true]
  constructor
  · intro check x member
    obtain ⟨k,hk,matching⟩ := SeedTargetEnumeration.enumerate_complete T bases basis
      participants allP values allV learners x member
    have eligible := SeedTargetEnumeration.enumerate_eligible T bases basis participants values learners hk
    have found := (SeedTargetEnumeration.seedTargetCheck_spec participants allP values allV F T
      cap k eligible).mp (check k hk)
    rwa [SeedTargetEnumeration.target_eq matching eligible] at found
  · intro all k hk
    have eligible := SeedTargetEnumeration.enumerate_eligible T bases basis participants values learners hk
    apply (SeedTargetEnumeration.seedTargetCheck_spec participants allP values allV F T cap k eligible).mpr
    exact all (target T k eligible) (SeedTargetEnumeration.enumerate_learner participants values learners bases hk)

def accept (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (cap : Nat) (seeds : List (W P V)) : Bool :=
  match build seeds with
  | none => false
  | some F => parametersCheck F participants values learners bases table B &&
      targetsCheck participants values learners bases F cap

def Accepted (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (values learners : List V) (cap : Nat) (seeds : List (W P V)) : Prop :=
  ∃ F, build seeds = some F ∧ SeedReady.SeedInput F ∧ SeedReady.SeedAgreement F T κ B ∧
    ExposureSeedFiniteTest.Checks F participants values learners T κ B ∧
    ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget F cap x

theorem accept_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (cap : Nat) (seeds : List (W P V)) :
    accept participants values learners bases table B cap seeds = true ↔
      Accepted T (fromTable table) B participants values learners cap seeds := by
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

def assignments (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (cap : Nat) : List (List (W P V)) :=
  boundedAssignments participants values (enumerate participants values learners bases).length cap

def select (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (cap : Nat) :
    Option (List (W P V)) :=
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
        Accepted T (fromTable table) B participants values learners cap seeds := by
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
      Accepted T (fromTable table) B participants values learners cap seeds :=
  ⟨List.mem_of_find?_eq_some selected,
    (accept_spec T participants allP values allV learners bases basis table B stable cap seeds).mp
      (List.find?_some selected)⟩

/-- Accepted parameters yield one original protocol serving every target.
The value list is also the protected learner list here. -/
theorem accepted_realizable (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (anchor : V)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (total : ∀ p h a b, fromTable table p h a b)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    {cap : Nat} {seeds : List (W P V)}
    (accepted : Accepted T (fromTable table) B participants values values cap seeds) :
    Realizable (Environment B T (fromTable table) 0) (Within (T := T) cap) := by
  obtain ⟨F,_,input,agreement,checks,targets⟩ := accepted
  let Proto := SeedReady.protocol F T (fromTable table) B participants allP values allV values anchor
    (ExposureProfileEnvironment.table_exposure table) stable total checks input
  have correct := SeedReady.protocol_correct F T (fromTable table) B participants allP values allV
    values anchor (ExposureProfileEnvironment.table_exposure table) stable total checks input agreement
  have all : (fun a : V => a ∈ values) = Set.univ := by
    funext a
    exact propext ⟨fun _ => trivial,fun _ => allV a⟩
  refine ⟨Proto,HBB4.Local.correct_of_correctOn_univ (all ▸ correct),
    SeedReady.protocol_hiding F T (fromTable table) B participants allP values allV values anchor
      (ExposureProfileEnvironment.table_exposure table) stable total checks input,
    rfl,fun _ fair => fair.1,?_⟩
  intro x
  exact SeedReady.seed_target_attained F T (fromTable table) B participants allP values allV values
    anchor (ExposureProfileEnvironment.table_exposure table) stable total checks input nonempty
    (targets x (allV x.learner))

/-- The first accepted depth; each acceptance test is a terminating finite
search over syntax assignments and finite compiler predicates. -/
def firstCap (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (bound : Nat) : Option Nat :=
  (List.range (bound+1)).find? fun cap => (select participants values learners bases table B cap).isSome

structure Output (P V : Type) where
  depth : Nat
  seeds : List (W P V)
  history : H P V

def synthesize (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (bound : Nat) :
    Option (Output P V) :=
  match firstCap participants values learners bases table B bound with
  | none => none
  | some cap => match select participants values learners bases table B cap with
    | none => none
    | some seeds => match build seeds with
      | none => none
      | some F => some ⟨cap,seeds,F⟩

omit [Nonempty P] in
/-- A successful depth search always returns its concrete seed history; the
two later failure branches in `synthesize` are unreachable. -/
theorem synthesize_depth (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (bound : Nat) :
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
      SeedReady.SeedInput output.history ∧ SeedReady.SeedAgreement output.history T (fromTable table) B ∧
      ExposureSeedFiniteTest.Checks output.history participants values learners T (fromTable table) B ∧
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
        obtain ⟨_,G,hG,input,agreement,checks,targets⟩ :=
          select_sound T participants allP values allV learners bases basis table B stable picked
        have equal : F = G := Option.some.inj (built.symm.trans hG)
        subst G
        have small := List.mem_range.mp (List.find?_range_eq_some.mp depth).2.1
        dsimp only
        exact ⟨rfl,by omega,built,input,agreement,checks,targets⟩

/-- Execute an action using the synthesized finite seed parameters. -/
def perform (output : Output P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (anchor : V)
    (past : H P V) (p : P) (event : (signature V).EventType) : Option (H P V) :=
  SeedReady.Executable.perform output.history participants values learners bases table B anchor past p event

/-- Completeness requires normalization of arbitrary original witnesses into
the explicit candidate list. It is a mathematical premise, never an oracle
used by `select`, `firstCap`, `synthesize`, or `perform`. -/
def Complete (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (values : List V) (bases : V → List (List P)) : Prop :=
  ∀ cap, Realizable (Environment B T κ 0) (Within (T := T) cap) →
    ∃ seeds ∈ assignments participants values values bases cap,
      Accepted T κ B participants values values cap seeds

theorem select_iff_realizable (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (anchor : V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (total : ∀ p h a b, fromTable table p h a b)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (complete : Complete T (fromTable table) B participants values bases) (cap : Nat) :
    (select participants values values bases table B cap).isSome = true ↔
      Realizable (Environment B T (fromTable table) 0) (Within (T := T) cap) := by
  rw [select_spec T participants allP values allV values bases basis table B stable]
  exact ⟨fun ⟨_,_,accepted⟩ => accepted_realizable T participants allP values allV anchor table B
    stable total nonempty accepted,complete cap⟩

theorem firstCap_eq_original (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (anchor : V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (total : ∀ p h a b, fromTable table p h a b)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (complete : Complete T (fromTable table) B participants values bases) (bound : Nat) :
    firstCap participants values values bases table B bound =
      TopologyDepth.Synthesis.first (Environment B T (fromTable table) 0) T bound := by
  classical
  unfold firstCap TopologyDepth.Synthesis.first
  congr 1
  funext cap
  have same := (select_iff_realizable T participants allP values allV anchor bases basis table B
    stable total nonempty complete cap).trans
    (TopologyDepth.Synthesis.iff_protocol T (fromTable table) (Environment B T (fromTable table) 0)
      (fun _ valid => valid.2) (Within (T := T) cap)).symm
  cases h : (select participants values values bases table B cap).isSome <;>
    simp only [h,Bool.false_eq_true,Bool.true_eq] at same ⊢
  · exact (decide_eq_false_iff_not.mpr (fun yes => same.mpr yes)).symm
  · exact decide_eq_true (same.mp trivial)

theorem synthesized_depth_eq_original (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (anchor : V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (total : ∀ p h a b, fromTable table p h a b)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (complete : Complete T (fromTable table) B participants values bases) (bound : Nat) :
    (synthesize participants values values bases table B bound).map Output.depth =
      TopologyDepth.Synthesis.first (Environment B T (fromTable table) 0) T bound :=
  (synthesize_depth participants values values bases table B bound).trans
    (firstCap_eq_original T participants allP values allV anchor bases basis table B
      stable total nonempty complete bound)

/- A one-participant topology has no original target with another quorum
participant. The executable search returns the exact vacuous depth zero. -/
/-- info: some 0 -/
#guard_msgs in
#eval (synthesize (P := Fin 1) (V := Fin 1) [0] [0] [0] (fun _ => [[0]])
  (fun _ _ _ _ => true) (fun _ => 0) 4).map Output.depth

end ModalDistribution.LowerBound.SeedOptimumSearch
