import ModalDistribution.LowerBound.SeedClassScopedOptimumSearch
import ModalDistribution.LowerBound.SeedClassScopedFastTargets
import ModalDistribution.LowerBound.SeedClassFastExecutable
import ModalDistribution.LowerBound.SeedClassScopedFastWitness
import ModalDistribution.LowerBound.SeedClassScopedWitnessPruning

/-! # Fast guarantees for the actual finite synthesis output

The search output uses the normalized alphabet. Executable pruning keeps
one actual witness cone per target, removing unused cones. The resulting
protocol retains the exact slow target depth, the original `FastGuarantees`,
and the original environment. It also has an all-live, one-proposal fast
execution with an honest designated delivery cone at depth three. Its fresh
initial startup announcements are not subject to the slow `AfterProposal`
condition. No new acceptance condition is imposed on the optimum search.
-/

namespace ModalDistribution.LowerBound.SeedClassScopedOptimumSearch.Fast

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open SeedHistoryFinite (W H build)
open SeedOptimumSearch (Output)
open SeedClass (Code FixedRowsOn)
open TopologyDepth.Synthesis (Target Within)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

omit [Nonempty P] in
theorem output_selected (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (code : Code V) (bound : Nat)
    {output : Output P V}
    (result : synthesize participants values learners bases table B code bound = some output) :
    select participants values learners bases table B code output.depth = some output.seeds := by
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
        exact picked

theorem synthesized_conditions (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (code : Code V) (bound : Nat) {output : Output P V}
    (result : synthesize participants values learners bases table B code bound = some output) :
    SeedClass.Fast.Clean output.history ∧ SeedClass.SeedInput output.history (fun a => a ∈ learners) code ∧
      SeedClass.OriginalSeedAgreement output.history T (fromTable table) B ∧
      ExposureSeedFiniteTest.Checks output.history participants values learners T (fromTable table) B ∧
      ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget output.history output.depth x := by
  obtain ⟨_,_,built,input,early,checks,targets⟩ := synthesize_sound T participants allP
    values allV learners bases basis table B stable code bound result
  have selected := output_selected participants values learners bases table B code bound result
  have listed := (select_sound T participants allP values allV learners bases basis table B stable code selected).1
  exact ⟨SeedReady.Fast.clean_of_assignment listed built,input,early,checks,targets⟩

/-- The finite seed parameters actually used by the fast-enabled compiler. -/
def history (output : Output P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) : H P V :=
  SeedWitnessPruning.prune participants values learners bases output.history output.depth

theorem prepared_conditions (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (code : Code V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (rows : FixedRowsOn T (fromTable table) B (fun a => a ∈ learners) code)
    (bound : Nat) {output : Output P V}
    (result : synthesize participants values learners bases table B code bound = some output) :
    let G := history output participants values learners bases
    SeedClass.Fast.Clean G ∧ SeedClass.SeedInput G (fun a => a ∈ learners) code ∧ SeedClass.Startup.Unary G (fun a => a ∈ learners) code ∧
      SeedClass.OriginalSeedAgreement G T (fromTable table) B ∧
      ExposureSeedFiniteTest.Checks G participants values learners T (fromTable table) B ∧
      ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget G output.depth x := by
  obtain ⟨clean,input,early,checks,targets⟩ := synthesized_conditions T participants allP
    values allV learners bases basis table B stable code bound result
  refine ⟨fun w hw => clean w
    (SeedWitnessPruning.subset participants values learners bases output.history output.depth w hw),?_⟩
  exact SeedClassScopedWitnessPruning.conditions T (fromTable table) B participants allP values allV learners code
    bases basis (ExposureProfileEnvironment.table_exposure table) stable rows output.history output.depth
    input early checks targets

def protocol (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (code : Code V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (rows : FixedRowsOn T (fromTable table) B (fun a => a ∈ learners) code)
    (bound : Nat) {output : Output P V}
    (result : synthesize participants values learners bases table B code bound = some output) :
    Protocol (signature V) P (symbols 0).toBase :=
  let conditions := prepared_conditions T participants allP values allV learners code
    bases basis table B stable rows bound result
  SeedClass.Scoped.Fast.protocol (history output participants values learners bases) T (fromTable table) B participants allP values allV learners code
    (ExposureProfileEnvironment.table_exposure table) stable rows conditions.2.2.2.2.1 conditions.1 conditions.2.1

theorem compiled (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (code : Code V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (rows : FixedRowsOn T (fromTable table) B (fun a => a ∈ learners) code)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (bound : Nat) {output : Output P V}
    (result : synthesize participants values learners bases table B code bound = some output) :
    let Proto := protocol T participants allP values allV learners code bases basis table B stable rows bound result
    HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧ Proto.HidingCompletion ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (r := 0) Proto (fun a => a ∈ learners) ∧
      Proto.env = Environment B T (fromTable table) 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ x : Target T, x.learner ∈ learners →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within output.depth x M := by
  obtain conditions := prepared_conditions T participants allP values allV learners code
    bases basis table B stable rows bound result
  refine ⟨SeedClass.Scoped.Fast.protocol_correct (history output participants values learners bases) T (fromTable table) B participants allP
      values allV learners code (ExposureProfileEnvironment.table_exposure table) stable rows
      conditions.2.2.2.2.1 conditions.1 conditions.2.1 conditions.2.2.2.1,
    SeedClass.Scoped.Fast.protocol_hiding (history output participants values learners bases) T (fromTable table) B participants allP
      values allV learners code (ExposureProfileEnvironment.table_exposure table) stable rows
      conditions.2.2.2.2.1 conditions.1 conditions.2.1,
    SeedClass.Scoped.Fast.protocol_fastGuarantees (history output participants values learners bases) T (fromTable table) B participants allP
      values allV learners code (ExposureProfileEnvironment.table_exposure table) stable rows
      conditions.2.2.2.2.1 conditions.1 conditions.2.1,rfl,fun _ fair => fair.1,?_⟩
  intro x member
  exact SeedClass.Scoped.Fast.seed_target_attained (history output participants values learners bases) T (fromTable table) B participants allP
    values allV learners code (ExposureProfileEnvironment.table_exposure table) stable rows
    conditions.2.2.2.2.1 conditions.1 conditions.2.1 nonempty (conditions.2.2.2.2.2 x member)

/-- The fast good case is retained by every successful synthesized output,
without a new premise on the accepted seed history. -/
theorem compiled_fast_three (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (code : Code V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (rows : FixedRowsOn T (fromTable table) B (fun a => a ∈ learners) code)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (bound : Nat) {output : Output P V}
    (result : synthesize participants values learners bases table B code bound = some output)
    (proposer receiver : P) (a v : V) (member : a ∈ learners) :
    let Proto := protocol T participants allP values allV learners code bases basis table B stable rows bound result
    ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧
      (∀ p h, IsLive (symbols 0).toBase M p h) ∧
      (M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      (∃ s ∈ M.history.val, s.place = proposer ∧ s.event = .some ⟨.propose,[v]⟩ ∧
        ∀ w ∈ M.history.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols 0).deliverFast a v) ∧
        d.place = receiver ∧ HonestCone d ∧ worldDepth d = 3 := by
  obtain conditions := prepared_conditions T participants allP values allV learners code
    bases basis table B stable rows bound result
  exact SeedClass.Scoped.Fast.Witness.fast_three (history output participants values learners bases)
    T (fromTable table) B participants allP values allV learners code
    (ExposureProfileEnvironment.table_exposure table) stable rows conditions.2.2.2.2.1
    conditions.1 conditions.2.1 conditions.2.2.1 nonempty proposer receiver a v member

/-- Run the public-echo/fast extension using the synthesized finite parameters. -/
def perform (output : Output P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (code : Code V)
    (past : H P V) (p : P) (event : (signature V).EventType) : Option (H P V) :=
  SeedClass.Fast.Executable.perform (history output participants values learners bases) participants values learners bases table B code past p event

theorem perform_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (output : Output P V) (code : Code V) (past : H P V) (p : P) (event : (signature V).EventType) :
    perform output participants values learners bases table B code past p event =
      some (HBB4.Stable.Construction.append past p (.some event)) ↔
      SeedClass.Fast.Step (history output participants values learners bases) T (fromTable table) B (fun a => a ∈ learners)
        code (SeedReady.freshTag (history output participants values learners bases)) (p,.some event,past.val) :=
  SeedClass.Fast.Executable.perform_spec T participants allP values allV learners bases basis
    table B stable (history output participants values learners bases) code past p event

/-- info: 'ModalDistribution.LowerBound.SeedClassScopedOptimumSearch.Fast.compiled_fast_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_fast_three

/-- info: 'ModalDistribution.LowerBound.SeedClassScopedOptimumSearch.Fast.compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled

end ModalDistribution.LowerBound.SeedClassScopedOptimumSearch.Fast
