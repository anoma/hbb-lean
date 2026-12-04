import ModalDistribution.LowerBound.SeedOptimumSearch
import ModalDistribution.LowerBound.SeedReadyFastTargets
import ModalDistribution.LowerBound.SeedReadyFastExecutable
import ModalDistribution.LowerBound.SeedReadyFastWitness
import ModalDistribution.LowerBound.SeedWitnessPruning

/-! # Fast guarantees for the actual finite synthesis output

The search output uses the normalized alphabet. Executable pruning keeps
one actual witness cone per target, removing unused cones. The resulting
protocol retains the exact slow target depth, the original `FastGuarantees`,
and the original environment. It also has an all-live, one-proposal fast
execution with an honest designated delivery cone at depth three. Its fresh
initial startup announcements are not subject to the slow `AfterProposal`
condition. No new acceptance condition is imposed on the optimum search.
-/

namespace ModalDistribution.LowerBound.SeedOptimumSearch.Fast

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open SeedHistoryFinite (W H build)
open TopologyDepth.Synthesis (Target Within)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

omit [Nonempty P] in
theorem output_selected (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (bound : Nat)
    {output : Output P V}
    (result : synthesize participants values learners bases table B bound = some output) :
    select participants values learners bases table B output.depth = some output.seeds := by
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
        exact picked

theorem synthesized_conditions (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (bound : Nat) {output : Output P V}
    (result : synthesize participants values learners bases table B bound = some output) :
    SeedReady.Fast.Clean output.history ∧ SeedReady.SeedInput output.history ∧
      SeedReady.SeedAgreement output.history T (fromTable table) B ∧
      ExposureSeedFiniteTest.Checks output.history participants values learners T (fromTable table) B ∧
      ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget output.history output.depth x := by
  obtain ⟨_,_,built,input,early,checks,targets⟩ := synthesize_sound T participants allP
    values allV learners bases basis table B stable bound result
  have selected := output_selected participants values learners bases table B bound result
  have listed := (select_sound T participants allP values allV learners bases basis table B stable selected).1
  exact ⟨SeedReady.Fast.clean_of_assignment listed built,input,early,checks,targets⟩

/-- The finite seed parameters actually used by the fast-enabled compiler. -/
def history (output : Output P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) : H P V :=
  SeedWitnessPruning.prune participants values learners bases output.history output.depth

theorem prepared_conditions (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (total : ∀ p h a b, fromTable table p h a b)
    (bound : Nat) {output : Output P V}
    (result : synthesize participants values learners bases table B bound = some output) :
    let G := history output participants values learners bases
    SeedReady.Fast.Clean G ∧ SeedReady.SeedInput G ∧ SeedReady.Startup.Unary G ∧
      SeedReady.SeedAgreement G T (fromTable table) B ∧
      ExposureSeedFiniteTest.Checks G participants values learners T (fromTable table) B ∧
      ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget G output.depth x := by
  obtain ⟨clean,input,early,checks,targets⟩ := synthesized_conditions T participants allP
    values allV learners bases basis table B stable bound result
  refine ⟨fun w hw => clean w
    (SeedWitnessPruning.subset participants values learners bases output.history output.depth w hw),?_⟩
  exact SeedWitnessPruning.conditions T (fromTable table) B participants allP values allV learners anchor
    bases basis (ExposureProfileEnvironment.table_exposure table) stable total output.history output.depth
    input early checks targets

def protocol (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (total : ∀ p h a b, fromTable table p h a b)
    (bound : Nat) {output : Output P V}
    (result : synthesize participants values learners bases table B bound = some output) :
    Protocol (signature V) P (symbols 0).toBase :=
  let conditions := prepared_conditions T participants allP values allV learners anchor
    bases basis table B stable total bound result
  SeedReady.Fast.protocol (history output participants values learners bases) T (fromTable table) B participants allP values allV learners anchor
    (ExposureProfileEnvironment.table_exposure table) stable total conditions.2.2.2.2.1 conditions.1 conditions.2.1

theorem compiled (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (total : ∀ p h a b, fromTable table p h a b)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (bound : Nat) {output : Output P V}
    (result : synthesize participants values learners bases table B bound = some output) :
    let Proto := protocol T participants allP values allV learners anchor bases basis table B stable total bound result
    HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧ Proto.HidingCompletion ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (r := 0) Proto (fun a => a ∈ learners) ∧
      Proto.env = Environment B T (fromTable table) 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ x : Target T, x.learner ∈ learners →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within output.depth x M := by
  obtain conditions := prepared_conditions T participants allP values allV learners anchor
    bases basis table B stable total bound result
  refine ⟨SeedReady.Fast.protocol_correct (history output participants values learners bases) T (fromTable table) B participants allP
      values allV learners anchor (ExposureProfileEnvironment.table_exposure table) stable total
      conditions.2.2.2.2.1 conditions.1 conditions.2.1 conditions.2.2.2.1,
    SeedReady.Fast.protocol_hiding (history output participants values learners bases) T (fromTable table) B participants allP
      values allV learners anchor (ExposureProfileEnvironment.table_exposure table) stable total
      conditions.2.2.2.2.1 conditions.1 conditions.2.1,
    SeedReady.Fast.protocol_fastGuarantees (history output participants values learners bases) T (fromTable table) B participants allP
      values allV learners anchor (ExposureProfileEnvironment.table_exposure table) stable total
      conditions.2.2.2.2.1 conditions.1 conditions.2.1,rfl,fun _ fair => fair.1,?_⟩
  intro x member
  exact SeedReady.Fast.seed_target_attained (history output participants values learners bases) T (fromTable table) B participants allP
    values allV learners anchor (ExposureProfileEnvironment.table_exposure table) stable total
    conditions.2.2.2.2.1 conditions.1 conditions.2.1 nonempty (conditions.2.2.2.2.2 x member)

/-- The fast good case is retained by every successful synthesized output,
without a new premise on the accepted seed history. -/
theorem compiled_fast_three (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (total : ∀ p h a b, fromTable table p h a b)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (bound : Nat) {output : Output P V}
    (result : synthesize participants values learners bases table B bound = some output)
    (proposer receiver : P) (a v : V) (member : a ∈ learners) :
    let Proto := protocol T participants allP values allV learners anchor bases basis table B stable total bound result
    ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧
      (∀ p h, IsLive (symbols 0).toBase M p h) ∧
      (M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      (∃ s ∈ M.history.val, s.place = proposer ∧ s.event = .some ⟨.propose,[v]⟩ ∧
        ∀ w ∈ M.history.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols 0).deliverFast a v) ∧
        d.place = receiver ∧ HonestCone d ∧ worldDepth d = 3 := by
  obtain conditions := prepared_conditions T participants allP values allV learners anchor
    bases basis table B stable total bound result
  exact SeedReady.Fast.Witness.fast_three (history output participants values learners bases)
    T (fromTable table) B participants allP values allV learners anchor
    (ExposureProfileEnvironment.table_exposure table) stable total conditions.2.2.2.2.1
    conditions.1 conditions.2.1 conditions.2.2.1 nonempty proposer receiver a v member

/-- Run the public-echo/fast extension using the synthesized finite parameters. -/
def perform (output : Output P V) (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (anchor : V)
    (past : H P V) (p : P) (event : (signature V).EventType) : Option (H P V) :=
  SeedReady.Fast.Executable.perform (history output participants values learners bases) participants values learners bases table B anchor past p event

theorem perform_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (output : Output P V) (anchor : V) (past : H P V) (p : P) (event : (signature V).EventType) :
    perform output participants values learners bases table B anchor past p event =
      some (HBB4.Stable.Construction.append past p (.some event)) ↔
      SeedReady.Fast.Step (history output participants values learners bases) T (fromTable table) B (fun a => a ∈ learners)
        anchor (SeedReady.freshTag (history output participants values learners bases)) (p,.some event,past.val) :=
  SeedReady.Fast.Executable.perform_spec T participants allP values allV learners bases basis
    table B stable (history output participants values learners bases) anchor past p event

/-- info: some 3 -/
#guard_msgs in
#eval do
  let output ← synthesize (P := Fin 1) (V := Fin 1) [0] [0] [0] (fun _ => [[0]])
    (fun _ _ _ _ => true) (fun _ => 0) 0
  let start ← perform output [0] [0] [0] (fun _ => [[0]]) (fun _ _ _ _ => true)
    (fun _ => 0) 0 emptyHist 0 ⟨.propose,[(0 : Fin 1)]⟩
  let echoed ← perform output [0] [0] [0] (fun _ => [[0]]) (fun _ _ _ _ => true)
    (fun _ => 0) 0 start 0 ⟨.echo,[(0 : Fin 1)]⟩
  let _ ← perform output [0] [0] [0] (fun _ => [[0]]) (fun _ _ _ _ => true)
    (fun _ => 0) 0 echoed 0 ⟨.deliverFast,[(0 : Fin 1),(0 : Fin 1)]⟩
  pure (PreHistory.height echoed.val)

/-- info: 'ModalDistribution.LowerBound.SeedOptimumSearch.Fast.compiled_fast_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_fast_three

/-- info: 'ModalDistribution.LowerBound.SeedOptimumSearch.Fast.compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled

end ModalDistribution.LowerBound.SeedOptimumSearch.Fast
