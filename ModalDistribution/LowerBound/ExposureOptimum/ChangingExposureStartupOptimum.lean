import ModalDistribution.LowerBound.ExposureOptimum.ChangingExposureOptimumFast
import ModalDistribution.LowerBound.ExposureOptimum.ChangingExposureStartup
import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerFastExecutable

/-! # Executable optimum with an actual depth-three fast path

The finite search result is pruned to checked target cones and enriched with
fresh initial announcements. Both transformations are executable. The depth
is unchanged, the resulting local rules retain the original optimum and all
five fast contracts, and the same protocol admits an honest one-proposal fast
delivery at depth three for every protected learner and payload.
-/

namespace ModalDistribution.LowerBound.ChangingExposureStartupOptimum

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open ChangingExposureParameters (Parameters)
open GuardedLearnerFast.Compiler (NormalizedSeed)
open TopologyDepth.Synthesis (Target Within)
open SeedProtectedOptimum (RealizableOn)
open ChangingExposureOptimumBounds (searchBound)

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

abbrev Hist (P V : Type) := History P (signature V).EventType

structure Output (P V : Type) where
  depth : Nat
  history : Hist P V

def trimmed (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (original : SeedOptimumSearch.Output P V) : Hist P V :=
  SeedWitnessPruning.prune participants values learners bases original.history original.depth

def prepare (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (original : SeedOptimumSearch.Output P V) : Output P V :=
  ⟨original.depth,ChangingExposureStartup.enrich participants (trimmed participants values learners bases original)⟩

/-- The returned history supplies all finite local-rule parameters. -/
def synthesize (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat) (bound : Nat) :
    Option (Output P V) :=
  (ChangingExposureOptimumSearch.synthesize participants values learners bases table B bound).map
    (prepare participants values learners bases)

omit [Nonempty P] in
theorem prepared_depth (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (original : SeedOptimumSearch.Output P V) :
    (prepare participants values learners bases original).depth = original.depth := rfl

 theorem trimmed_conditions (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (bound : Nat) {original : SeedOptimumSearch.Output P V}
    (result : ChangingExposureOptimumSearch.synthesize participants values learners bases table B bound =
      some original) :
    let F := trimmed participants values learners bases original
    NormalizedSeed F ∧ Parameters T table B participants values learners bases F ∧
      ChangingExposureWitnessPruning.UnaryRelevant (fromTable table) F learners ∧
      ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget F original.depth x := by
  obtain ⟨normal,parameters,targets⟩ := ChangingExposureOptimum.synthesized_conditions
    T participants allP values allV learners bases basis table B stable bound result
  exact ChangingExposureWitnessPruning.conditions T participants allP values allV learners bases basis
    table B stable original.history original.depth normal parameters targets

 theorem conditions (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (bound : Nat) {original : SeedOptimumSearch.Output P V}
    (result : ChangingExposureOptimumSearch.synthesize participants values learners bases table B bound =
      some original) :
    let output := prepare participants values learners bases original
    NormalizedSeed output.history ∧ Parameters T table B participants values learners bases output.history ∧
      ∀ x : Target T, x.learner ∈ learners → SeedReady.SeedTarget output.history output.depth x := by
  obtain ⟨normal,parameters,_,targets⟩ :=
    trimmed_conditions T participants allP values allV learners bases basis table B stable bound result
  exact ⟨ChangingExposureStartup.normalized participants _ normal,
    ChangingExposureStartup.parameters T table B participants allP values allV learners bases basis stable _ parameters,
    fun x member => ChangingExposureStartup.target participants _ (targets x member)⟩

noncomputable def protocol (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (bound : Nat) {original : SeedOptimumSearch.Output P V}
    (result : ChangingExposureOptimumSearch.synthesize participants values learners bases table B bound =
      some original) :
    Protocol (signature V) P (symbols 0).toBase :=
  let supplied := conditions T participants allP values allV learners bases basis table B stable bound result
  GuardedLearnerFast.Compiler.protocol (prepare participants values learners bases original).history
    T participants allP values allV learners bases basis table B stable supplied.1 supplied.2.1

 theorem compiled (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (bound : Nat) {original : SeedOptimumSearch.Output P V}
    (result : ChangingExposureOptimumSearch.synthesize participants values learners bases table B bound =
      some original) :
    let Proto := protocol T participants allP values allV learners bases basis table B stable bound result
    HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧ Proto.HidingCompletion ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees Proto (fun a => a ∈ learners) ∧
      Proto.env = Environment B T (fromTable table) 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ x : Target T, x.learner ∈ learners →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within original.depth x M := by
  have supplied := conditions T participants allP values allV learners bases basis table B stable bound result
  exact GuardedLearnerFast.Compiler.compiled (prepare participants values learners bases original).history
    T participants allP values allV learners bases basis table B stable supplied.1 supplied.2.1
      nonempty supplied.2.2

/-- The fast witness is all-live and has one actual proposal tuple. Its
honesty and depth concern the exact fast-delivery cone; the slow target's
separate `AfterProposal` condition is not imposed on initial announcements. -/
def FastWithin (proposer receiver : P) (a v : V) (M : Model (signature V) P) : Prop :=
  (∀ p h, IsLive (symbols 0).toBase M p h) ∧
    (M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
    (∃ s ∈ M.history.val, s.place = proposer ∧ s.event = .some ⟨.propose,[v]⟩ ∧
      ∀ w ∈ M.history.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
    ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols 0).deliverFast a v) ∧
      d.place = receiver ∧ HonestCone d ∧ worldDepth d = 3

 theorem fast_three (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (bound : Nat) {original : SeedOptimumSearch.Output P V}
    (result : ChangingExposureOptimumSearch.synthesize participants values learners bases table B bound = some original)
    (proposer receiver : P) (a v : V) (learner : a ∈ learners) :
    let Proto := protocol T participants allP values allV learners bases basis table B stable bound result
    ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ FastWithin proposer receiver a v M := by
  obtain ⟨normal,parameters,unary,_⟩ :=
    trimmed_conditions T participants allP values allV learners bases basis table B stable bound result
  exact ChangingExposureStartup.fast_three T table B participants allP values allV learners bases basis stable
    (trimmed participants values learners bases original) normal parameters unary nonempty proposer receiver a v learner

/-- The actual finite-history execution predicate is computed from the
returned data, including public echoes and original fast deliveries. -/
def rulesCheck (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (output : Output P V) (history : Hist P V) : Bool :=
  GuardedLearnerFast.Executable.compilerRulesCheck output.history participants values learners bases table B history

 theorem rulesCheck_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (bound : Nat) {original : SeedOptimumSearch.Output P V}
    (result : ChangingExposureOptimumSearch.synthesize participants values learners bases table B bound = some original)
    (M : Model (signature V) P) :
    rulesCheck participants values learners bases table B (prepare participants values learners bases original)
        M.history = true ↔
      M ∈ (protocol T participants allP values allV learners bases basis table B stable bound result).executions :=
  GuardedLearnerFast.Executable.compilerRulesCheck_spec
    (prepare participants values learners bases original).history T participants allP values allV learners
      bases basis table B stable M.history

/-- Append a permitted proper action with the supplied history as its past. -/
def perform (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (table : Table P V) (B : V → Nat)
    (output : Output P V) (history : Hist P V) (p : P) (event : (signature V).EventType) :
    Option (Hist P V) :=
  GuardedLearnerFast.Executable.compilerPerform output.history participants values learners bases table B
    history p event

 theorem perform_spec (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (output : Output P V) (history : Hist P V) (p : P) (event : (signature V).EventType) :
    perform participants values learners bases table B output history p event =
      some (HBB4.Stable.Construction.append history p (.some event)) ↔
      GuardedLearnerFast.Step
        (GuardedLearnerFast.Compiler.config output.history T participants values allV learners bases table B)
        (p,.some event,history.val) :=
  GuardedLearnerFast.Executable.compilerPerform_spec output.history T participants allP values allV learners
    bases basis table B stable history p event

/-- One finite computation returns the exact original optimum and parameters
for a protocol attaining it with hiding completion, the original network,
and an actual honest one-proposal depth-three fast path. -/
theorem synthesize_optimal_protocol (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) :
    ∃ (original : SeedOptimumSearch.Output P V)
      (result : ChangingExposureOptimumSearch.synthesize participants values learners bases table B
        (searchBound B learners) = some original),
      let output := prepare participants values learners bases original
      let Proto := protocol T participants allP values allV learners bases basis table B stable
        (searchBound B learners) result
      synthesize participants values learners bases table B (searchBound B learners) = some output ∧
      output.depth ≤ searchBound B learners ∧
      HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧ Proto.HidingCompletion ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees Proto (fun a => a ∈ learners) ∧
      Proto.env = Environment B T (fromTable table) 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      (∀ x : Target T, x.learner ∈ learners →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within output.depth x M) ∧
      (∀ k, RealizableOn T (Environment B T (fromTable table) 0) learners k → output.depth ≤ k) ∧
      (∀ proposer receiver a v, a ∈ learners →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ FastWithin proposer receiver a v M) ∧
      (∀ M, rulesCheck participants values learners bases table B output M.history = true ↔ M ∈ Proto.executions) ∧
      ((∃ x : Target T, x.learner ∈ learners) → 2 ≤ output.depth) ∧
      ((¬ ∃ x : Target T, x.learner ∈ learners) → output.depth = 0) := by
  obtain ⟨original,result,bounded,_,minimal,lower,vacuous⟩ :=
    ChangingExposureOptimum.synthesize_optimum T participants allP values allV learners bases basis
      table B stable nonempty
  obtain ⟨correct,hide,fast,env,network,targets⟩ :=
    compiled T participants allP values allV learners bases basis table B stable nonempty
      (searchBound B learners) result
  refine ⟨original,result,?_,bounded,correct,hide,fast,env,network,targets,minimal,?_,?_,lower,vacuous⟩
  · simp only [synthesize,result,Option.map_some]
  · intro proposer receiver a v member
    exact fast_three T participants allP values allV learners bases basis table B stable nonempty
      (searchBound B learners) result proposer receiver a v member
  · exact rulesCheck_spec T participants allP values allV learners bases basis table B stable
      (searchBound B learners) result

/-- info: 'ModalDistribution.LowerBound.ChangingExposureStartupOptimum.synthesize_optimal_protocol'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms synthesize_optimal_protocol

/-- info: 'ModalDistribution.LowerBound.ChangingExposureStartupOptimum.perform_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms perform_spec

end ModalDistribution.LowerBound.ChangingExposureStartupOptimum
