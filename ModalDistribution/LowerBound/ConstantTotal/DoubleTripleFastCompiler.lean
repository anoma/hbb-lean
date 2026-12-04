import ModalDistribution.LowerBound.ConstantTotal.DoubleTripleFiniteAssembly
import ModalDistribution.LowerBound.SeedCompiler.SeedReadyFastWitness

/-! # One depth-three compiler with the unchanged fast path

The finite canonical seed union is passed directly to the existing executable
seed-ready rule interpreter. Its slow targets retain AfterProposal and one
proposal. The same protocol has an all-live fast delivery at depth three.
-/

namespace ModalDistribution.LowerBound.DoubleTripleFastCompiler

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open DoubleTripleSeedSafety (Shaped T DoubleTriple)
open ExposureProfileEnvironment (QuorumBasis)
open TopologyDepth.Synthesis (Target Within)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]

/-- The original guarantees and both three-layer witnesses hold for the same
returned protocol, without a search over unbounded candidate seed syntax. -/
theorem compile_fast (L : Semifilter P) (triple : DoubleTriple L) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (bases : V → List (List P)) (basis : QuorumBasis (T L) bases)
    (stable : LocalEnvStable (T L) κTop B)
    (nonempty : ∃ M, Environment B (T L) κTop 0 M) :
    ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
      HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧ Proto.HidingCompletion ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (r := 0) Proto (fun a => a ∈ learners) ∧
      Proto.env = Environment B (T L) κTop 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      (∀ x : Target (T L), x.learner ∈ learners →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within 3 x M) ∧
      (∀ proposer receiver : P, ∀ a v : V, a ∈ learners →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧
          (∀ p h, IsLive (symbols 0).toBase M p h) ∧
          (M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
          (∃ s ∈ M.history.val, s.place = proposer ∧ s.event = .some ⟨.propose,[v]⟩ ∧
            ∀ w ∈ M.history.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
          ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols 0).deliverFast a v) ∧
            d.place = receiver ∧ HonestCone d ∧ worldDepth d = 3) := by
  letI : DecidableEq (World P (signature V).EventType) :=
    ExposureSeedFiniteTest.Executable.worldDecidableEq
  let F := DoubleTripleFiniteAssembly.seedHistory participants values learners bases
  obtain ⟨shape,clean,unary,coverage⟩ :=
    DoubleTripleFiniteAssembly.seedHistory_conditions L participants allP values allV learners bases basis
  let exposure : ExposureBased (κTop : Correlation (signature V) P) :=
    fun _ _ _ _ => rfl
  let total : ∀ p h a b, (κTop : Correlation (signature V) P) p h a b :=
    fun _ _ _ _ => trivial
  let checks := DoubleTripleSeedSafety.checks L triple B F shape participants values learners
  let input := DoubleTripleSeedSafety.seed_input L F shape
  let Proto := SeedReady.Fast.protocol F (T L) κTop B participants allP values allV learners anchor
    exposure stable total checks clean input
  refine ⟨Proto,?_,?_,?_,rfl,fun _ fair => fair.1,?_,?_⟩
  · exact SeedReady.Fast.protocol_correct F (T L) κTop B participants allP values allV learners anchor
      exposure stable total checks clean input (DoubleTripleSeedSafety.seed_agreement L B F shape)
  · exact SeedReady.Fast.protocol_hiding F (T L) κTop B participants allP values allV learners anchor
      exposure stable total checks clean input
  · exact SeedReady.Fast.protocol_fastGuarantees F (T L) κTop B participants allP values allV learners anchor
      exposure stable total checks clean input
  · intro target member
    exact SeedReady.Fast.seed_target_attained F (T L) κTop B participants allP values allV learners anchor
      exposure stable total checks clean input nonempty (coverage target member)
  · intro proposer receiver a v member
    exact SeedReady.Fast.Witness.fast_three F (T L) κTop B participants allP values allV learners anchor
      exposure stable total checks clean input unary nonempty proposer receiver a v member

/-- info: 'ModalDistribution.LowerBound.DoubleTripleFastCompiler.compile_fast' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compile_fast

end ModalDistribution.LowerBound.DoubleTripleFastCompiler
