import ModalDistribution.LowerBound.SeedProtectedOptimumBounds
import ModalDistribution.LowerBound.SeedOptimumFast
import ModalDistribution.LowerBound.SeedSearchSize
import ModalDistribution.LowerBound.DepthTwoClassification
import ModalDistribution.LowerBound.FiniteSeedErasure
import ModalDistribution.LowerBound.ZeroBudgetExposureRows

/-! # Effective instance-optimal synthesis: the constant-total subclass

The executable search and rule checker have no completeness oracle. The
original protected minimax depth is attained with hiding completion, the
entire original budget environment, `ThyLive`, and `FastGuarantees`.

The same compiled protocol has an all-live, one-proposal honest fast witness
at depth three, using initial startup announcements. These fast witnesses do
not impose the slow target's `AfterProposal` condition. Changing exposure
rows and infinite-payload reduction are outside this theorem.
-/

namespace ModalDistribution.LowerBound.FiniteExposureSynthesis

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open TopologyDepth.Synthesis (Target Within)
open SeedProtectedOptimum (RealizableOn)

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]

/-- An explicit optimizer and compiler for each finite constant-total instance.
The protocol in the conclusion is the checked executable constructor applied
to the actual return value of the terminating finite search. -/
theorem constant_total
    (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (total : ∀ p h a b, fromTable table p h a b)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) :
    ∃ output : SeedOptimumSearch.Output P V,
      ∃ result : SeedOptimumSearch.synthesize participants values learners bases table B 4 = some output,
        let Proto := SeedOptimumSearch.Fast.protocol T participants allP values allV learners anchor
          bases basis table B stable total 4 result
        HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧ Proto.HidingCompletion ∧
        HBB4.HeterogeneousRecovery.Pooled.FastGuarantees (r := 0) Proto (fun a => a ∈ learners) ∧
        Proto.env = Environment B T (fromTable table) 0 ∧
        (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
        (∀ x : Target T, x.learner ∈ learners →
          ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within output.depth x M) ∧
        (∀ proposer receiver : P, ∀ a v : V, a ∈ learners →
          ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧
            (∀ p h, IsLive (symbols 0).toBase M p h) ∧
            (M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
            (∃ s ∈ M.history.val, s.place = proposer ∧ s.event = .some ⟨.propose,[v]⟩ ∧
              ∀ w ∈ M.history.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
            ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols 0).deliverFast a v) ∧
              d.place = receiver ∧ HonestCone d ∧ worldDepth d = 3) ∧
        (∀ cap, RealizableOn T (Environment B T (fromTable table) 0) learners cap →
          output.depth ≤ cap) ∧ output.depth ≤ 4 := by
  obtain ⟨output,result,bound,_,minimal,_,_⟩ :=
    SeedProtectedOptimum.synthesize_optimum T participants allP values allV learners anchor
      bases basis table B stable total nonempty
  obtain ⟨correct,hide,fast,env,net,targets⟩ :=
    SeedOptimumSearch.Fast.compiled T participants allP values allV learners anchor
      bases basis table B stable total nonempty 4 result
  exact ⟨output,result,correct,hide,fast,env,net,targets,
    fun p q a v member => SeedOptimumSearch.Fast.compiled_fast_three T participants allP values allV
      learners anchor bases basis table B stable total nonempty 4 result p q a v member,
    minimal,bound⟩

/-- info: 'ModalDistribution.LowerBound.FiniteExposureSynthesis.constant_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms constant_total

end ModalDistribution.LowerBound.FiniteExposureSynthesis
