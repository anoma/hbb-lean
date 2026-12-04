import ModalDistribution.LowerBound.ConstantTotal.ConstantTotalRuleCompiler
import ModalDistribution.LowerBound.ConstantTotal.ConstantTotalOptimalProtocol

/-! The actual executable selector returns the optimal protocol's exact rules. -/

namespace ModalDistribution.LowerBound.ConstantTotalRuleCompiler

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open DepthTwoClassification (T)
open DepthTwoClassification.Executable (Basis)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open RichSeedFamilyFast.Executable (FreshSupply)
open ConstantTotalOptimalProtocol (Guarantees)
open TopologyDepth.Synthesis (Target)
open SeedProtectedOptimum (RealizableOn)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]

theorem selectedProtocol_guarantees
    (L : Semifilter P) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V) (anchorListed : anchor ∈ learners)
    (bases : List (List P)) (basis : Basis L bases) (B : V → Nat)
    (stable : LocalEnvStable (T L) κTop B) (supply : FreshSupply V)
    (nonempty : ∃ M, Environment B (T L) κTop 0 M) :
    Guarantees L B learners (compile participants allP learners anchor bases supply).depth
      (selectedProtocol L participants allP learners anchor anchorListed bases basis B stable supply) := by
  unfold compile selectedProtocol
  split
  · rename_i hub found
    obtain ⟨_,common,U,hu,W,hw,only⟩ := findHub_sound participants bases found
    have every : ∀ a Q, Q ∈ ((T (V := V) L) a).quorums → hub ∈ Q := by
      intro a Q hQ
      obtain ⟨R,hr,within⟩ := basis.covers Q hQ
      exact within hub (common R hr)
    obtain ⟨correct,hidden,fast,network,targets⟩ :=
      HubFast.combined (T L) κTop hub every participants allP learners
    have environment := HubFast.standard_environment_eq_budget (T L) hub every
      (a := anchor) (b := anchor) (basis.sound U hu) (basis.sound W hw) only B participants allP learners
    exact ⟨correct,hidden,fast,environment,network,targets,
      HubFast.fast_three (T L) κTop hub participants allP learners⟩
  · rename_i noHub
    split
    · rename_i pair found
      letI := pairInstance participants allP bases pair found
      letI : Nonempty V := ⟨anchor⟩
      have property := findPair_sound participants bases found
      have full : ∀ a Q, Q ∈ ((T (V := V) L) a).quorums → ∀ p, p ∈ Q := by
        intro a Q hQ p
        obtain ⟨R,hr,within⟩ := basis.covers Q hQ
        exact within p (property.2.2.2.2 R hr p (allP p))
      obtain ⟨correct,hidden,fast,environment,network,targets⟩ :=
        PairToken.Fast.combined_budget (T L) full learners B
      exact ⟨correct,hidden,fast,environment,network,targets,
        PairToken.Fast.fast_three (T L) κTop learners⟩
    · rename_i noPair
      split
      · rename_i triple
        let property := (DepthThreeClassification.doubleTriple_iff L).mp
          ((DepthThreeQuorumCheck.doubleTripleCheck_spec L bases basis).mp triple)
        obtain ⟨correct,hidden,fast,environment,network,targets⟩ :=
          RichSeedFamilyFast.compiledProtocol_guarantees L property B participants allP learners
            anchor anchorListed (fun _ => bases) (uniformBasis L bases basis) stable
            supply.choose supply.absent nonempty
        exact ⟨correct,hidden,fast,environment,network,targets,
          RichSeedFamilyFast.compiledProtocol_fast_three L property B participants allP learners
            anchor anchorListed (fun _ => bases) (uniformBasis L bases basis) stable
            supply.choose supply.absent nonempty⟩
      · obtain ⟨correct,hidden,fast,environment,network⟩ :=
          EmptySeedFast.contracts (T L) B participants allP learners anchor stable
        exact ⟨correct,hidden,fast,environment,network,
          EmptySeedFast.within_four (T L) B participants allP learners anchor stable nonempty,
          EmptySeedFast.fast_three (T L) B participants allP learners anchor stable nonempty⟩

/-- The returned executable history checker, original protocol contracts,
every optimal slow target, actual fast-three targets, and matching lower
bound all refer to the same deterministically selected protocol. -/
theorem compile_spec
    (L : Semifilter P) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V) (anchorListed : anchor ∈ learners)
    (bases : List (List P)) (basis : Basis L bases) (B : V → Nat)
    (stable : LocalEnvStable (T L) κTop B) (supply : FreshSupply V)
    (nonempty : ∃ M, Environment B (T L) κTop 0 M)
    (targets : ∃ x : Target (T L), x.learner ∈ learners) :
    let output := compile participants allP learners anchor bases supply
    let Proto := selectedProtocol L participants allP learners anchor anchorListed bases basis B stable supply
    Guarantees L B learners output.depth Proto ∧
      (∀ M, output.checkHistory M.history = true ↔ M ∈ Proto.executions) ∧
      ∀ cap, RealizableOn (T L) (Environment B (T L) κTop 0) learners cap → output.depth ≤ cap := by
  dsimp only
  refine ⟨selectedProtocol_guarantees L participants allP learners anchor anchorListed bases basis B
    stable supply nonempty,compile_check_spec L participants allP learners anchor anchorListed
      bases basis B stable supply,?_⟩
  rw [compile_depth]
  exact (InfinitePayloadDepthClassification.depthCheck_optimum_budget L B participants allP learners
    anchor anchorListed bases basis supply targets).2

/-- info: 'ModalDistribution.LowerBound.ConstantTotalRuleCompiler.compile_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compile_spec

end ModalDistribution.LowerBound.ConstantTotalRuleCompiler
