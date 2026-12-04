import ModalDistribution.LowerBound.ConstantTotal.InfinitePayloadDepthClassification
import ModalDistribution.LowerBound.ConstantTotal.EmptySeedFastProtocol
import ModalDistribution.LowerBound.ConstantTotal.EmptySeedFastExecutable
import ModalDistribution.LowerBound.ConstantTotal.HubFastDepthThree

/-! # All original guarantees at the computed infinite-payload optimum

Every branch uses one fixed protocol for all protected targets and payloads.
The same selected protocol has actual all-live fast witnesses at depth three.
-/

namespace ModalDistribution.LowerBound.ConstantTotalOptimalProtocol

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open DepthTwoClassification (T Hub Pair)
open DepthTwoClassification.Executable (Basis boundaryCheck boundaryCheck_spec)
open DepthThreeQuorumCheck (depthCheck doubleTripleCheck doubleTripleCheck_spec)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open TopologyDepth.Synthesis (Target Within)
open RichSeedFamilyFast.Executable (FreshSupply)
open SeedProtectedOptimum (RealizableOn)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]

def FastAtThree (Proto : Protocol (signature V) P (symbols 0).toBase) (learners : List V) : Prop :=
  ∀ proposer receiver : P, ∀ a v : V, a ∈ learners →
    ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧
      (∀ p h, IsLive (symbols 0).toBase M p h) ∧
      (M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      (∃ s ∈ M.history.val, s.place = proposer ∧ s.event = .some ⟨.propose,[v]⟩ ∧
        ∀ w ∈ M.history.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols 0).deliverFast a v) ∧
        d.place = receiver ∧ HonestCone d ∧ worldDepth d = 3

structure Guarantees (L : Semifilter P) (B : V → Nat) (learners : List V) (cap : Nat)
    (Proto : Protocol (signature V) P (symbols 0).toBase) : Prop where
  correct : HBB4.Local.CorrectOn Proto (fun a => a ∈ learners)
  hidden : Proto.HidingCompletion
  fast : HBB4.HeterogeneousRecovery.Pooled.FastGuarantees Proto (fun a => a ∈ learners)
  environment : Proto.env = Environment B (T L) κTop 0
  network : ∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb
  slowTargets : ∀ x : Target (T L), x.learner ∈ learners →
    ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within cap x M
  fastTargets : FastAtThree Proto learners

omit [DecidableEq P] [DecidableEq V] in
theorem hub_guarantees (L : Semifilter P) (hub : Hub L) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V) :
    ∃ Proto, Guarantees L B learners 2 Proto := by
  obtain ⟨p,common,U,hu,W,hw,only⟩ := hub
  have every : ∀ a Q, Q ∈ ((T (V := V) L) a).quorums → p ∈ Q := fun _ => common
  let Proto := HubFast.protocol (T L) κTop p participants allP learners
  obtain ⟨correct,hidden,fast,network,targets⟩ :=
    HubFast.combined (T L) κTop p every participants allP learners
  have environment : Proto.env = Environment B (T L) κTop 0 :=
    HubFast.standard_environment_eq_budget (T L) p every (a := anchor) (b := anchor)
      hu hw only B participants allP learners
  exact ⟨Proto,⟨correct,hidden,fast,environment,network,targets,
    HubFast.fast_three (T L) κTop p participants allP learners⟩⟩

omit [DecidableEq V] in
theorem pair_guarantees (L : Semifilter P) (pair : Pair L) (B : V → Nat)
    (learners : List V) (anchor : V) :
    ∃ Proto, Guarantees L B learners 2 Proto := by
  obtain ⟨p,q,different,cover,full⟩ := pair
  letI : Nonempty V := ⟨anchor⟩
  letI : PairToken.TwoParticipants P := ⟨p,q,different,cover⟩
  obtain ⟨correct,hidden,fast,environment,network,targets⟩ :=
    PairToken.Fast.combined_budget (T L) (fun _ => full) learners B
  exact ⟨PairToken.Fast.protocol (T L) κTop learners,
    ⟨correct,hidden,fast,environment,network,targets,
      PairToken.Fast.fast_three (T L) κTop learners⟩⟩

theorem three_guarantees (L : Semifilter P)
    (triple : TripleQuorumLower.DoubleTripleIntersection L) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V) (member : anchor ∈ learners)
    (bases : List (List P)) (basis : Basis L bases) (supply : FreshSupply V)
    (stable : LocalEnvStable (T L) κTop B)
    (nonempty : ∃ M, Environment B (T L) κTop 0 M) :
    ∃ Proto, Guarantees L B learners 3 Proto := by
  have uniform : ExposureProfileEnvironment.QuorumBasis (T (V := V) L) (fun _ => bases) :=
    ⟨fun _ Q hq => basis.sound Q hq,fun _ Q hq => basis.covers Q hq⟩
  obtain ⟨Proto,correct,hidden,fast,env,network,slow,actual⟩ :=
    RichSeedFamilyFast.compile_fast L ((DepthThreeClassification.doubleTriple_iff L).mp triple)
      B participants allP learners anchor member (fun _ => bases) uniform stable
      supply.choose supply.absent nonempty
  exact ⟨Proto,⟨correct,hidden,fast,env,network,slow,actual⟩⟩

theorem four_guarantees (L : Semifilter P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V) (stable : LocalEnvStable (T L) κTop B)
    (nonempty : ∃ M, Environment B (T L) κTop 0 M) :
    ∃ Proto, Guarantees L B learners 4 Proto := by
  let Proto := EmptySeedFast.protocol (T L) B participants allP learners anchor stable
  obtain ⟨correct,hidden,fast,env,network⟩ :=
    EmptySeedFast.contracts (T L) B participants allP learners anchor stable
  exact ⟨Proto,⟨correct,hidden,fast,env,network,
    EmptySeedFast.within_four (T L) B participants allP learners anchor stable nonempty,
    EmptySeedFast.fast_three (T L) B participants allP learners anchor stable nonempty⟩⟩

/-- A single selected protocol attains the computed cap with every original
contract, and no original correct hiding-completable protocol has a smaller
worst-target cap. Every branch has separate executable rule evaluators. -/
theorem synthesize_optimal_protocol (L : Semifilter P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V) (member : anchor ∈ learners)
    (bases : List (List P)) (basis : Basis L bases) (supply : FreshSupply V)
    (stable : LocalEnvStable (T L) κTop B)
    (nonempty : ∃ M, Environment B (T L) κTop 0 M)
    (targets : ∃ x : Target (T L), x.learner ∈ learners) :
    (∃ Proto, Guarantees L B learners (depthCheck participants bases) Proto) ∧
      ∀ cap, RealizableOn (T L) (Environment B (T L) κTop 0) learners cap →
        depthCheck participants bases ≤ cap := by
  refine ⟨?_,(InfinitePayloadDepthClassification.depthCheck_optimum_budget L B participants allP
    learners anchor member bases basis supply targets).2⟩
  have boundarySpec := boundaryCheck_spec L participants allP bases basis
  have tripleSpec := doubleTripleCheck_spec L bases basis
  unfold depthCheck
  split
  · rename_i yes
    rcases boundarySpec.mp yes with hub | pair
    · exact hub_guarantees L hub B participants allP learners anchor
    · exact pair_guarantees L pair B learners anchor
  · split
    · rename_i _ yes
      exact three_guarantees L (tripleSpec.mp yes) B participants allP learners anchor member
        bases basis supply stable nonempty
    · exact four_guarantees L B participants allP learners anchor stable nonempty

/-- info: 'ModalDistribution.LowerBound.ConstantTotalOptimalProtocol.synthesize_optimal_protocol' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms synthesize_optimal_protocol

end ModalDistribution.LowerBound.ConstantTotalOptimalProtocol
