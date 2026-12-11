import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerFastCompiler
import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationStartup
import ModalDistribution.LowerBound.SeedCompiler.SeedReadyFastWitness

/-! # A one-proposal, depth-three witness for guarded public fast delivery

The initial announcements are exact permitted seed tuples. They carry no
payload. The witness has one actual proposal, a parallel layer of public
echoes, and the original fast-delivery label. Ordinary completion preserves
that cone and its unique proposal. This module separates the run proof from
the parameter-enrichment theorem that permits the announcements.
-/

namespace ModalDistribution.LowerBound.GuardedLearnerFast.Witness

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open HBB4.FrozenRecovery.Concrete (own_iff)
open HBB4.Stable.Construction (append mem_append append_mem append_subset)
open SeedReady.Fast.Witness
open GuardedLearner (Hist)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P]

theorem prefix_rules (cfg : Config P V)
    (participants : List P) (allP : ∀ p, p ∈ participants) (tag : Nat)
    (startup : ∀ p, (p,.some (SeedReady.Startup.atom tag),PreHistory.empty) ∈ cfg.seed.val)
    (proposer receiver : P) (a v : V) (learner : a ∈ cfg.learners)
    (guarded : ∀ b ∈ cfg.learners, cfg.guarded (initial participants proposer v tag) b v) :
    Rules cfg (runHistory participants proposer receiver a v tag) := by
  let I := initial participants proposer v tag
  have present := initial_present participants allP proposer v tag
  have nonemptyI : ∃ w, w ∈ I.val := ⟨_,present.1⟩
  intro w hw event label
  rcases mem_append.mp hw with rfl | old
  · refine Step.late (.fast a v) rfl ?_ ?_ ?_
    · exact (echoes participants proposer v tag).hered
    · exact ⟨_,parallel_subset I participants _ _ present.1⟩
    refine ⟨rfl,learner,?_⟩
    intro q _
    exact ⟨_,parallel_mem I participants (fun _ => .some ⟨.echo,[v]⟩) (allP q),rfl,rfl⟩
  · rcases mem_parallel.mp old with ⟨q,_,rfl⟩ | old
    · refine Step.late (.publicEcho v) rfl ?_ ?_ ?_
      · exact I.hered
      · exact nonemptyI
      refine ⟨rfl,Or.inl ⟨_,present.1,rfl⟩,guarded,?_,?_⟩
      · intro b u owned
        obtain ⟨t,ht,_,echo⟩ := own_iff.mp owned
        rcases mem_parallel.mp ht with ⟨r,_,rfl⟩ | empty
        · by_cases same : r = proposer <;>
            simp [World.event,initialLabel,same,GuardedLearner.echoAtom,SeedReady.Fast.startupAtom] at echo
        · exact (mem_emptyHist _ empty).elim
      · intro u owned
        obtain ⟨t,ht,_,echo⟩ := own_iff.mp owned
        rcases mem_parallel.mp ht with ⟨r,_,rfl⟩ | empty
        · by_cases same : r = proposer <;>
            simp [World.event,initialLabel,same,SeedReady.Fast.startupAtom] at echo
        · exact (mem_emptyHist _ empty).elim
    · rcases mem_parallel.mp old with ⟨q,_,rfl⟩ | empty
      · by_cases same : q = proposer
        · exact Step.proposal v (by simp [initialLabel,same])
        · apply Step.seed
          have hs := startup q
          simp only [initialLabel,ite_eq_right same,SeedReady.Fast.startupAtom,SeedReady.Startup.atom] at hs ⊢
          exact hs
      · exact (mem_emptyHist _ empty).elim

variable [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

/-- Once the startup permissions and the guard are established, this is an
honest fast delivery with exactly one proposal world, at any requested
participant, at depth three, in an all-live fair run. -/
theorem fast_three
    (F : Hist P V) (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : ExposureProfileEnvironment.QuorumBasis T bases)
    (table : ExposureProfileEnvironment.Table P V) (B : V → Nat)
    (stable : LocalEnvStable T (ExposureProfileEnvironment.fromTable table) B)
    (normal : Compiler.NormalizedSeed F)
    (parameters : ChangingExposureParameters.Parameters T table B participants values learners bases F)
    (nonempty : ∃ M, Environment B T (ExposureProfileEnvironment.fromTable table) 0 M)
    (tag : Nat)
    (startup : ∀ p, (p,.some (SeedReady.Startup.atom tag),PreHistory.empty) ∈ F.val)
    (proposer receiver : P) (a v : V) (learner : a ∈ learners)
    (guarded : ∀ b ∈ learners,
      FiniteContinuationGuard.Guard participants values learners bases table B
        (InitialContinuationAnchors.anchors participants values F) F
        (initial participants proposer v tag) b v) :
    let Proto := Compiler.protocol F T participants allP values allV learners bases basis
      table B stable normal parameters
    ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧
      (∀ p h, IsLive (symbols 0).toBase M p h) ∧
      (M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      (∃ s ∈ M.history.val, s.place = proposer ∧ s.event = .some ⟨.propose,[v]⟩ ∧
        ∀ w ∈ M.history.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols 0).deliverFast a v) ∧
        d.place = receiver ∧ HonestCone d ∧ worldDepth d = 3 := by
  let Proto := Compiler.protocol F T participants allP values allV learners bases basis
    table B stable normal parameters
  let H := runHistory participants proposer receiver a v tag
  let M₀ := PaddedEcho.run T (ExposureProfileEnvironment.fromTable table) ∅ H
  have rules : M₀ ∈ Proto.executions := prefix_rules
    (Compiler.config F T participants values allV learners bases table B)
    participants allP tag startup proposer receiver a v learner guarded
  obtain ⟨M₁,valid₁⟩ := nonempty
  have seq (p : P) : isSequential p H.val := prefix_sequential participants proposer receiver a v tag p
  have valid : Proto.env M₀ := ExposureProfileEnvironment.environment_of_sequential_mono
    (ExposureProfileEnvironment.table_exposure table) stable valid₁ rfl (PaddedEcho.run_corr ..)
    (fun p _ => seq p)
  obtain ⟨M,run,envFair,env,_,_,live,sub,control⟩ :=
    Proto.fair_completion M₀ rules valid Set.univ (fun p _ => seq p)
  let s : W P V := (proposer,.some ⟨.propose,[v]⟩,emptyHist.val)
  have sH : s ∈ H.val := append_subset _ _ _ s
    (parallel_subset _ _ _ s (initial_present participants allP proposer v tag).1)
  have sM := sub s sH
  let d := delivery participants proposer receiver a v tag
  have dH : d ∈ H.val := append_mem ..
  have dM := sub d dH
  refine ⟨M,run,env,envFair,fun p h => (live p h).mpr trivial,envFair.1,
    ⟨s,sM,rfl,rfl,?_⟩,d,dM,ofEvent_iff.mpr ⟨rfl,dM⟩,rfl,?_,
    delivery_depth participants allP proposer receiver a v tag⟩
  · intro w hw u label
    by_cases old : w ∈ H.val
    · exact prefix_proposal participants proposer receiver a v tag old label
    · exact ((control w hw old).2 u label).elim
  · intro p
    exact seq p

end ModalDistribution.LowerBound.GuardedLearnerFast.Witness
