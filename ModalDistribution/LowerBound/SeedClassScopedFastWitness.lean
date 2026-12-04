import ModalDistribution.LowerBound.SeedClassScopedFastTargets
import ModalDistribution.LowerBound.SeedClassScopedStartupSafety
import ModalDistribution.LowerBound.SeedReadyFastWitness

/-! # All-live fast delivery at depth three

The initial layer has one actual proposal and one fresh, value-independent
startup announcement at every other participant. Every public echo observes
that entire layer, and the fast delivery observes every echo. The depths are
one, two, and three. Ordinary completion preserves the unique proposal and
the designated delivery, and supplies the original environment and `ThyLive`.
These fast witnesses do not impose the slow-target `AfterProposal` condition.
-/

namespace ModalDistribution.LowerBound.SeedClass.Scoped.Fast.Witness

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open HBB4.Stable.Construction (append mem_append append_mem append_subset append_sequential_iff)
open SeedReady.Fast.Witness
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq (W P V)]

theorem prefix_rules
    (F : H P V) (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (code : Code V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (rows : FixedRowsOn T κ B (fun a => a ∈ learners) code)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (unary : Startup.Unary F (fun a => a ∈ learners) code)
    (proposer receiver : P) (a v : V) (member : a ∈ learners) :
    SeedClass.Fast.Rules F T κ B (fun a => a ∈ learners) code (SeedReady.freshTag F)
      (runHistory participants proposer receiver a v (SeedReady.freshTag F)) := by
  let I := initial participants proposer v (SeedReady.freshTag F)
  have present := initial_present participants allP proposer v (SeedReady.freshTag F)
  have safe : ∀ b ∈ learners, ExposureSeedSafety.Safe F I T κ B b v := by
    intro b hb
    exact Startup.safe_of_startup T κ B exposure stable F participants allP values allV learners
      checks code rows unary (SeedReady.Startup.freshTag_spec F) I hb proposer present
  intro w hw A label
  rcases mem_append.mp hw with rfl | old
  · apply SeedClass.Fast.Step.fast a v rfl member
    intro q _
    exact ⟨_,parallel_mem I participants (fun _ => .some ⟨.echo,[v]⟩) (allP q),rfl,rfl⟩
  · rcases mem_parallel.mp old with ⟨q,_,rfl⟩ | old
    · refine SeedClass.Fast.Step.publicEcho v rfl ⟨_,present.1,rfl⟩ I.hered safe ?_
      intro t ht _ u lab
      rcases mem_parallel.mp ht with ⟨r,_,rfl⟩ | empty
      · rcases lab with pub | ⟨c,_,priv⟩
        · by_cases same : r = proposer <;>
            simp [World.event,initialLabel,same,SeedReady.Fast.startupAtom] at pub
        · by_cases same : r = proposer
          · simp [World.event,initialLabel,same,echoAtom] at priv
          · simp only [World.event,initialLabel,if_neg same] at priv
            have args := congrArg Signature.Event.args (MaybeEvent.some.inj priv)
            change [] = [u] at args
            cases args
      · exact (mem_emptyHist _ empty).elim
    · rcases mem_parallel.mp old with ⟨q,_,rfl⟩ | empty
      · by_cases same : q = proposer
        · exact SeedClass.Fast.Step.proposal v (by simp [initialLabel,same])
        · exact SeedClass.Fast.Step.startup (by simp [initialLabel,same,SeedClass.Fast.startupAtom]) rfl
      · exact (mem_emptyHist _ empty).elim

/-- The concrete fast good case has exactly one proposal world, every
participant live, an honest designated cone, and fast-delivery depth three. -/
theorem fast_three
    (F : H P V) (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (code : Code V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (rows : FixedRowsOn T κ B (fun a => a ∈ learners) code)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : SeedClass.Fast.Clean F) (seedInput : SeedInput F (fun a => a ∈ learners) code) (unary : Startup.Unary F (fun a => a ∈ learners) code)
    (nonempty : ∃ M, Environment B T κ 0 M)
    (proposer receiver : P) (a v : V) (member : a ∈ learners) :
    let Proto := protocol F T κ B participants allP values allV learners code
      exposure stable rows checks clean seedInput
    ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧
      (∀ p h, IsLive (symbols 0).toBase M p h) ∧
      (M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      (∃ s ∈ M.history.val, s.place = proposer ∧ s.event = .some ⟨.propose,[v]⟩ ∧
        ∀ w ∈ M.history.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols 0).deliverFast a v) ∧
        d.place = receiver ∧ HonestCone d ∧ worldDepth d = 3 := by
  let Proto := protocol F T κ B participants allP values allV learners code
    exposure stable rows checks clean seedInput
  let H := runHistory participants proposer receiver a v (SeedReady.freshTag F)
  let M₀ := PaddedEcho.run T κ ∅ H
  have rules : M₀ ∈ Proto.executions := prefix_rules F T κ B participants allP values allV learners
    code exposure stable rows checks unary proposer receiver a v member
  obtain ⟨M₁,valid₁⟩ := nonempty
  have seq (p : P) : isSequential p H.val := prefix_sequential participants proposer receiver a v (SeedReady.freshTag F) p
  have valid : Proto.env M₀ := ExposureProfileEnvironment.environment_of_sequential_mono
    exposure stable valid₁ rfl (PaddedEcho.run_corr ..) (fun p _ => seq p)
  obtain ⟨M,run,envFair,env,_,_,live,sub,control⟩ :=
    Proto.fair_completion M₀ rules valid Set.univ (fun p _ => seq p)
  let s : W P V := (proposer,.some ⟨.propose,[v]⟩,emptyHist.val)
  have sH : s ∈ H.val := append_subset _ _ _ s
    (parallel_subset _ _ _ s (initial_present participants allP proposer v (SeedReady.freshTag F)).1)
  have sM := sub s sH
  let d := delivery participants proposer receiver a v (SeedReady.freshTag F)
  have dH : d ∈ H.val := append_mem ..
  have dM := sub d dH
  refine ⟨M,run,env,envFair,fun p h => (live p h).mpr trivial,envFair.1,
    ⟨s,sM,rfl,rfl,?_⟩,d,dM,ofEvent_iff.mpr ⟨rfl,dM⟩,rfl,?_,
    delivery_depth participants allP proposer receiver a v (SeedReady.freshTag F)⟩
  · intro w hw u label
    by_cases old : w ∈ H.val
    · exact prefix_proposal participants proposer receiver a v (SeedReady.freshTag F) old label
    · exact ((control w hw old).2 u label).elim
  · intro p
    exact seq p

/-- info: 'ModalDistribution.LowerBound.SeedClass.Scoped.Fast.Witness.fast_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fast_three

end ModalDistribution.LowerBound.SeedClass.Scoped.Fast.Witness
