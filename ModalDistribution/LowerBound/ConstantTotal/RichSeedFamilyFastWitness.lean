import ModalDistribution.LowerBound.ConstantTotal.RichSeedFamilyProtocol
import ModalDistribution.LowerBound.SeedCompiler.SeedReadyFastWitness

/-! # An all-live fast delivery at depth three for the infinite-family protocol

Initial public echoes observe a proposal at one participant and a distinct
startup announcement at every other participant. Any admissible graft of a
rich candidate seed has a sequential quorum author. That author compares its
startup/proposal tuple with its candidate attestation, forcing the candidate
payload to equal the actual proposal payload. No payload list is needed.
-/

namespace ModalDistribution.LowerBound.RichSeedFamilyFast.Witness

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.Stable.Construction (append_mem append_subset mem_append)
open RichSeedFamilySafety (Template RootSafe)
open RichSeedFiniteSlices (Eligible)
open SeedReady (readyAtom)
open SeedReady.Fast (echoAtom startupAtom)
open SeedReady.Fast.Witness (parallel_mem parallel_subset mem_parallel initialLabel initial initial_present
  runHistory delivery prefix_proposal prefix_sequential delivery_depth)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P]

theorem initial_safe (L : Semifilter P) (templates : List (Template P V))
    (eligible : ∀ t ∈ templates, Eligible L t) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (anchor : V) (proposer : P) (v : V) :
    SeedFamilySafety.Safe (RichSeedFamilySafety.family templates)
      (initial participants proposer v 2) (T L) κTop B anchor v := by
  apply (RichSeedFamilySafety.safe_iff_roots templates (T L) B
    (initial participants proposer v 2) anchor v).mpr
  intro t listed u valid
  let I := initial participants proposer v 2
  let C := t.history u
  let J := unionHist I C
  have quorum := (eligible t listed).1
  obtain ⟨p,hp,_,sequential⟩ := DoubleTripleSeedSafety.sequential_hit L B anchor valid quorum quorum
  let s : W P V := (p,initialLabel proposer v 2 p,emptyHist.val)
  let e := DoubleTripleSeedConstruction.ack t.participants t.proposer t.deliverer u p
  have sI : s ∈ I.val := parallel_mem emptyHist participants (initialLabel proposer v 2) (allP p)
  have eC : e ∈ C.val := append_subset _ _ _ _
    (DoubleTripleSeedConstruction.ack_mem t.participants t.proposer t.deliverer u hp)
  have sJ : s ∈ J.val := mem_unionHist.mpr (Or.inl sI)
  have eJ : e ∈ J.val := mem_unionHist.mpr (Or.inr eC)
  have ack : DoubleTripleSeedSafety.Attest u e :=
    DoubleTripleSeedConstruction.ack_ok t.participants t.proposer t.deliverer u p
  by_cases same : p = proposer
  · have proposal : DoubleTripleSeedSafety.Initial v s :=
      ⟨rfl,Or.inl (by simp [s,initialLabel,same])⟩
    exact DoubleTripleSeedSafety.sequential_initial_attest sequential sJ eJ rfl rfl proposal ack
  · have startup : s.event = .some (startupAtom 2) := by simp [s,initialLabel,same]
    rcases sequential s e sJ eJ rfl rfl with before | after | equal
    · rcases (ack.2 s before).2 with proposal | vote
      · cases startup.symm.trans proposal
      · cases startup.symm.trans vote
    · exact (mem_emptyHist e after).elim
    · have labels := startup.symm.trans (equal ▸ ack.1)
      cases labels

theorem prefix_rules
    (L : Semifilter P) (templates : List (Template P V))
    (eligible : ∀ t ∈ templates, Eligible L t) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V)
    (proposer receiver : P) (a v : V) (member : a ∈ learners) :
    Rules templates (T L) B (fun a => a ∈ learners) anchor
      (runHistory participants proposer receiver a v 2) := by
  let I := initial participants proposer v 2
  have present := initial_present participants allP proposer v 2
  have safe := initial_safe L templates eligible B participants allP anchor proposer v
  intro w hw A label
  rcases mem_append.mp hw with rfl | old
  · apply Step.fast a v rfl member
    intro q _
    exact ⟨_,parallel_mem I participants (fun _ => .some (echoAtom 2 v)) (allP q),rfl,rfl⟩
  · rcases mem_parallel.mp old with ⟨q,_,rfl⟩ | old
    · refine Step.echo v rfl ⟨_,present.1,rfl⟩ I.hered safe ?_
      intro t ht _ u echo
      rcases mem_parallel.mp ht with ⟨r,_,rfl⟩ | empty
      · by_cases same : r = proposer <;>
          simp [World.event,initialLabel,same,echoAtom,startupAtom] at echo
      · exact (mem_emptyHist _ empty).elim
    · rcases mem_parallel.mp old with ⟨q,_,rfl⟩ | empty
      · by_cases same : q = proposer
        · exact Step.proposal v (by simp [initialLabel,same])
        · exact Step.startup (by simp [initialLabel,same]) rfl
      · exact (mem_emptyHist _ empty).elim

variable [DecidableEq (W P V)]

/-- The same infinite-family protocol has a one-proposal all-live fast run
at depth three for every protected learner and every payload. -/
theorem fast_three
    (L : Semifilter P) (triple : DoubleTripleSeedSafety.DoubleTriple L)
    (templates : List (Template P V))
    (eligible : ∀ t ∈ templates, Eligible L t) (hasTemplate : ∃ t, t ∈ templates)
    (B : V → Nat) (stable : LocalEnvStable (T L) κTop B)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V)
    (fresh : List V → V) (fresh_spec : ∀ values, fresh values ∉ values)
    (nonempty : ∃ M, Environment B (T L) κTop 0 M)
    (proposer receiver : P) (a v : V) (member : a ∈ learners) :
    let Proto := protocol L triple templates eligible hasTemplate B stable participants allP
      learners anchor fresh fresh_spec
    ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧
      (∀ p h, IsLive (symbols 0).toBase M p h) ∧
      (M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      (∃ s ∈ M.history.val, s.place = proposer ∧ s.event = .some ⟨.propose,[v]⟩ ∧
        ∀ w ∈ M.history.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols 0).deliverFast a v) ∧
        d.place = receiver ∧ HonestCone d ∧ worldDepth d = 3 := by
  let Proto := protocol L triple templates eligible hasTemplate B stable participants allP
    learners anchor fresh fresh_spec
  let H := runHistory participants proposer receiver a v 2
  let M₀ := PaddedEcho.run (T L) κTop ∅ H
  have rules : M₀ ∈ Proto.executions :=
    prefix_rules L templates eligible B participants allP learners anchor proposer receiver a v member
  obtain ⟨M₁,valid₁⟩ := nonempty
  have seq (p : P) : isSequential p H.val := prefix_sequential participants proposer receiver a v 2 p
  have valid : Proto.env M₀ := ExposureProfileEnvironment.environment_of_sequential_mono
    (by intro _ _ _ _; rfl) stable valid₁ rfl (PaddedEcho.run_corr ..) (fun p _ => seq p)
  obtain ⟨M,run,envFair,env,_,_,live,sub,control⟩ :=
    Proto.fair_completion M₀ rules valid Set.univ (fun p _ => seq p)
  let s : W P V := (proposer,.some ⟨.propose,[v]⟩,emptyHist.val)
  have sH : s ∈ H.val := append_subset _ _ _ s
    (parallel_subset _ _ _ s (initial_present participants allP proposer v 2).1)
  have sM := sub s sH
  let d := delivery participants proposer receiver a v 2
  have dH : d ∈ H.val := append_mem ..
  have dM := sub d dH
  refine ⟨M,run,env,envFair,fun p h => (live p h).mpr trivial,envFair.1,
    ⟨s,sM,rfl,rfl,?_⟩,d,dM,ofEvent_iff.mpr ⟨rfl,dM⟩,rfl,?_,
    delivery_depth participants allP proposer receiver a v 2⟩
  · intro w hw u label
    by_cases old : w ∈ H.val
    · exact prefix_proposal participants proposer receiver a v 2 old label
    · exact ((control w hw old).2 u label).elim
  · intro p
    exact seq p

/-- info: 'ModalDistribution.LowerBound.RichSeedFamilyFast.Witness.fast_three' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fast_three

end ModalDistribution.LowerBound.RichSeedFamilyFast.Witness
