import ModalDistribution.LowerBound.ExposureOptimum.ChangingExposureWitnessPruning
import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerFastWitness
import ModalDistribution.LowerBound.ContinuationKernel.FiniteContinuationEnrichment

/-! # Fresh initial announcements for the changing-exposure compiler

The seed is enlarged by one value-independent initial announcement at each
participant. Existing delivery tuples and their exact causal cones are
unchanged. With the enriched continuation checks, the full initial layer
permits the public echoes needed by the one-proposal fast witness.
-/

namespace ModalDistribution.LowerBound.ChangingExposureStartup

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open ChangingExposureParameters (Parameters)
open ChangingExposureWitnessPruning (UnaryRelevant)
open GuardedLearnerFast.Compiler (NormalizedSeed)
open SeedReady.Fast.Witness
open scoped Formula PreHistory

variable {P V : Type}

abbrev Hist (P V : Type) := History P (signature V).EventType

def announcements (participants : List P) (tag : Nat) : Hist P V :=
  parallel emptyHist participants (fun _ => .some (SeedReady.Startup.atom tag))

def enrich (participants : List P) (F : Hist P V) : Hist P V :=
  unionHist F (announcements participants (SeedReady.freshTag F))

theorem subset (participants : List P) (F : Hist P V) : F.val ⊆ (enrich participants F).val :=
  fun _ hw => mem_unionHist.mpr (Or.inl hw)

theorem startup_mem (participants : List P) (allP : ∀ p, p ∈ participants)
    (F : Hist P V) (p : P) :
    (p,.some (SeedReady.Startup.atom (SeedReady.freshTag F)),PreHistory.empty) ∈
      (enrich participants F).val :=
  mem_unionHist.mpr (Or.inr (parallel_mem emptyHist participants _ (allP p)))

theorem slow_mem_iff (participants : List P) (F : Hist P V)
    {d : World P (signature V).EventType} {a v : V}
    (label : d.event = .some ⟨.deliverSlow,[a,v]⟩) :
    d ∈ (enrich participants F).val ↔ d ∈ F.val := by
  constructor
  · intro member
    rcases mem_unionHist.mp member with old | extra
    · exact old
    · rcases mem_parallel.mp extra with ⟨p,_,rfl⟩ | impossible
      · cases label
      · exact (mem_emptyHist _ impossible).elim
  · exact subset participants F d

theorem normalized (participants : List P) (F : Hist P V) (normal : NormalizedSeed F) :
    NormalizedSeed (enrich participants F) := by
  intro w member
  rcases mem_unionHist.mp member with old | extra
  · exact normal w old
  · rcases mem_parallel.mp extra with ⟨p,_,rfl⟩ | impossible
    · exact Or.inr ⟨SeedReady.freshTag F+2,rfl⟩
    · exact (mem_emptyHist _ impossible).elim

theorem input (participants : List P) (F : Hist P V)
    (κ : Correlation (signature V) P) (learners : List V)
    (original : HonestExposureProvenance.SeedInput κ F (fun a => a ∈ learners)) :
    HonestExposureProvenance.SeedInput κ (enrich participants F) (fun a => a ∈ learners) := by
  intro d hd a v label relevant
  exact original d ((slow_mem_iff participants F label).mp hd) a v label relevant

theorem unary (participants : List P) (F : Hist P V)
    (κ : Correlation (signature V) P) (learners : List V)
    (original : UnaryRelevant κ F learners) : UnaryRelevant κ (enrich participants F) learners := by
  intro d hd a v label relevant
  exact original d ((slow_mem_iff participants F label).mp hd) a v label relevant

variable [Nonempty P]

theorem agreement (participants : List P) (F : Hist P V)
    (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (original : SeedClass.OriginalSeedAgreement F T κ B) :
    SeedClass.OriginalSeedAgreement (enrich participants F) T κ B := by
  intro d hd e he a b v u left right valid edge
  exact original d ((slow_mem_iff participants F left).mp hd)
    e ((slow_mem_iff participants F right).mp he) a b v u left right valid edge

variable [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

/-- Startup enrichment preserves every original compiler condition. -/
theorem parameters (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B) (F : Hist P V)
    (original : Parameters T table B participants values learners bases F) :
    Parameters T table B participants values learners bases (enrich participants F) := by
  refine ⟨input participants F (fromTable table) learners original.1,
    agreement participants F T (fromTable table) B original.2.1,?_⟩
  exact FiniteContinuationEnrichment.enrich T participants allP values allV learners bases basis table B
    stable F (enrich participants F) (subset participants F)
    (fun d hd _ _ label => (slow_mem_iff participants F label).mp hd) original.2.2

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem target (participants : List P) (F : Hist P V) {T : Topology (signature V) P}
    {cap : Nat} {x : TopologyDepth.Synthesis.Target T} (original : SeedReady.SeedTarget F cap x) :
    SeedReady.SeedTarget (enrich participants F) cap x := by
  obtain ⟨d,member,rest⟩ := original
  exact ⟨d,subset participants F d member,rest⟩

omit [Nonempty P] [DecidableEq V] in
theorem initial_anchored (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (F : Hist P V) (proposer : P) (v : V) :
    (initial participants proposer v (SeedReady.freshTag F)).val ⊆
      (InitialContinuationAnchors.anchors participants values (enrich participants F)).val := by
  intro w member
  rcases mem_parallel.mp member with ⟨p,_,rfl⟩ | impossible
  · by_cases same : p = proposer
    · simp only [initialLabel,if_pos same]
      exact InitialContinuationAnchors.proposal_initial participants allP values allV _ p v
    · simp only [initialLabel,if_neg same]
      exact InitialContinuationAnchors.seed_subset participants values _ _ (startup_mem participants allP F p)
  · exact (mem_emptyHist _ impossible).elim

/-- The strengthened guard holds before the depth-two public echoes. The
proof uses an invariant of every continuation, rather than a seed-only test. -/
theorem initial_guard (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (F : Hist P V) (unaryF : UnaryRelevant (fromTable table) F learners)
    (checks : FiniteContinuationChecks.Checks T table B participants values learners bases
      (InitialContinuationAnchors.anchors participants values (enrich participants F)) (enrich participants F))
    (proposer : P) (a v : V) (learner : a ∈ learners) :
    FiniteContinuationGuard.Guard participants values learners bases table B
      (InitialContinuationAnchors.anchors participants values (enrich participants F)) (enrich participants F)
      (initial participants proposer v (SeedReady.freshTag F)) a v := by
  let G := enrich participants F
  let I := initial participants proposer v (SeedReady.freshTag F)
  have present := initial_present participants allP proposer v (SeedReady.freshTag F)
  apply FiniteContinuationStartup.guard_of_initial_avoiders T table B participants allP values allV
    learners bases basis stable (InitialContinuationAnchors.anchors participants values G) G I
    (InitialContinuationAnchors.seed_subset participants values G)
    (initial_anchored participants allP values allV F proposer v)
    (InitialContinuationAnchors.proposal_initial participants allP values allV G) checks learner
  intro d hd b u label different relevant p
  have old := (slow_mem_iff participants F label).mp hd
  by_cases same : p = proposer
  · subst p
    refine ⟨_,present.1,rfl,rfl,?_⟩
    intro member
    exact different (unaryF d old b u label relevant _ member v rfl)
  · refine ⟨_,present.2 p same,rfl,rfl,?_⟩
    intro member
    have seed : (p,.some (SeedReady.Startup.atom (SeedReady.freshTag F)),PreHistory.empty) ∈ F.val := by
      rcases mem_coneHist.mp member with equal | before
      · exact equal ▸ old
      · exact F.time_subset old _ before
    exact SeedReady.Startup.freshTag_spec F _ seed rfl

/-- The exact slow seed, original environment, and original fast labels
coexist with an honest depth-three fast delivery having one actual proposal. -/
theorem fast_three (T : Topology (signature V) P) (table : Table P V) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (stable : LocalEnvStable T (fromTable table) B)
    (F : Hist P V) (normal : NormalizedSeed F)
    (original : Parameters T table B participants values learners bases F)
    (unaryF : UnaryRelevant (fromTable table) F learners)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M)
    (proposer receiver : P) (a v : V) (learner : a ∈ learners) :
    let G := enrich participants F
    let prepared := parameters T table B participants allP values allV learners bases basis stable F original
    let Proto := GuardedLearnerFast.Compiler.protocol G T participants allP values allV learners
      bases basis table B stable (normalized participants F normal) prepared
    ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧
      (∀ p h, IsLive (symbols 0).toBase M p h) ∧
      (M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      (∃ s ∈ M.history.val, s.place = proposer ∧ s.event = .some ⟨.propose,[v]⟩ ∧
        ∀ w ∈ M.history.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols 0).deliverFast a v) ∧
        d.place = receiver ∧ HonestCone d ∧ worldDepth d = 3 := by
  let prepared := parameters T table B participants allP values allV learners bases basis stable F original
  exact GuardedLearnerFast.Witness.fast_three (enrich participants F) T participants allP values allV
    learners bases basis table B stable (normalized participants F normal) prepared nonempty
    (SeedReady.freshTag F) (startup_mem participants allP F) proposer receiver a v learner
    (fun b member => initial_guard T table B participants allP values allV learners bases basis stable
      F unaryF prepared.2.2 proposer b v member)

/-- info: 'ModalDistribution.LowerBound.ChangingExposureStartup.fast_three'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fast_three

end ModalDistribution.LowerBound.ChangingExposureStartup
