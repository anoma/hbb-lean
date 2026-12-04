import ModalDistribution.LowerBound.SeedCompiler.SeedReadyFastTargets
import ModalDistribution.LowerBound.SeedCompiler.SeedStartupSafety

/-! # All-live fast delivery at depth three

The initial layer has one actual proposal and one fresh, value-independent
startup announcement at every other participant. Every public echo observes
that entire layer, and the fast delivery observes every echo. The depths are
one, two, and three. Ordinary completion preserves the unique proposal and
the designated delivery, and supplies the original environment and `ThyLive`.
These fast witnesses do not impose the slow-target `AfterProposal` condition.
-/

namespace ModalDistribution.LowerBound.SeedReady.Fast.Witness

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open HBB4.Stable.Construction (append mem_append append_mem append_subset append_sequential_iff)
open scoped Formula PreHistory

variable {P V : Type}

/-- Every new world has the same preceding history, while its label may
vary with its author. Duplicate participant entries denote the same world. -/
def parallel {E : Type} (H : History P E) (ps : List P) (label : P → MaybeEvent E) : History P E :=
  ⟨.mk ((ps.map fun p => (p,label p,H.val)) ++ H.val.toList), by
    apply hered_of_closed
    · intro w hw u hu
      rcases List.mem_append.mp hw with new | old
      · obtain ⟨p,_,rfl⟩ := List.mem_map.mp new
        exact List.mem_append.mpr (Or.inr (mem_toList.mpr hu))
      · exact List.mem_append.mpr (Or.inr (mem_toList.mpr
          (H.time_subset (mem_toList.mp old) u hu)))
    · intro w hw
      rcases List.mem_append.mp hw with new | old
      · obtain ⟨p,_,rfl⟩ := List.mem_map.mp new
        exact H.hered
      · exact H.time_hered (mem_toList.mp old)⟩

theorem mem_parallel {E : Type} {H : History P E} {ps : List P} {label : P → MaybeEvent E}
    {w : World P E} : w ∈ (parallel H ps label).val ↔
      (∃ p ∈ ps, w = (p,label p,H.val)) ∨ w ∈ H.val := by
  change w ∈ (ps.map fun p => (p,label p,H.val)) ++ H.val.toList ↔ _
  simp only [List.mem_append,List.mem_map,mem_toList]
  constructor
  · rintro (⟨p,hp,equal⟩ | old)
    · exact Or.inl ⟨p,hp,equal.symm⟩
    · exact Or.inr old
  · rintro (⟨p,hp,equal⟩ | old)
    · exact Or.inl ⟨p,hp,equal.symm⟩
    · exact Or.inr old

theorem parallel_subset {E : Type} (H : History P E) (ps : List P) (label : P → MaybeEvent E) :
    H.val ⊆ (parallel H ps label).val := fun _ hw => mem_parallel.mpr (Or.inr hw)

theorem parallel_mem {E : Type} (H : History P E) (ps : List P) (label : P → MaybeEvent E)
    {p : P} (member : p ∈ ps) : (p,label p,H.val) ∈ (parallel H ps label).val :=
  mem_parallel.mpr (Or.inl ⟨p,member,rfl⟩)

theorem parallel_sequential {E : Type} {H : History P E} {ps : List P} {label : P → MaybeEvent E}
    {p : P} (sequential : isSequential p H.val) : isSequential p (parallel H ps label).val := by
  intro s t hs ht sp tp
  rcases mem_parallel.mp hs with ⟨q,_,rfl⟩ | oldS
  · rcases mem_parallel.mp ht with ⟨r,_,rfl⟩ | oldT
    · have same : q = r := sp.trans tp.symm
      subst r
      exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl oldT)
  · rcases mem_parallel.mp ht with ⟨r,_,rfl⟩ | oldT
    · exact Or.inl oldS
    · exact sequential s t oldS oldT sp tp

theorem parallel_height {E : Type} (H : History P E) (ps : List P) (label : P → MaybeEvent E)
    {p : P} (member : p ∈ ps) :
    PreHistory.height (parallel H ps label).val = PreHistory.height H.val + 1 := by
  apply Nat.le_antisymm
  · apply PreHistory.height_mk_le
    intro w hw
    rcases mem_parallel.mp hw with ⟨q,_,rfl⟩ | old
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (PreHistory.height_lt_of_happensBefore (History.happensBefore_of_mem old))
  · exact Nat.succ_le_of_lt (PreHistory.height_lt_of_happensBefore
      (History.happensBefore_of_mem (parallel_mem H ps label member)))

variable [DecidableEq P]

abbrev H (P V : Type) := History P (signature V).EventType
abbrev W (P V : Type) := World P (signature V).EventType

def initialLabel (proposer : P) (v : V) (tag : Nat) (p : P) : MaybeEvent (signature V).EventType :=
  if p = proposer then .some ⟨.propose,[v]⟩ else .some (startupAtom tag)

def initial (participants : List P) (proposer : P) (v : V) (tag : Nat) : H P V :=
  parallel emptyHist participants (initialLabel proposer v tag)

def echoes (participants : List P) (proposer : P) (v : V) (tag : Nat) : H P V :=
  parallel (initial participants proposer v tag) participants (fun _ => .some (echoAtom tag v))

def delivery (participants : List P) (proposer receiver : P) (a v : V) (tag : Nat) : W P V :=
  (receiver,.some ⟨.deliverFast,[a,v]⟩,(echoes participants proposer v tag).val)

def runHistory (participants : List P) (proposer receiver : P) (a v : V) (tag : Nat) : H P V :=
  append (echoes participants proposer v tag) receiver (.some ⟨.deliverFast,[a,v]⟩)

theorem initial_present (participants : List P) (allP : ∀ p, p ∈ participants)
    (proposer : P) (v : V) (tag : Nat) : Startup.Present (initial participants proposer v tag) proposer v tag := by
  constructor
  · have hs := parallel_mem emptyHist participants (initialLabel proposer v tag) (allP proposer)
    rw [initialLabel,if_pos rfl] at hs; exact hs
  · intro p different
    have hs := parallel_mem emptyHist participants (initialLabel proposer v tag) (allP p)
    simp only [initialLabel,if_neg different,startupAtom] at hs; exact hs

theorem initial_proposal (participants : List P) (proposer : P) (v : V) (tag : Nat)
    {w : W P V} (member : w ∈ (initial participants proposer v tag).val) {u : V}
    (label : w.event = .some ⟨.propose,[u]⟩) :
    w = (proposer,.some ⟨.propose,[v]⟩,emptyHist.val) := by
  rcases mem_parallel.mp member with ⟨p,_,rfl⟩ | empty
  · by_cases same : p = proposer
    · subst p
      simp [initialLabel]
    · simp only [World.event,initialLabel,if_neg same] at label
      cases label
  · exact (mem_emptyHist _ empty).elim

theorem prefix_proposal (participants : List P) (proposer receiver : P) (a v : V) (tag : Nat)
    {w : W P V} (member : w ∈ (runHistory participants proposer receiver a v tag).val) {u : V}
    (label : w.event = .some ⟨.propose,[u]⟩) :
    w = (proposer,.some ⟨.propose,[v]⟩,emptyHist.val) := by
  rcases mem_append.mp member with rfl | old
  · cases label
  · rcases mem_parallel.mp old with ⟨p,_,rfl⟩ | old
    · cases label
    · exact initial_proposal participants proposer v tag old label

theorem prefix_sequential (participants : List P) (proposer receiver : P) (a v : V) (tag : Nat)
    (p : P) : isSequential p (runHistory participants proposer receiver a v tag).val :=
  append_sequential_iff.mpr (parallel_sequential (parallel_sequential
    (fun _ _ member _ _ _ => (mem_emptyHist _ member).elim)))

theorem delivery_depth (participants : List P) (allP : ∀ p, p ∈ participants)
    (proposer receiver : P) (a v : V) (tag : Nat) :
    worldDepth (delivery participants proposer receiver a v tag) = 3 := by
  change PreHistory.height (echoes participants proposer v tag).val = 3
  rw [echoes,parallel_height _ _ _ (allP proposer),initial,parallel_height _ _ _ (allP proposer)]
  rfl

variable [Nonempty P] [DecidableEq (W P V)]

theorem prefix_rules
    (F : H P V) (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (unary : Startup.Unary F) (proposer receiver : P) (a v : V) (member : a ∈ learners) :
    Rules F T κ B (fun a => a ∈ learners) anchor (freshTag F)
      (runHistory participants proposer receiver a v (freshTag F)) := by
  let I := initial participants proposer v (freshTag F)
  have present := initial_present participants allP proposer v (freshTag F)
  have safe := SeedClass.Completion.safe_change_learner_total (b := anchor) total
    (Startup.safe_of_startup T κ B exposure stable F participants allP values allV learners
      checks unary (Startup.freshTag_spec F) I member proposer present)
  intro w hw A label
  rcases mem_append.mp hw with rfl | old
  · apply Step.fast a v rfl member
    intro q _
    exact ⟨_,parallel_mem I participants (fun _ => .some (echoAtom (freshTag F) v)) (allP q),rfl,rfl⟩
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

/-- The concrete fast good case has exactly one proposal world, every
participant live, an honest designated cone, and fast-delivery depth three. -/
theorem fast_three
    (F : H P V) (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V) (anchor : V)
    (exposure : ExposureBased κ) (stable : LocalEnvStable T κ B)
    (total : ∀ p h a b, κ p h a b)
    (checks : ExposureSeedFiniteTest.Checks F participants values learners T κ B)
    (clean : Clean F) (seedInput : SeedInput F) (unary : Startup.Unary F)
    (nonempty : ∃ M, Environment B T κ 0 M)
    (proposer receiver : P) (a v : V) (member : a ∈ learners) :
    let Proto := protocol F T κ B participants allP values allV learners anchor
      exposure stable total checks clean seedInput
    ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧
      (∀ p h, IsLive (symbols 0).toBase M p h) ∧
      (M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      (∃ s ∈ M.history.val, s.place = proposer ∧ s.event = .some ⟨.propose,[v]⟩ ∧
        ∀ w ∈ M.history.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols 0).deliverFast a v) ∧
        d.place = receiver ∧ HonestCone d ∧ worldDepth d = 3 := by
  let Proto := protocol F T κ B participants allP values allV learners anchor
    exposure stable total checks clean seedInput
  let H := runHistory participants proposer receiver a v (freshTag F)
  let M₀ := PaddedEcho.run T κ ∅ H
  have rules : M₀ ∈ Proto.executions := prefix_rules F T κ B participants allP values allV learners
    anchor exposure stable total checks unary proposer receiver a v member
  obtain ⟨M₁,valid₁⟩ := nonempty
  have seq (p : P) : isSequential p H.val := prefix_sequential participants proposer receiver a v (freshTag F) p
  have valid : Proto.env M₀ := ExposureProfileEnvironment.environment_of_sequential_mono
    exposure stable valid₁ rfl (PaddedEcho.run_corr ..) (fun p _ => seq p)
  obtain ⟨M,run,envFair,env,_,_,live,sub,control⟩ :=
    Proto.fair_completion M₀ rules valid Set.univ (fun p _ => seq p)
  let s : W P V := (proposer,.some ⟨.propose,[v]⟩,emptyHist.val)
  have sH : s ∈ H.val := append_subset _ _ _ s
    (parallel_subset _ _ _ s (initial_present participants allP proposer v (freshTag F)).1)
  have sM := sub s sH
  let d := delivery participants proposer receiver a v (freshTag F)
  have dH : d ∈ H.val := append_mem ..
  have dM := sub d dH
  refine ⟨M,run,env,envFair,fun p h => (live p h).mpr trivial,envFair.1,
    ⟨s,sM,rfl,rfl,?_⟩,d,dM,ofEvent_iff.mpr ⟨rfl,dM⟩,rfl,?_,
    delivery_depth participants allP proposer receiver a v (freshTag F)⟩
  · intro w hw u label
    by_cases old : w ∈ H.val
    · exact prefix_proposal participants proposer receiver a v (freshTag F) old label
    · exact ((control w hw old).2 u label).elim
  · intro p
    exact seq p

/-- info: 'ModalDistribution.LowerBound.SeedReady.Fast.Witness.fast_three' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fast_three

end ModalDistribution.LowerBound.SeedReady.Fast.Witness
