import ModalDistribution.LowerBound.SeedCompiler.SeedReadyFastValuePoolProtocol
import ModalDistribution.LowerBound.ConstantTotal.HubFastDepthThree
import ModalDistribution.LowerBound.SeedCompiler.SeedReadyFastExecutable

/-! # A directly executable depth-four protocol with arbitrary payloads

The seed-ready compiler applied to the empty seed history uses ordinary
echoes, a ready certificate, and slow delivery. Its safety guard is vacuous.
Finite-pool completion supplies the original hiding network and fast path
without enumerating the ambient payload type.
-/

namespace ModalDistribution.LowerBound.EmptySeedFast

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open HBB4.Stable.Construction (append mem_append append_mem append_subset append_sequential_iff)
open SeedReady.Fast.Witness (parallel parallel_mem parallel_subset parallel_sequential parallel_height mem_parallel)
open SeedReady (readyAtom)
open SeedReady.Fast (Step Rules Clean echoAtom startupAtom)
open TopologyDepth.Synthesis (Target Within)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

abbrev H (P V : Type) := History P (signature V).EventType
abbrev W (P V : Type) := World P (signature V).EventType

theorem safe (T : Topology (signature V) P) (B : V → Nat) (H₀ : H P V) (a v : V) :
    ExposureSeedSafety.Safe emptyHist H₀ T κTop B a v := by
  intro d hd
  exact (mem_emptyHist d hd).elim

omit [Nonempty P] in
theorem clean : Clean (emptyHist : H P V) := by
  intro w hw
  exact (mem_emptyHist w hw).elim

omit [Nonempty P] in
theorem seedInput : SeedReady.SeedInput (emptyHist : H P V) := by
  intro w hw
  exact (mem_emptyHist w hw).elim

theorem seedAgreement (T : Topology (signature V) P) (B : V → Nat) :
    SeedReady.SeedAgreement emptyHist T κTop B := by
  intro w hw
  exact (mem_emptyHist w hw).elim

variable [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (W P V) := ExposureSeedFiniteTest.Executable.worldDecidableEq

theorem emptyChecks (T : Topology (signature V) P) (B : V → Nat)
    (participants : List P) (values learners : List V) :
    ExposureSeedFiniteTest.Checks emptyHist participants values learners T κTop B := by
  constructor
  · intro E _ rs _ r _ d hd
    exact (mem_emptyHist d hd).elim
  · intro E _ rs _ r _ b _ v _ _ _ _ _ _ _
    exact safe T B _ b v

def protocol (T : Topology (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V) (stable : LocalEnvStable T κTop B) :
    Protocol (signature V) P (symbols 0).toBase :=
  SeedReady.Fast.ValuePool.protocol emptyHist T κTop B participants allP learners anchor
    (by intro _ _ _ _; rfl) stable (by intro _ _ _ _; trivial)
    (fun values => emptyChecks T B participants values learners) clean seedInput

theorem contracts (T : Topology (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V) (stable : LocalEnvStable T κTop B) :
    let Proto := protocol T B participants allP learners anchor stable
    HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧ Proto.HidingCompletion ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees Proto (fun a => a ∈ learners) ∧
      Proto.env = Environment B T κTop 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) := by
  exact ⟨SeedReady.Fast.ValuePool.protocol_correct emptyHist T κTop B participants allP learners anchor
      (by intro _ _ _ _; rfl) stable (by intro _ _ _ _; trivial)
      (fun values => emptyChecks T B participants values learners) clean seedInput (seedAgreement T B),
    SeedReady.Fast.ValuePool.protocol_hiding emptyHist T κTop B participants allP learners anchor
      (by intro _ _ _ _; rfl) stable (by intro _ _ _ _; trivial)
      (fun values => emptyChecks T B participants values learners) clean seedInput,
    SeedReady.Fast.ValuePool.protocol_fastGuarantees emptyHist T κTop B participants allP learners anchor
      (by intro _ _ _ _; rfl) stable (by intro _ _ _ _; trivial)
      (fun values => emptyChecks T B participants values learners) clean seedInput,rfl,fun _ fair => fair.1⟩

def echoes (qs : List P) (p : P) (v : V) : H P V :=
  parallel (singleHist p (.some ⟨.propose,[v]⟩)) qs (fun _ => .some (echoAtom 1 v))

def ready (qs : List P) (p : P) (v : V) : H P V :=
  parallel (echoes qs p v) qs (fun _ => .some (readyAtom 1 v))

def slowPrefix (qs : List P) (p q : P) (a v : V) : H P V :=
  append (ready qs p v) q (.some ⟨.deliverSlow,[a,v]⟩)

omit [DecidableEq P] [DecidableEq V] in
theorem echoes_rules (T : Topology (signature V) P) (B : V → Nat) (learners : Set V)
    (anchor : V) (qs : List P) (p : P) (v : V) :
    Rules emptyHist T κTop B learners anchor 1 (echoes qs p v) := by
  let S : H P V := singleHist p (.some ⟨.propose,[v]⟩)
  let s : W P V := (p,.some ⟨.propose,[v]⟩,.mk [])
  intro w hw A label
  rcases mem_parallel.mp hw with ⟨r,_,rfl⟩ | old
  · refine .echo v rfl ⟨s,mem_singleHist.mpr rfl,rfl⟩ S.hered (safe T B S anchor v) ?_
    intro t ht _ u echo
    obtain rfl : t = s := mem_singleHist.mp ht
    cases echo
  · obtain rfl : w = s := mem_singleHist.mp old
    exact .proposal v rfl

omit [DecidableEq P] [DecidableEq V] in
theorem slowPrefix_rules (T : Topology (signature V) P) (B : V → Nat) (learners : Set V)
    (anchor : V) (qs : List P) (p q : P) (a v : V) (member : a ∈ learners)
    (quorum : (fun r => r ∈ qs) ∈ (T a).quorums) :
    Rules emptyHist T κTop B learners anchor 1 (slowPrefix qs p q a v) := by
  intro w hw A label
  rcases mem_append.mp hw with rfl | old
  · refine .slow a v rfl (worldDepth_pos _) member ⟨_,quorum,?_⟩
    intro r hr
    exact ⟨_,parallel_mem (echoes qs p v) qs (fun _ => .some (readyAtom 1 v)) hr,rfl,rfl⟩
  · rcases mem_parallel.mp old with ⟨r,_,rfl⟩ | old
    · refine .ready v rfl (worldDepth_pos _) ⟨a,member,_,quorum,?_⟩
      intro s hs
      exact ⟨_,parallel_mem (singleHist p (.some ⟨.propose,[v]⟩)) qs
        (fun _ => .some (echoAtom 1 v)) hs,rfl,rfl⟩
    · exact echoes_rules T B learners anchor qs p v w old A label

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem slowPrefix_sequential (qs : List P) (p q : P) (a v : V) (r : P) :
    isSequential r (slowPrefix qs p q a v).val := by
  apply append_sequential_iff.mpr
  apply parallel_sequential
  apply parallel_sequential
  intro s t hs ht _ _
  exact Or.inr (Or.inr ((mem_singleHist.mp hs).trans (mem_singleHist.mp ht).symm))

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem slowPrefix_proposal (qs : List P) (p q : P) (a v : V)
    {w : W P V} (member : w ∈ (slowPrefix qs p q a v).val) {u : V}
    (label : w.event = .some ⟨.propose,[u]⟩) :
    w = (p,.some ⟨.propose,[v]⟩,.mk []) := by
  rcases mem_append.mp member with rfl | old
  · cases label
  · rcases mem_parallel.mp old with ⟨r,_,rfl⟩ | old
    · cases label
    · rcases mem_parallel.mp old with ⟨r,_,rfl⟩ | old
      · cases label
      · exact mem_singleHist.mp old

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem slowPrefix_author (qs : List P) (p q : P) (a v : V) {Q : Set P}
    (proposer : p ∈ Q) (receiver : q ∈ Q) (authors : ∀ r ∈ qs, r ∈ Q)
    {w : W P V} (member : w ∈ (slowPrefix qs p q a v).val) : w.place ∈ Q := by
  rcases mem_append.mp member with rfl | old
  · exact receiver
  · rcases mem_parallel.mp old with ⟨r,hr,rfl⟩ | old
    · exact authors r hr
    · rcases mem_parallel.mp old with ⟨r,hr,rfl⟩ | old
      · exact authors r hr
      · exact (mem_singleHist.mp old) ▸ proposer

omit [Nonempty P] [DecidableEq P] [DecidableEq V] in
theorem slowPrefix_target {T : Topology (signature V) P} (x : Target T)
    (qs : List P) (same : ∀ r, r ∈ qs ↔ r ∈ x.quorum)
    (p : P) (proposer : p ∈ x.quorum) (different : p ≠ x.deliverer) :
    SeedReady.SeedTarget (slowPrefix qs p x.deliverer x.learner x.value) 4 x := by
  let S : H P V := singleHist p (.some ⟨.propose,[x.value]⟩)
  let s : W P V := (p,.some ⟨.propose,[x.value]⟩,.mk [])
  let R := ready qs p x.value
  let H₀ := slowPrefix qs p x.deliverer x.learner x.value
  let d : W P V := (x.deliverer,.some ⟨.deliverSlow,[x.learner,x.value]⟩,R.val)
  have sS : s ∈ S.val := mem_singleHist.mpr rfl
  have sE : s ∈ (echoes qs p x.value).val := parallel_subset _ _ _ s sS
  have sR : s ∈ R.val := parallel_subset _ _ _ s sE
  have dH : d ∈ H₀.val := append_mem ..
  refine ⟨d,dH,rfl,rfl,?_,?_,?_,?_,s,sR,rfl,?_⟩
  · refine ⟨x.member,?_⟩
    intro w hw
    exact slowPrefix_author qs p x.deliverer x.learner x.value proposer x.member
      (fun r hr => (same r).mp hr) (H₀.time_subset dH w hw)
  · intro r
    exact slowPrefix_sequential qs p x.deliverer x.learner x.value r
  · intro w hw author
    rcases mem_cone.mp hw with rfl | before
    · exact ⟨s,sR,x.value,rfl⟩
    · rcases mem_parallel.mp before with ⟨r,_,rfl⟩ | old
      · exact ⟨s,sE,x.value,rfl⟩
      · rcases mem_parallel.mp old with ⟨r,_,rfl⟩ | old
        · exact ⟨s,sS,x.value,rfl⟩
        · obtain rfl : w = s := mem_singleHist.mp old
          exact (different author).elim
  · change PreHistory.height (ready qs p x.value).val ≤ 4
    rw [ready,parallel_height _ _ _ ((same p).mpr proposer),echoes,
      parallel_height _ _ _ ((same p).mpr proposer)]
    exact Nat.le_refl 4
  · intro w hw u label
    apply slowPrefix_proposal qs p x.deliverer x.learner x.value _ label
    rcases mem_cone.mp hw with rfl | before
    · exact dH
    · exact H₀.time_subset dH w before

theorem target_of_prefix (T : Topology (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V) (anchor : V)
    (stable : LocalEnvStable T κTop B) (nonempty : ∃ M, Environment B T κTop 0 M)
    {H₀ : H P V} (rules : Rules emptyHist T κTop B (fun a => a ∈ learners) anchor 1 H₀)
    {cap : Nat} {x : Target T} (witness : SeedReady.SeedTarget H₀ cap x) :
    let Proto := protocol T B participants allP learners anchor stable
    ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within cap x M := by
  let Proto := protocol T B participants allP learners anchor stable
  obtain ⟨d,hd,label,author,only,honest,after,depth,s,sd,sl,one⟩ := witness
  let H₁ := coneHist H₀ d hd
  let M := PaddedEcho.run T κTop ∅ H₁
  have within : H₁.val ⊆ H₀.val := by
    intro w hw
    rcases mem_coneHist.mp hw with rfl | before
    · exact hd
    · exact H₀.time_subset hd w before
  have exec : M ∈ Proto.executions := fun w hw A lab => rules w (within w hw) A lab
  obtain ⟨M₀,valid₀⟩ := nonempty
  have valid : Proto.env M := ExposureProfileEnvironment.environment_of_sequential_mono
    (by intro _ _ _ _; rfl) stable valid₀ rfl (PaddedEcho.run_corr ..) (fun p _ => honest p)
  obtain ⟨N,execN,fairN,validN,topology,_,marks,sub,control⟩ :=
    Proto.fair_completion M exec valid x.quorum (fun p _ => honest p)
  have dH : d ∈ H₁.val := mem_coneHist.mpr (Or.inl rfl)
  have sH : s ∈ H₁.val := mem_coneHist.mpr (Or.inr sd)
  have dN := sub d dH
  have sN := sub s sH
  have unique : ∀ w ∈ N.history.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → w = s := by
    intro w hw u lab
    by_cases old : w ∈ H₁.val
    · exact one w old u lab
    · exact ((control w hw old).2 u lab).elim
  have uniqueValues : UniqueOccurrence N (symbols 0).toBase.propose := by
    refine ⟨x.value,⟨s,sN,ofEvent_iff.mpr ⟨sl,sN⟩⟩,?_⟩
    rintro u ⟨w,hw,wl⟩
    have lab := (ofEvent_iff.mp wl).1
    have same := unique w hw u lab
    subst w
    simpa using congrArg Signature.Event.args (MaybeEvent.some.inj (lab.symm.trans sl))
  refine ⟨N,execN,validN,fairN,marks,?_,⟨s,sN,sl,unique⟩,
    d,dN,ofEvent_iff.mpr ⟨label,dN⟩,author,only,honest,after,depth⟩
  exact ⟨⟨x.quorum,topology.symm ▸ x.quorum_ok,fun p hp => (marks p _).mpr hp⟩,
    uniqueValues,d,dN,(marks d.place d.time).mpr (author.symm ▸ x.member),
    s,sd,ofEvent_iff.mpr ⟨sl,sN⟩⟩

theorem within_four (T : Topology (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V) (anchor : V)
    (stable : LocalEnvStable T κTop B) (nonempty : ∃ M, Environment B T κTop 0 M)
    (x : Target T) (member : x.learner ∈ learners) :
    let Proto := protocol T B participants allP learners anchor stable
    ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within 4 x M := by
  classical
  let qs := participants.filter (fun p => decide (p ∈ x.quorum))
  have same : ∀ p, p ∈ qs ↔ p ∈ x.quorum := by intro p; simp [qs,allP p]
  have quorum : (fun p => p ∈ qs) ∈ (T x.learner).quorums :=
    (show (fun p => p ∈ qs) = x.quorum from funext fun p => propext (same p)).symm ▸ x.quorum_ok
  obtain ⟨p,hp,different⟩ := x.other
  exact target_of_prefix T B participants allP learners anchor stable nonempty
    (slowPrefix_rules T B (fun a => a ∈ learners) anchor qs p x.deliverer x.learner x.value member quorum)
    (slowPrefix_target x qs same p hp different)

omit [DecidableEq P] [DecidableEq V] in
theorem fastPrefix_rules (T : Topology (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants) (learners : Set V) (anchor : V)
    (proposer receiver : P) (a v : V) (member : a ∈ learners) :
    Rules emptyHist T κTop B learners anchor 1
      (HubFast.fastPrefix participants proposer receiver a v) := by
  intro w hw A label
  rcases mem_append.mp hw with rfl | old
  · refine .fast a v rfl member ?_
    intro p _
    exact ⟨_,parallel_mem (singleHist proposer (.some ⟨.propose,[v]⟩)) participants
      (fun _ => .some (echoAtom 1 v)) (allP p),rfl,rfl⟩
  · exact echoes_rules T B learners anchor participants proposer v w old A label

theorem fast_three (T : Topology (signature V) P) (B : V → Nat)
    (participants : List P) (allP : ∀ p, p ∈ participants) (learners : List V) (anchor : V)
    (stable : LocalEnvStable T κTop B) (nonempty : ∃ M, Environment B T κTop 0 M)
    (proposer receiver : P) (a v : V) (member : a ∈ learners) :
    let Proto := protocol T B participants allP learners anchor stable
    ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧
      (∀ p h, IsLive (symbols 0).toBase M p h) ∧
      (M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      (∃ s ∈ M.history.val, s.place = proposer ∧ s.event = .some ⟨.propose,[v]⟩ ∧
        ∀ w ∈ M.history.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols 0).deliverFast a v) ∧
        d.place = receiver ∧ HonestCone d ∧ worldDepth d = 3 := by
  let S : H P V := singleHist proposer (.some ⟨.propose,[v]⟩)
  let s : W P V := (proposer,.some ⟨.propose,[v]⟩,.mk [])
  let C := parallel S participants (fun _ => .some ⟨.echo,[v]⟩)
  let H₀ := HubFast.fastPrefix participants proposer receiver a v
  let d : W P V := (receiver,.some ⟨.deliverFast,[a,v]⟩,C.val)
  let Proto := protocol T B participants allP learners anchor stable
  let M₀ := PaddedEcho.run T κTop ∅ H₀
  have rules : M₀ ∈ Proto.executions :=
    fastPrefix_rules T B participants allP (fun a => a ∈ learners) anchor proposer receiver a v member
  have seq (p : P) : isSequential p H₀.val :=
    HubFast.fastPrefix_sequential participants proposer receiver a v p
  obtain ⟨old,validOld⟩ := nonempty
  have valid : Proto.env M₀ := ExposureProfileEnvironment.environment_of_sequential_mono
    (by intro _ _ _ _; rfl) stable validOld rfl (PaddedEcho.run_corr ..) (fun p _ => seq p)
  obtain ⟨M,run,fair,env,_,_,live,sub,control⟩ :=
    Proto.fair_completion M₀ rules valid Set.univ (fun p _ => seq p)
  have sH : s ∈ H₀.val := append_subset _ _ _ s
    (parallel_subset _ _ _ s (mem_singleHist.mpr rfl))
  have dH : d ∈ H₀.val := append_mem ..
  have sM := sub s sH
  have dM := sub d dH
  refine ⟨M,run,env,fair,fun p h => (live p h).mpr trivial,fair.1,
    ⟨s,sM,rfl,rfl,?_⟩,d,dM,ofEvent_iff.mpr ⟨rfl,dM⟩,rfl,?_,?_⟩
  · intro w hw u label
    by_cases old : w ∈ H₀.val
    · exact HubFast.fastPrefix_proposal participants proposer receiver a v old label
    · exact ((control w hw old).2 u label).elim
  · intro p
    exact seq p
  · change PreHistory.height C.val = 3
    rw [parallel_height S participants (fun _ => .some ⟨.echo,[v]⟩) (allP proposer)]
    rfl

/-- info: 'ModalDistribution.LowerBound.EmptySeedFast.within_four' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms within_four

/-- info: 'ModalDistribution.LowerBound.EmptySeedFast.fast_three' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fast_three

end ModalDistribution.LowerBound.EmptySeedFast
