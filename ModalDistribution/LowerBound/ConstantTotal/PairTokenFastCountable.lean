import ModalDistribution.LowerBound.TopologyOptimum.PairTokenFastOptimum
import ModalDistribution.LowerBound.SeedCompiler.SeedReadyFastExecutable
import ModalDistribution.LowerBound.SeedCompiler.SeedReadyFastWitness
import ModalDistribution.LowerBound.SeedSearch.SeedProtectedOptimum

/-! # Two-participant optimum with arbitrary payloads and executable rules

The existing token protocol already schedules only the finitely many proposed
values in a given prefix. This file exposes its protected-learner optimum
without a finite value cover, gives a literal depth-three fast prefix, and
provides a terminating Boolean test for every permitted finite history.
-/

namespace ModalDistribution.LowerBound.PairToken.Fast

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append append_mem append_subset append_sequential_iff)
open SeedReady.Fast.Witness (parallel parallel_mem parallel_subset parallel_sequential parallel_height mem_parallel)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [TwoParticipants P]

def fastPrefix (proposer receiver : P) (a v : V) : H P V :=
  append (parallel (singleHist proposer (.some ⟨.propose,[v]⟩)) ps
    (fun _ => .some ⟨.echo,[v]⟩)) receiver (.some ⟨.deliverFast,[a,v]⟩)

omit [Nonempty P] in
theorem fastPrefix_rules (learners : List V) (proposer receiver : P) (a v : V)
    (member : a ∈ learners) : Rules learners (fastPrefix proposer receiver a v) := by
  let S : H P V := singleHist proposer (.some ⟨.propose,[v]⟩)
  let s : W P V := (proposer,.some ⟨.propose,[v]⟩,.mk [])
  have hs : s ∈ S.val := mem_singleHist.mpr rfl
  intro w hw E label
  rcases mem_append.mp hw with rfl | old
  · refine Or.inr (Or.inr (Or.inr ⟨a,v,rfl,member,?_⟩))
    intro p _
    exact ⟨_,parallel_mem S ps (fun _ => .some ⟨.echo,[v]⟩) (allP p),rfl,rfl⟩
  · rcases mem_parallel.mp old with ⟨p,_,rfl⟩ | old
    · refine Or.inr (Or.inl ⟨v,rfl,⟨s,hs,rfl⟩,?_⟩)
      intro u seen
      obtain ⟨t,ht,_,token⟩ := seen
      obtain rfl : t = s := mem_singleHist.mp ht
      rcases token with ⟨h,_⟩ | h | ⟨_,h⟩
      · have hs := (congrArg Signature.Event.args (MaybeEvent.some.inj h)).symm
        simp at hs
        exact hs
      · cases h
      · cases h
    · obtain rfl : w = s := mem_singleHist.mp old
      exact Or.inl ⟨v,rfl⟩

omit [Nonempty P] [DecidableEq P] in
theorem fastPrefix_sequential (proposer receiver : P) (a v : V) (p : P) :
    isSequential p (fastPrefix proposer receiver a v).val := by
  apply append_sequential_iff.mpr
  apply parallel_sequential
  intro s t hs ht _ _
  exact Or.inr (Or.inr ((mem_singleHist.mp hs).trans (mem_singleHist.mp ht).symm))

omit [Nonempty P] [DecidableEq P] in
theorem fastPrefix_proposal (proposer receiver : P) (a v : V)
    {w : W P V} (member : w ∈ (fastPrefix proposer receiver a v).val) {u : V}
    (label : w.event = .some ⟨.propose,[u]⟩) :
    w = (proposer,.some ⟨.propose,[v]⟩,.mk []) := by
  rcases mem_append.mp member with rfl | old
  · cases label
  · rcases mem_parallel.mp old with ⟨p,_,rfl⟩ | old
    · cases label
    · exact mem_singleHist.mp old

/-- One proposal, all participants live, and an actual fast delivery at depth
three, on the same protocol that realizes all slow targets at depth two. -/
theorem fast_three (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (learners : List V) (proposer receiver : P) (a v : V) (member : a ∈ learners) :
    let Proto := protocol T κ learners
    ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧
      (∀ p h, IsLive (symbols 0).toBase M p h) ∧
      (M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      (∃ s ∈ M.history.val, s.place = proposer ∧ s.event = .some ⟨.propose,[v]⟩ ∧
        ∀ w ∈ M.history.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols 0).deliverFast a v) ∧
        d.place = receiver ∧ HonestCone d ∧ worldDepth d = 3 := by
  let S : H P V := singleHist proposer (.some ⟨.propose,[v]⟩)
  let s : W P V := (proposer,.some ⟨.propose,[v]⟩,.mk [])
  let C := parallel S ps (fun _ => .some ⟨.echo,[v]⟩)
  let H := fastPrefix proposer receiver a v
  let d : W P V := (receiver,.some ⟨.deliverFast,[a,v]⟩,C.val)
  let Proto := protocol T κ learners
  let M₀ := PaddedEcho.run T κ ∅ H
  have rules : M₀ ∈ Proto.executions := fastPrefix_rules learners proposer receiver a v member
  have seq (p : P) : isSequential p H.val := fastPrefix_sequential proposer receiver a v p
  have valid : Proto.env M₀ := ⟨rfl,PaddedEcho.run_corr ..,proposer,seq proposer⟩
  obtain ⟨M,run,fair,env,_,_,live,sub,control⟩ :=
    Proto.fair_completion M₀ rules valid Set.univ (fun p _ => seq p)
  have sH : s ∈ H.val := append_subset _ _ _ s
    (parallel_subset _ _ _ s (mem_singleHist.mpr rfl))
  have dH : d ∈ H.val := append_mem ..
  have sM := sub s sH
  have dM := sub d dH
  refine ⟨M,run,env,fair,fun p h => (live p h).mpr trivial,fair.1,
    ⟨s,sM,rfl,rfl,?_⟩,d,dM,ofEvent_iff.mpr ⟨rfl,dM⟩,rfl,?_,?_⟩
  · intro w hw u label
    by_cases old : w ∈ H.val
    · exact fastPrefix_proposal proposer receiver a v old label
    · exact ((control w hw old).2 u label).elim
  · intro p
    exact seq p
  · change PreHistory.height C.val = 3
    rw [parallel_height S ps (fun _ => .some ⟨.echo,[v]⟩) (allP proposer)]
    rfl

theorem realizableOn_budget [Nonempty V] (T : Topology (signature V) P)
    (full : ∀ l Q, Q ∈ (T l).quorums → ∀ p, p ∈ Q)
    (learners : List V) (B : V → Nat) :
    SeedProtectedOptimum.RealizableOn T (HubFast.StandardEnvironmentBudget T κTop B) learners 2 := by
  obtain ⟨correct,hide,_,env,network,targets⟩ := combined_budget T full learners B
  exact ⟨protocol T κTop learners,correct,hide,env,network,targets⟩

namespace Executable

open HubFast.Executable (args proposedCheck proposedCheck_spec allTokenCheck allTokenCheck_spec
  seenCheck seenCheck_spec sequentialCheck sequentialCheck_spec ownEchoCheck ownEchoCheck_spec)
open SeedReady.Executable (labelCheck labelCheck_spec)

variable [DecidableEq V]

def canEchoCheck (p : P) (h : PreHistory P (Event V)) (v : V) : Bool :=
  proposedCheck h v && allTokenCheck p h v

omit [Nonempty P] [TwoParticipants P] in
theorem canEchoCheck_spec (p : P) (h : PreHistory P (Event V)) (v : V) :
    canEchoCheck p h v = true ↔ CanEcho p h v := by
  simp only [canEchoCheck,Bool.and_eq_true,proposedCheck_spec,allTokenCheck_spec,CanEcho,Compatible]

def canSlowCheck (p : P) (h : PreHistory P (Event V)) (v : V) : Bool :=
  proposedCheck h v && seenCheck (other p) h v && allTokenCheck p h v

omit [Nonempty P] in
theorem canSlowCheck_spec (p : P) (h : PreHistory P (Event V)) (v : V) :
    canSlowCheck p h v = true ↔ CanSlow p h v := by
  simp only [canSlowCheck,Bool.and_eq_true,proposedCheck_spec,seenCheck_spec,
    allTokenCheck_spec,CanSlow,Compatible]
  exact and_assoc

def canFastCheck (h : PreHistory P (Event V)) (v : V) : Bool :=
  SeedReady.Fast.Executable.fastCheck ps h v

omit [Nonempty P] in
theorem canFastCheck_spec (h : PreHistory P (Event V)) (v : V) :
    canFastCheck h v = true ↔ HubFast.CanFast h v := by
  exact SeedReady.Fast.Executable.fastCheck_spec ps allP h v

def stepCheck (learners : List V) (w : W P V) : Bool :=
  decide (∃ v ∈ args w.event, labelCheck w ⟨.propose,[v]⟩ = true) ||
  decide (∃ v ∈ args w.event, labelCheck w ⟨.echo,[v]⟩ = true ∧
    canEchoCheck w.place w.time v = true) ||
  decide (∃ a ∈ learners, ∃ v ∈ args w.event, labelCheck w ⟨.deliverSlow,[a,v]⟩ = true ∧
    canSlowCheck w.place w.time v = true) ||
  decide (∃ a ∈ learners, ∃ v ∈ args w.event, labelCheck w ⟨.deliverFast,[a,v]⟩ = true ∧
    canFastCheck w.time v = true)

omit [Nonempty P] in
theorem stepCheck_spec (learners : List V) (w : W P V) :
    stepCheck learners w = true ↔
      (∃ v, w.event = .some ⟨.propose,[v]⟩) ∨
      (∃ v, w.event = .some ⟨.echo,[v]⟩ ∧ CanEcho w.place w.time v) ∨
      (∃ a v, w.event = .some ⟨.deliverSlow,[a,v]⟩ ∧ a ∈ learners ∧ CanSlow w.place w.time v) ∨
      ∃ a v, w.event = .some ⟨.deliverFast,[a,v]⟩ ∧ a ∈ learners ∧ HubFast.CanFast w.time v := by
  simp only [stepCheck,Bool.or_eq_true,decide_eq_true_eq,labelCheck_spec,
    canEchoCheck_spec,canSlowCheck_spec,canFastCheck_spec]
  constructor
  · rintro (((⟨v,_,label⟩ | ⟨v,_,label,guard⟩) | ⟨a,member,v,_,label,guard⟩) |
      ⟨a,member,v,_,label,guard⟩)
    · exact Or.inl ⟨v,label⟩
    · exact Or.inr (Or.inl ⟨v,label,guard⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a,v,label,member,guard⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a,v,label,member,guard⟩))
  · rintro (⟨v,label⟩ | ⟨v,label,guard⟩ | ⟨a,v,label,member,guard⟩ | ⟨a,v,label,member,guard⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨v,by rw [label]; exact List.mem_cons_self,label⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨v,by rw [label]; exact List.mem_cons_self,label,guard⟩))
    · exact Or.inl (Or.inr ⟨a,member,v,by rw [label]; exact List.mem_cons_of_mem _ List.mem_cons_self,label,guard⟩)
    · exact Or.inr ⟨a,member,v,by rw [label]; exact List.mem_cons_of_mem _ List.mem_cons_self,label,guard⟩

/-- This terminating check accepts exactly the protocol's finite histories.
Natural-number payloads and finite participants therefore give a computable
enumeration by filtering all finite hereditary history syntax trees. -/
def rulesCheck (learners : List V) (H : H P V) : Bool :=
  H.val.toList.all fun w => match w.event with
    | .none => true
    | .some _ => stepCheck learners w

omit [Nonempty P] in
theorem rulesCheck_spec (learners : List V) (H : H P V) :
    rulesCheck learners H = true ↔ Rules learners H := by
  simp only [rulesCheck,List.all_eq_true]
  constructor
  · intro test w hw E label
    have checked := test w (mem_toList.mpr hw)
    simp only [label] at checked
    exact (stepCheck_spec learners w).mp checked
  · intro rules w hw
    cases label : w.event with
    | none => rfl
    | some E => exact (stepCheck_spec learners w).mpr (rules w (mem_toList.mp hw) E label)

end Executable

section Computation

local instance : TwoParticipants (Fin 2) :=
  ⟨0,1,by decide,by intro p; omega⟩

-- The payload is absent from the learner list, and no finite value cover is used.
#guard Executable.rulesCheck [7,9]
  (fastPrefix (P := Fin 2) 0 1 (7 : Nat) 1000000)

-- A later echo contradicting this author's initial proposal is rejected.
#guard !(Executable.rulesCheck [7,9]
  (append (singleHist (0 : Fin 2) (.some (⟨.propose,[(1000000 : Nat)]⟩ : Event Nat)))
    0 (.some ⟨.echo,[(17 : Nat)]⟩)))

end Computation

/-- info: 'ModalDistribution.LowerBound.PairToken.Fast.realizableOn_budget' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realizableOn_budget

/-- info: 'ModalDistribution.LowerBound.PairToken.Fast.fast_three' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fast_three

/-- info: 'ModalDistribution.LowerBound.PairToken.Fast.Executable.rulesCheck_spec' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Executable.rulesCheck_spec

end ModalDistribution.LowerBound.PairToken.Fast
