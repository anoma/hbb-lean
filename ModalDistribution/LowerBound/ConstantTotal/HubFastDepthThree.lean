import ModalDistribution.LowerBound.TopologyOptimum.HubFastWitness
import ModalDistribution.LowerBound.SeedCompiler.SeedReadyFastWitness

/-! # Actual fast depth three for the arbitrary-payload hub protocol

The same compulsory-hub protocol that serves every slow target at depth two
admits one proposal, a parallel echo layer, and a fast delivery at depth three.
The value type is unrestricted, and no initial auxiliary events are needed.
-/

namespace ModalDistribution.LowerBound.HubFast

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append append_mem append_subset append_sequential_iff)
open SeedReady.Fast.Witness (parallel parallel_mem parallel_subset parallel_sequential parallel_height mem_parallel)
open scoped Formula PreHistory

variable {P V : Type}

def fastPrefix (participants : List P) (proposer receiver : P) (a v : V) : History P (Event V) :=
  append (parallel (singleHist proposer (.some ⟨.propose,[v]⟩)) participants
    (fun _ => .some ⟨.echo,[v]⟩)) receiver (.some ⟨.deliverFast,[a,v]⟩)

theorem fastPrefix_rules (hub : P) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (proposer receiver : P) (a v : V) (member : a ∈ learners) :
    Rules hub learners (fastPrefix participants proposer receiver a v) := by
  let S : History P (Event V) := singleHist proposer (.some ⟨.propose,[v]⟩)
  let s : World P (Event V) := (proposer,.some ⟨.propose,[v]⟩,.mk [])
  have hs : s ∈ S.val := mem_singleHist.mpr rfl
  intro w hw E label
  rcases mem_append.mp hw with rfl | old
  · refine Or.inr ⟨.fast a v,rfl,member,?_⟩
    intro p _
    exact ⟨_,parallel_mem S participants (fun _ => .some ⟨.echo,[v]⟩) (allP p),rfl,rfl⟩
  · rcases mem_parallel.mp old with ⟨p,_,rfl⟩ | old
    · refine Or.inr ⟨.echo v,rfl,trivial,⟨s,hs,rfl⟩,?_,?_⟩
      · intro u own
        obtain ⟨t,ht,_,echo⟩ := own
        obtain rfl : t = s := mem_singleHist.mp ht
        cases echo
      · intro _ u seen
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

theorem fastPrefix_sequential (participants : List P) (proposer receiver : P) (a v : V) (p : P) :
    isSequential p (fastPrefix participants proposer receiver a v).val := by
  apply append_sequential_iff.mpr
  apply parallel_sequential
  intro s t hs ht _ _
  exact Or.inr (Or.inr ((mem_singleHist.mp hs).trans (mem_singleHist.mp ht).symm))

theorem fastPrefix_proposal (participants : List P) (proposer receiver : P) (a v : V)
    {w : World P (Event V)} (member : w ∈ (fastPrefix participants proposer receiver a v).val) {u : V}
    (label : w.event = .some ⟨.propose,[u]⟩) :
    w = (proposer,.some ⟨.propose,[v]⟩,.mk []) := by
  rcases mem_append.mp member with rfl | old
  · cases label
  · rcases mem_parallel.mp old with ⟨p,_,rfl⟩ | old
    · cases label
    · exact mem_singleHist.mp old

variable [Nonempty P]

/-- Every proposer and receiver admit an honest, all-live fast execution at
depth exactly three, on the existing arbitrary-payload hub protocol. -/
theorem fast_three (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (hub : P) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (proposer receiver : P) (a v : V) (member : a ∈ learners) :
    let Proto := protocol T κ hub participants allP learners
    ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧
      (∀ p h, IsLive (symbols 0).toBase M p h) ∧
      (M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      (∃ s ∈ M.history.val, s.place = proposer ∧ s.event = .some ⟨.propose,[v]⟩ ∧
        ∀ w ∈ M.history.val, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → w = s) ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols 0).deliverFast a v) ∧
        d.place = receiver ∧ HonestCone d ∧ worldDepth d = 3 := by
  let S : History P (Event V) := singleHist proposer (.some ⟨.propose,[v]⟩)
  let s : World P (Event V) := (proposer,.some ⟨.propose,[v]⟩,.mk [])
  let C := parallel S participants (fun _ => .some ⟨.echo,[v]⟩)
  let H := fastPrefix participants proposer receiver a v
  let d : World P (Event V) := (receiver,.some ⟨.deliverFast,[a,v]⟩,C.val)
  let Proto := protocol T κ hub participants allP learners
  let M₀ := PaddedEcho.run T κ ∅ H
  have rules : M₀ ∈ Proto.executions :=
    fastPrefix_rules hub participants allP learners proposer receiver a v member
  have seq (p : P) : isSequential p H.val := fastPrefix_sequential participants proposer receiver a v p
  have valid : Proto.env M₀ := ⟨rfl,PaddedEcho.run_corr ..,seq hub⟩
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
    · exact fastPrefix_proposal participants proposer receiver a v old label
    · exact ((control w hw old).2 u label).elim
  · intro p
    exact seq p
  · change PreHistory.height C.val = 3
    rw [parallel_height S participants (fun _ => .some ⟨.echo,[v]⟩) (allP proposer)]
    rfl

/-- info: 'ModalDistribution.LowerBound.HubFast.fast_three' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fast_three

end ModalDistribution.LowerBound.HubFast
