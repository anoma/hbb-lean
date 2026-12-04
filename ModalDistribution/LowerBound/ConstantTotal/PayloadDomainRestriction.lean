import ModalDistribution.LowerBound.TopologyOptimum.HubFastStar
import ModalDistribution.LowerBound.ConstantTotal.DepthTwoClassification
import ModalDistribution.LowerBound.SeedSearch.SeedProtectedOptimum

/-! # Restricting the joint learner/payload sort can change the optimum

The protected learner list has one member. A single unprotected learner,
whose identifier lies outside an arbitrarily large retained finite interval,
forces participant zero to remain sequential. Deleting that learner when
truncating the joint sort loses this constraint. This is a counterexample to
joint-sort restriction, not to a payload-only cutoff preserving the original
topology, learner universe, and full environment.
-/

namespace ModalDistribution.LowerBound.PayloadDomainRestriction

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open TopologyDepth.Synthesis (Target Within)
open SeedProtectedOptimum (RealizableOn)
open scoped Formula PreHistory

abbrev P := Fin 3

def pair : Set P := fun p => p = 0 ∨ p = 1

def pairSystem : Semifilter P := HidingClockExclusion.principal pair ⟨0,Or.inl rfl⟩

def principal {V : Type} : Topology (signature V) P := fun _ => pairSystem

def extended (special : Nat) : Topology (signature Nat) P := fun (a : Nat) =>
  if a = special then HidingClockExclusion.principal (fun p => p = 0) ⟨0,rfl⟩ else pairSystem

theorem every_zero (special a : Nat) (Q : Set P) (quorum : Q ∈ (extended special a).quorums) :
    (0 : P) ∈ Q := by
  by_cases equal : a = special
  · simp only [extended,if_pos equal] at quorum
    exact quorum 0 rfl
  · simp only [extended,if_neg equal] at quorum
    exact quorum 0 (Or.inl rfl)

abbrev participants : List P := List.finRange 3

theorem allP (p : P) : p ∈ participants := List.mem_ofFn.mpr ⟨p,rfl⟩

abbrev extendedEnvironment (special : Nat) := Environment (fun _ => 0) (extended special) κTop 0

/-- The original stability premise holds; no change of environment convention is used. -/
theorem extended_stable (special : Nat) : LocalEnvStable (extended special) κTop (fun _ => 0) :=
  (HBB4.HeterogeneousRecovery.Concrete.localEnvStable_constant (extended special) κTop 0).mpr
    (HBB4.Local.Hiding.top_envStable (extended special) 0)

/-- One protocol on Nat payloads attains depth two and retains every existing
fast contract, hiding completion and the original live theory. -/
theorem extended_compiler (special : Nat) (learners : List Nat) :
    ∃ Proto : Protocol (signature Nat) P (symbols 0).toBase,
      HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧ Proto.HidingCompletion ∧
      HBB4.HeterogeneousRecovery.Pooled.FastGuarantees Proto (fun a => a ∈ learners) ∧
      Proto.env = extendedEnvironment special ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      ∀ x : Target (extended special), x.learner ∈ learners →
        ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within 2 x M := by
  let Proto := HubFast.protocol (extended special) κTop 0 participants allP learners
  have single : (fun p : P => p = 0) ∈ (extended special special).quorums := by
    simp only [extended,HidingClockExclusion.principal]
    exact fun _ member => member
  have environment : Proto.env = extendedEnvironment special :=
    HubFast.standard_environment_eq_budget (extended special) 0 (every_zero special)
      single single (fun _ member _ => member) (fun _ => 0) participants allP learners
  obtain ⟨correct,hidden,fast,network,targets⟩ :=
    HubFast.combined (extended special) κTop 0 (every_zero special) participants allP learners
  exact ⟨Proto,correct,hidden,fast,environment,network,targets⟩

theorem extended_two (special : Nat) :
    RealizableOn (extended special) (extendedEnvironment special) [0] 2 := by
  obtain ⟨Proto,correct,hidden,_,environment,network,targets⟩ := extended_compiler special [0]
  exact ⟨Proto,correct,hidden,environment,network,targets⟩

/-- Every target depth is at least two, so the preceding bound is exact. -/
theorem extended_lower (special cap : Nat)
    (realized : RealizableOn (extended special) (extendedEnvironment special) [0] cap) : 2 ≤ cap := by
  let target : Target (extended special) :=
    ⟨(0 : Nat),(0 : Nat),Set.univ,(by
      obtain ⟨Q,quorum⟩ := (extended special (0 : Nat)).nonempty
      exact (extended special (0 : Nat)).upwardClosed quorum (fun _ _ => trivial)),
      2,trivial,⟨0,trivial,by decide⟩⟩
  obtain ⟨_,_,_,_,_,targets⟩ := realized
  obtain ⟨_,_,_,_,_,_,_,d,_,_,_,_,_,after,depth⟩ := targets target (List.mem_singleton.mpr rfl)
  exact Nat.le_trans (TopologyDepth.after_lower after) depth

/-- The original infinite instance has a nonempty standard environment. -/
theorem extended_nonempty (special : Nat) : ∃ M, extendedEnvironment special M := by
  let target : Target (extended special) :=
    ⟨(0 : Nat),(0 : Nat),Set.univ,(by
      obtain ⟨Q,quorum⟩ := (extended special (0 : Nat)).nonempty
      exact (extended special (0 : Nat)).upwardClosed quorum (fun _ _ => trivial)),
      2,trivial,⟨0,trivial,by decide⟩⟩
  obtain ⟨Proto,_,_,environment,_,targets⟩ := extended_two special
  obtain ⟨M,_,valid,_⟩ := targets target (List.mem_singleton.mpr rfl)
  exact ⟨M,environment ▸ valid⟩

/-- The retained principal-quorum instance also satisfies stability. -/
theorem principal_stable {V : Type} : LocalEnvStable (principal (V := V)) κTop (fun _ => 0) :=
  (HBB4.HeterogeneousRecovery.Concrete.localEnvStable_constant principal κTop 0).mpr
    (HBB4.Local.Hiding.top_envStable principal 0)

/-- The retained instance has a nonempty standard environment. -/
theorem principal_nonempty {V : Type} :
    ∃ M, TopologyDepth.Synthesis.Zero.Environment (principal (V := V)) κTop M := by
  let M := PaddedEcho.run (principal (V := V)) κTop ∅ emptyHist
  refine ⟨M,DepthTwoClassification.standard_of_hits
    (S := fun p : P => p = 0) ?_ rfl (PaddedEcho.run_corr ..) ?_⟩
  · intro U left W right
    exact ⟨0,rfl,left 0 (Or.inl rfl),right 0 (Or.inl rfl)⟩
  · intro p _ w z member
    exact (mem_emptyHist w member).elim

/-- A protected principal-quorum learner cannot serve every target at depth
two when participant two is an eligible designated deliverer. No finite-value
hypothesis is used in this lower bound. -/
theorem principal_lower {V : Type} (learners : List V) {a v u : V}
    (member : a ∈ learners) (different : v ≠ u) (cap : Nat)
    (realized : RealizableOn (principal (V := V))
      (TopologyDepth.Synthesis.Zero.Environment principal κTop) learners cap) : 3 ≤ cap := by
  let target : Target (principal (V := V)) :=
    ⟨a,v,Set.univ,(fun _ _ => trivial),2,trivial,⟨0,trivial,by decide⟩⟩
  obtain ⟨Proto,correct,_,environment,_,targets⟩ := realized
  obtain ⟨M,execution,env,_,_,_,⟨s,_,_,unique⟩,d,present,delivery,place,_,honest,_,depth⟩ :=
    targets target member
  have standard : TopologyDepth.Synthesis.Zero.Environment principal κTop M := environment ▸ env
  obtain ⟨r,inPair,notProposer⟩ : ∃ r ∈ pair, r ≠ s.place := by
    by_cases zero : s.place = 0
    · exact ⟨1,Or.inr rfl,by rw [zero]; decide⟩
    · exact ⟨0,Or.inl rfl,Ne.symm zero⟩
  let sequential : Set P := fun p => p = r
  have hits : ∀ U ∈ pairSystem.quorums, ∀ W ∈ pairSystem.quorums,
      ∃ p, p ∈ sequential ∧ p ∈ U ∧ p ∈ W := by
    intro U left W right
    exact ⟨r,rfl,left r inPair,right r inPair⟩
  have lower := DepthTwoQuorumObstruction.lower_of_profile Proto correct principal κTop sequential
    (fun N topology correlation seq => environment ▸
      DepthTwoClassification.standard_of_hits hits topology correlation seq)
    member different (fun _ _ _ => trivial) (R := pair) (fun _ h => h)
    execution standard.2.1 standard.2.2 unique present delivery honest (by
      intro p same _
      change p = r at same
      subst p
      refine ⟨notProposer,?_⟩
      change d.place = (2 : P) at place
      rw [place]
      rcases inPair with zero | one
      · rw [zero]; decide
      · rw [one]; decide)
  exact Nat.le_trans lower depth

/-- For any finite size m+2, choose the exceptional learner outside that
interval. Restriction along Fin.val makes every retained learner principal. -/
theorem restricted_topology (m : Nat) :
    (fun a : Fin (m+2) => extended (m+2) a.val) = principal (V := Fin (m+2)) := by
  funext a
  have unequal : a.val ≠ m+2 := by omega
  simp only [extended,if_neg unequal,principal]

/-- An arbitrarily large finite joint-sort restriction loses depth-two
feasibility although the original Nat instance has exact optimum two. -/
theorem restriction_gap (m : Nat) :
    RealizableOn (extended (m+2)) (extendedEnvironment (m+2)) [0] 2 ∧
    ¬ RealizableOn (principal (V := Fin (m+2)))
      (TopologyDepth.Synthesis.Zero.Environment principal κTop) [0] 2 := by
  refine ⟨extended_two (m+2),?_⟩
  intro realized
  have lower := principal_lower [0] (a := (0 : Fin (m+2))) (v := (0 : Fin (m+2)))
    (u := (1 : Fin (m+2))) (List.mem_singleton.mpr rfl) (by
      intro equal
      have values := congrArg Fin.val equal
      simp only [Fin.val_zero,Fin.val_one] at values
      omega) 2 realized
  omega

/-- info: 'ModalDistribution.LowerBound.PayloadDomainRestriction.restriction_gap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms restriction_gap

end ModalDistribution.LowerBound.PayloadDomainRestriction
