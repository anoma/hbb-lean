import ModalDistribution.LowerBound.SeedCompiler.SeedReadyTargets
import ModalDistribution.LowerBound.ContinuationKernel.ExposureSeedFiniteTest
import ModalDistribution.LowerBound.SeedCompiler.SeedReadyExecutable

/-! # Executable enumeration of all protected target quorums

Quorums are enumerated through every participant mask, including supersets of
the supplied basis quorums. Each eligible key records the learner, payload,
entire quorum, and designated deliverer of an original target.
-/

namespace ModalDistribution.LowerBound.SeedTargetEnumeration

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open TopologyDepth.Synthesis (Target)
open ExposureProfileEnvironment (QuorumBasis)
open ExposureSeedFiniteTest (liveLists liveLists_complete)
open ExposureSeedFiniteTest.Executable (quorumCheck quorumCheck_spec)
open scoped Formula PreHistory

variable {P V : Type}

structure Key (P V : Type) where
  learner : V
  value : V
  quorum : List P
  deliverer : P
  deriving DecidableEq

def Eligible (T : Topology (signature V) P) (k : Key P V) : Prop :=
  (fun p => p ∈ k.quorum) ∈ (T k.learner).quorums ∧
  k.deliverer ∈ k.quorum ∧ ∃ p ∈ k.quorum, p ≠ k.deliverer

def target (T : Topology (signature V) P) (k : Key P V) (eligible : Eligible T k) : Target T :=
  ⟨k.learner,k.value,(fun p => p ∈ k.quorum),eligible.1,k.deliverer,
    eligible.2.1,eligible.2.2⟩

def Matches {T : Topology (signature V) P} (k : Key P V) (x : Target T) : Prop :=
  k.learner = x.learner ∧ k.value = x.value ∧
  (∀ p, p ∈ k.quorum ↔ p ∈ x.quorum) ∧ k.deliverer = x.deliverer

theorem matches_eligible {T : Topology (signature V) P} {k : Key P V} {x : Target T}
    (matching : Matches k x) : Eligible T k := by
  have quorum : (fun p => p ∈ k.quorum) = x.quorum :=
    funext fun p => propext (matching.2.2.1 p)
  refine ⟨?_,?_,?_⟩
  · rw [matching.1,quorum]
    exact x.quorum_ok
  · rw [matching.2.2.2]
    exact (matching.2.2.1 x.deliverer).mpr x.member
  · obtain ⟨p,hp,different⟩ := x.other
    exact ⟨p,(matching.2.2.1 p).mpr hp,matching.2.2.2 ▸ different⟩

theorem target_eq {T : Topology (signature V) P} {k : Key P V} {x : Target T}
    (matching : Matches k x) (eligible : Eligible T k) : target T k eligible = x := by
  cases k with
  | mk learner value quorum deliverer =>
    cases x with
    | mk a v Q hQ p hp other =>
      obtain ⟨rfl,rfl,sets,rfl⟩ := matching
      have eq : (fun p => p ∈ quorum) = Q := funext fun p => propext (sets p)
      subst Q
      rfl

variable [DecidableEq P]

def eligibleCheck (bases : V → List (List P)) (k : Key P V) : Bool :=
  quorumCheck bases k.quorum k.learner &&
    decide (k.deliverer ∈ k.quorum ∧ ∃ p ∈ k.quorum, p ≠ k.deliverer)

theorem eligibleCheck_spec (T : Topology (signature V) P)
    (bases : V → List (List P)) (basis : QuorumBasis T bases) (k : Key P V) :
    eligibleCheck bases k = true ↔ Eligible T k := by
  rw [eligibleCheck,Bool.and_eq_true,decide_eq_true_eq,quorumCheck_spec T bases basis]
  apply and_congr _ Iff.rfl
  constructor
  · rintro ⟨Q,hQ,subset⟩
    exact (T k.learner).upwardClosed hQ subset
  · intro quorum
    exact ⟨_,quorum,fun _ h => h⟩

def raw (participants : List P) (values learners : List V) : List (Key P V) :=
  learners.flatMap fun a => values.flatMap fun v =>
    (liveLists participants).flatMap fun quorum => participants.map fun p => ⟨a,v,quorum,p⟩

def enumerate (participants : List P) (values learners : List V)
    (bases : V → List (List P)) : List (Key P V) :=
  (raw participants values learners).filter (eligibleCheck bases)

theorem enumerate_eligible (T : Topology (signature V) P)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (participants : List P) (values learners : List V)
    {k : Key P V} (member : k ∈ enumerate participants values learners bases) : Eligible T k :=
  (eligibleCheck_spec T bases basis k).mp (List.mem_filter.mp member).2

theorem enumerate_learner (participants : List P) (values learners : List V)
    (bases : V → List (List P)) {k : Key P V}
    (member : k ∈ enumerate participants values learners bases) : k.learner ∈ learners := by
  obtain ⟨a,ha,rest⟩ := List.mem_flatMap.mp (List.mem_filter.mp member).1
  obtain ⟨v,_,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨quorum,_,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp rest
  exact ha

/-- Every original protected target is represented, including quorum
supersets and every designated member with another quorum participant. -/
theorem enumerate_complete (T : Topology (signature V) P)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (learners : List V)
    (x : Target T) (inLearners : x.learner ∈ learners) :
    ∃ k ∈ enumerate participants values learners bases, Matches k x := by
  obtain ⟨quorum,hq,same⟩ := liveLists_complete participants allP x.quorum
  let k : Key P V := ⟨x.learner,x.value,quorum,x.deliverer⟩
  have matching : Matches k x := ⟨rfl,rfl,same,rfl⟩
  refine ⟨k,List.mem_filter.mpr ⟨?_,(eligibleCheck_spec T bases basis k).mpr
    (matches_eligible matching)⟩,matching⟩
  exact List.mem_flatMap.mpr ⟨x.learner,inLearners,List.mem_flatMap.mpr
    ⟨x.value,allV x.value,List.mem_flatMap.mpr ⟨quorum,hq,
      List.mem_map.mpr ⟨x.deliverer,allP x.deliverer,rfl⟩⟩⟩⟩

variable [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

open SeedReady.Executable (labelCheck labelCheck_spec)

def usesCheck (quorum : List P) (d : World P (signature V).EventType) : Bool :=
  decide (d.place ∈ quorum ∧ ∀ w ∈ d.time.toList, w.place ∈ quorum)

omit [DecidableEq V] in
theorem usesCheck_spec (quorum : List P) (d : World P (signature V).EventType) :
    usesCheck quorum d = true ↔ UsesOnly (fun p => p ∈ quorum) d := by
  simp only [usesCheck,decide_eq_true_eq,mem_toList,UsesOnly]
  rfl

def honestCheck (participants : List P) (d : World P (signature V).EventType) : Bool :=
  participants.all fun p => HubFast.Executable.sequentialCheck p (cone d)

theorem honestCheck_spec (participants : List P) (allP : ∀ p, p ∈ participants)
    (d : World P (signature V).EventType) : honestCheck participants d = true ↔ HonestCone d := by
  simp only [honestCheck,List.all_eq_true,HubFast.Executable.sequentialCheck_spec,HonestCone]
  exact ⟨fun h p => h p (allP p),fun h p _ => h p⟩

def afterCheck (values : List V) (d : World P (signature V).EventType) : Bool :=
  decide (∀ t ∈ (cone d).toList, t.place = d.place →
    ∃ s ∈ t.time.toList, ∃ v ∈ values, labelCheck s ⟨.propose,[v]⟩ = true)

theorem afterCheck_spec (values : List V) (allV : ∀ v, v ∈ values)
    (d : World P (signature V).EventType) :
    afterCheck values d = true ↔ AfterProposal (symbols 0).toBase d := by
  simp only [afterCheck,decide_eq_true_eq,mem_toList,labelCheck_spec,AfterProposal]
  constructor
  · intro h t ht hp
    obtain ⟨s,hs,v,_,label⟩ := h t ht hp
    exact ⟨s,hs,v,label⟩
  · intro h t ht hp
    obtain ⟨s,hs,v,label⟩ := h t ht hp
    exact ⟨s,hs,v,allV v,label⟩

def UniqueProposal (v : V) (d : World P (signature V).EventType) : Prop :=
  ∃ s ∈ d.time, s.event = .some ⟨.propose,[v]⟩ ∧
    ∀ w ∈ cone d, ∀ u : V, w.event = .some ⟨.propose,[u]⟩ → w = s

def uniqueCheck (values : List V) (v : V) (d : World P (signature V).EventType) : Bool :=
  decide (∃ s ∈ d.time.toList, labelCheck s ⟨.propose,[v]⟩ = true ∧
    ∀ w ∈ (cone d).toList, ∀ u ∈ values, labelCheck w ⟨.propose,[u]⟩ = true → w = s)

theorem uniqueCheck_spec (values : List V) (allV : ∀ v, v ∈ values)
    (v : V) (d : World P (signature V).EventType) :
    uniqueCheck values v d = true ↔ UniqueProposal v d := by
  simp only [uniqueCheck,decide_eq_true_eq,mem_toList,labelCheck_spec,UniqueProposal]
  constructor
  · rintro ⟨s,hs,label,only⟩
    exact ⟨s,hs,label,fun w hw u => only w hw u (allV u)⟩
  · rintro ⟨s,hs,label,only⟩
    exact ⟨s,hs,label,fun w hw u _ => only w hw u⟩

def Witness (cap : Nat) (k : Key P V) (d : World P (signature V).EventType) : Prop :=
  d.event = .some ⟨.deliverSlow,[k.learner,k.value]⟩ ∧ d.place = k.deliverer ∧
  UsesOnly (fun p => p ∈ k.quorum) d ∧ HonestCone d ∧
  AfterProposal (symbols 0).toBase d ∧ worldDepth d ≤ cap ∧ UniqueProposal k.value d

/-- The exact shallow target test. It uses finite syntax operations only;
well-formedness of an assembled seed history is checked separately. -/
def witnessCheck (participants : List P) (values : List V) (cap : Nat)
    (k : Key P V) (d : World P (signature V).EventType) : Bool :=
  decide (labelCheck d ⟨.deliverSlow,[k.learner,k.value]⟩ = true ∧ d.place = k.deliverer ∧
    usesCheck k.quorum d = true ∧ honestCheck participants d = true ∧
    afterCheck values d = true ∧ worldDepth d ≤ cap ∧ uniqueCheck values k.value d = true)

theorem witnessCheck_spec (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (cap : Nat)
    (k : Key P V) (d : World P (signature V).EventType) :
    witnessCheck participants values cap k d = true ↔ Witness cap k d := by
  simp only [witnessCheck,decide_eq_true_eq,labelCheck_spec,usesCheck_spec,
    honestCheck_spec participants allP,afterCheck_spec values allV,
    uniqueCheck_spec values allV,Witness]

def seedTargetCheck (participants : List P) (values : List V)
    (F : History P (signature V).EventType) (cap : Nat) (k : Key P V) : Bool :=
  F.val.toList.any (witnessCheck participants values cap k)

theorem seedTargetCheck_spec [Nonempty P]
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (F : History P (signature V).EventType) (T : Topology (signature V) P)
    (cap : Nat) (k : Key P V) (eligible : Eligible T k) :
    seedTargetCheck participants values F cap k = true ↔
      SeedReady.SeedTarget F cap (target T k eligible) := by
  simp only [seedTargetCheck,List.any_eq_true,mem_toList,
    witnessCheck_spec participants allP values allV]
  rfl

/-- info: 'ModalDistribution.LowerBound.SeedTargetEnumeration.enumerate_complete' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms enumerate_complete

/-- info: 'ModalDistribution.LowerBound.SeedTargetEnumeration.seedTargetCheck_spec' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seedTargetCheck_spec

private def exampleKey : Key (Fin 2) Bool := ⟨false,true,[0,1],1⟩
private def exampleProposal : World (Fin 2) (signature Bool).EventType :=
  (0,.some ⟨.propose,[true]⟩,.mk [])
private def exampleDelivery : World (Fin 2) (signature Bool).EventType :=
  (1,.some ⟨.deliverSlow,[false,true]⟩,.mk [exampleProposal])

#guard eligibleCheck (fun _ : Bool => [[0,1]]) exampleKey
#guard witnessCheck [0,1] [false,true] 2 exampleKey exampleDelivery
#guard !(witnessCheck [0,1] [false,true] 1 exampleKey exampleDelivery)

end ModalDistribution.LowerBound.SeedTargetEnumeration
