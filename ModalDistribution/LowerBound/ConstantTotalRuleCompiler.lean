import ModalDistribution.LowerBound.RichSeedFamilyExecutable
import ModalDistribution.LowerBound.RichSeedFamilyCompiler
import ModalDistribution.LowerBound.RichSeedCompiledExecutable
import ModalDistribution.LowerBound.ConstantTotalEnvironmentCertificate
import ModalDistribution.LowerBound.PairTokenFastCountable
import ModalDistribution.LowerBound.EmptySeedFastExecutable

/-! # One executable selector for the constant-total optimum

Finite participant and quorum lists select a concrete hub, a concrete pair,
the infinite rich-seed family, or the empty-seed recovery rules. No protocol
or participant witness is selected by choice. The result records the exact
depth and a terminating Boolean test for its permitted finite histories.
-/

namespace ModalDistribution.LowerBound.ConstantTotalRuleCompiler

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open DepthTwoClassification.Executable (Basis hubCheck pairCheck boundaryCheck)
open DepthThreeQuorumCheck (doubleTripleCheck depthCheck)
open SeedReady.Fast.Executable (labelCheck labelCheck_spec)
open HubFast.Executable (args permittedCheck permittedCheck_spec)
open RichSeedFamilyFast.Executable (FreshSupply)
open scoped Formula PreHistory

abbrev Hist (P V : Type) := History P (signature V).EventType
abbrev W (P V : Type) := World P (signature V).EventType

variable {P V : Type} [DecidableEq P] [DecidableEq V]

namespace HubChecker

def stepCheck (participants : List P) (hub : P) (learners : List V) (w : W P V) : Bool :=
  decide (∃ v ∈ args w.event, labelCheck w ⟨.propose,[v]⟩ = true) ||
    decide (∃ v ∈ args w.event, labelCheck w ⟨.echo,[v]⟩ = true ∧
      permittedCheck participants hub w.place w.time (.echo v) = true) ||
    decide (∃ a ∈ learners, ∃ v ∈ args w.event, labelCheck w ⟨.deliverSlow,[a,v]⟩ = true ∧
      permittedCheck participants hub w.place w.time (.slow a v) = true) ||
    decide (∃ a ∈ learners, ∃ v ∈ args w.event, labelCheck w ⟨.deliverFast,[a,v]⟩ = true ∧
      permittedCheck participants hub w.place w.time (.fast a v) = true)

theorem stepCheck_spec (participants : List P) (allP : ∀ p, p ∈ participants)
    (hub : P) (learners : List V) (w : W P V) :
    stepCheck participants hub learners w = true ↔
      (∃ v, w.event = .some ⟨.propose,[v]⟩) ∨
      ∃ a : HubFast.Action V, w.event = .some a.atom ∧ HubFast.Qualified learners a ∧
        HubFast.Permitted hub w.place w.time a := by
  simp only [stepCheck,Bool.or_eq_true,decide_eq_true_eq,labelCheck_spec,
    permittedCheck_spec participants allP]
  constructor
  · rintro (((⟨v,_,label⟩ | ⟨v,_,label,guard⟩) | ⟨a,member,v,_,label,guard⟩) |
      ⟨a,member,v,_,label,guard⟩)
    · exact Or.inl ⟨v,label⟩
    · exact Or.inr ⟨.echo v,label,trivial,guard⟩
    · exact Or.inr ⟨.slow a v,label,member,guard⟩
    · exact Or.inr ⟨.fast a v,label,member,guard⟩
  · rintro (⟨v,label⟩ | ⟨action,label,qualified,guard⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨v,by rw [label]; exact List.mem_cons_self,label⟩))
    · cases action with
      | echo v =>
        exact Or.inl (Or.inl (Or.inr ⟨v,by rw [label]; exact List.mem_cons_self,label,guard⟩))
      | slow a v =>
        exact Or.inl (Or.inr ⟨a,qualified,v,by rw [label]; exact List.mem_cons_of_mem _ List.mem_cons_self,label,guard⟩)
      | fast a v =>
        exact Or.inr ⟨a,qualified,v,by rw [label]; exact List.mem_cons_of_mem _ List.mem_cons_self,label,guard⟩

def rulesCheck (participants : List P) (hub : P) (learners : List V) (H : Hist P V) : Bool :=
  H.val.toList.all fun w => match w.event with
    | .none => true
    | .some _ => stepCheck participants hub learners w

theorem rulesCheck_spec (participants : List P) (allP : ∀ p, p ∈ participants)
    (hub : P) (learners : List V) (H : Hist P V) :
    rulesCheck participants hub learners H = true ↔ HubFast.Rules hub learners H := by
  simp only [rulesCheck,List.all_eq_true]
  constructor
  · intro checked w member A label
    have item := checked w (mem_toList.mpr member)
    simp only [label] at item
    exact (stepCheck_spec participants allP hub learners w).mp item
  · intro rules w member
    cases label : w.event with
    | none => rfl
    | some A =>
      exact (stepCheck_spec participants allP hub learners w).mpr
        (rules w (mem_toList.mp member) A label)

end HubChecker

def hubPredicate (bases : List (List P)) (p : P) : Bool :=
  decide ((∀ Q ∈ bases, p ∈ Q) ∧
    ∃ U ∈ bases, ∃ W ∈ bases, ∀ x ∈ U, x ∈ W → x = p)

def findHub (participants : List P) (bases : List (List P)) : Option P :=
  participants.find? (hubPredicate bases)

def pairs (participants : List P) : List (P × P) :=
  participants.flatMap fun p => participants.map fun q => (p,q)

def pairPredicate (participants : List P) (bases : List (List P)) (pair : P × P) : Bool :=
  decide (pair.1 ≠ pair.2 ∧ (∀ x ∈ participants, x = pair.1 ∨ x = pair.2) ∧
    ∀ Q ∈ bases, ∀ x ∈ participants, x ∈ Q)

def findPair (participants : List P) (bases : List (List P)) : Option (P × P) :=
  (pairs participants).find? (pairPredicate participants bases)

theorem findHub_none (participants : List P) (bases : List (List P)) :
    findHub participants bases = none ↔ hubCheck participants bases = false := by
  simp [findHub,List.find?_eq_none,hubPredicate,hubCheck]

omit [DecidableEq P] in
theorem mem_pairs (participants : List P) (p q : P) :
    (p,q) ∈ pairs participants ↔ p ∈ participants ∧ q ∈ participants := by
  simp [pairs,List.mem_flatMap,List.mem_map]

theorem findPair_none (participants : List P) (bases : List (List P)) :
    findPair participants bases = none ↔ pairCheck participants bases = false := by
  simp only [findPair,List.find?_eq_none,pairPredicate,decide_eq_true_eq,pairCheck,
    decide_eq_false_iff_not]
  constructor
  · intro absent ⟨p,hp,q,hq,property⟩
    exact absent (p,q) ((mem_pairs participants p q).mpr ⟨hp,hq⟩) property
  · intro absent ⟨p,q⟩ member property
    obtain ⟨hp,hq⟩ := (mem_pairs participants p q).mp member
    exact absent ⟨p,hp,q,hq,property⟩

theorem findHub_sound (participants : List P) (bases : List (List P)) {p : P}
    (found : findHub participants bases = some p) :
    p ∈ participants ∧ (∀ Q ∈ bases, p ∈ Q) ∧
      ∃ U ∈ bases, ∃ W ∈ bases, ∀ x ∈ U, x ∈ W → x = p := by
  refine ⟨List.mem_of_find?_eq_some found,?_⟩
  exact of_decide_eq_true (List.find?_some (p := hubPredicate bases) found)

theorem findPair_sound (participants : List P) (bases : List (List P)) {pair : P × P}
    (found : findPair participants bases = some pair) :
    pair.1 ∈ participants ∧ pair.2 ∈ participants ∧
      pair.1 ≠ pair.2 ∧ (∀ x ∈ participants, x = pair.1 ∨ x = pair.2) ∧
        ∀ Q ∈ bases, ∀ x ∈ participants, x ∈ Q := by
  have member := List.mem_of_find?_eq_some found
  have property := of_decide_eq_true
    (List.find?_some (p := pairPredicate participants bases) found)
  obtain ⟨hp,hq⟩ := (mem_pairs participants pair.1 pair.2).mp member
  exact ⟨hp,hq,property⟩

@[reducible] def pairInstance (participants : List P) (allP : ∀ p, p ∈ participants)
    (bases : List (List P)) (pair : P × P) (found : findPair participants bases = some pair) :
    PairToken.TwoParticipants P where
  first := pair.1
  second := pair.2
  distinct := (findPair_sound participants bases found).2.2.1
  covers p := (findPair_sound participants bases found).2.2.2.1 p (allP p)

inductive Branch (P : Type) where
  | hub (participant : P)
  | pair (first second : P)
  | rich
  | recovery
  deriving Repr

structure Output (P V : Type) where
  depth : Nat
  branch : Branch P
  checkHistory : Hist P V → Bool

variable [Nonempty P]

/-- Compile the finite input directly to executable local-history rules.
The fresh supply is used only by the depth-three infinite seed guard. -/
def compile (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V) (bases : List (List P))
    (supply : FreshSupply V) : Output P V :=
  match findHub participants bases with
  | some hub => ⟨2,.hub hub,HubChecker.rulesCheck participants hub learners⟩
  | none => match foundPair : findPair participants bases with
    | some pair =>
      letI := pairInstance participants allP bases pair foundPair
      ⟨2,.pair pair.1 pair.2,PairToken.Fast.Executable.rulesCheck learners⟩
    | none =>
      if doubleTripleCheck bases then
        let templates := RichSeedTemplateEnumeration.enumerate participants learners anchor (fun _ => bases)
        let data := ConstantTotalEnvironmentCertificate.data participants bases
        ⟨3,.rich,RichSeedFamilyFast.Executable.rulesCheck templates data participants learners
          (fun _ => bases) supply⟩
      else ⟨4,.recovery,EmptySeedFast.Executable.rulesCheck participants learners (fun _ => bases)⟩

omit [Nonempty P] in
theorem compile_depth (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V) (bases : List (List P)) (supply : FreshSupply V) :
    (compile participants allP learners anchor bases supply).depth = depthCheck participants bases := by
  unfold compile
  split
  · rename_i p hub
    have yes : hubCheck participants bases = true := by
      cases checked : hubCheck participants bases with
      | true => rfl
      | false => have missing := (findHub_none participants bases).mpr checked; rw [hub] at missing; cases missing
    simp [depthCheck,boundaryCheck,yes]
  · rename_i hub
    have noHub := (findHub_none participants bases).mp hub
    split
    · rename_i pq pair
      have yes : pairCheck participants bases = true := by
        cases checked : pairCheck participants bases with
        | true => rfl
        | false => have missing := (findPair_none participants bases).mpr checked; rw [pair] at missing; cases missing
      simp [depthCheck,boundaryCheck,noHub,yes]
    · rename_i pair
      have noPair := (findPair_none participants bases).mp pair
      simp only [depthCheck,boundaryCheck,noHub,noPair,Bool.false_or,
        Bool.false_eq_true,↓reduceIte]
      split <;> rfl

/-- This interpreter appends the requested event exactly when the compiled
finite-history test accepts the resulting history. -/
def perform (output : Output P V) (H : Hist P V) (p : P) (event : (signature V).EventType) :
    Option (Hist P V) :=
  let next := HBB4.Stable.Construction.append H p (.some event)
  if output.checkHistory next then some next else none

omit [DecidableEq P] [DecidableEq V] [Nonempty P] in
theorem uniformBasis (L : Semifilter P) (bases : List (List P)) (basis : Basis L bases) :
    ExposureProfileEnvironment.QuorumBasis (RichSeedFamilyFast.T (V := V) L) (fun _ => bases) :=
  ⟨fun _ Q hq => basis.sound Q hq,fun _ Q hq => basis.covers Q hq⟩

/-- The protocol selected by the same finite tests as `compile`. The
correctness premises are erased from its executable history predicate. -/
def selectedProtocol
    (L : Semifilter P) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V) (anchorListed : anchor ∈ learners)
    (bases : List (List P)) (basis : Basis L bases)
    (B : V → Nat)
    (stable : HBB4.HeterogeneousRecovery.Concrete.LocalEnvStable (RichSeedFamilyFast.T L) κTop B)
    (supply : FreshSupply V) : Protocol (signature V) P (symbols 0).toBase :=
  match findHub participants bases with
  | some hub => HubFast.protocol (RichSeedFamilyFast.T L) κTop hub participants allP learners
  | none => match foundPair : findPair participants bases with
    | some pair =>
      letI := pairInstance participants allP bases pair foundPair
      PairToken.Fast.protocol (RichSeedFamilyFast.T L) κTop learners
    | none =>
      if triple : doubleTripleCheck bases then
        let property := (DepthThreeClassification.doubleTriple_iff L).mp
          ((DepthThreeQuorumCheck.doubleTripleCheck_spec L bases basis).mp triple)
        RichSeedFamilyFast.compiledProtocol L property B participants allP learners anchor
          anchorListed (fun _ => bases) (uniformBasis L bases basis) stable supply.choose supply.absent
      else EmptySeedFast.protocol (RichSeedFamilyFast.T L) B participants allP learners anchor stable

/-- Exact agreement between the generated Boolean rules and the selected
protocol's finite-history execution predicate, in every branch. -/
theorem compile_check_spec
    (L : Semifilter P) (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (anchor : V) (anchorListed : anchor ∈ learners)
    (bases : List (List P)) (basis : Basis L bases)
    (B : V → Nat)
    (stable : HBB4.HeterogeneousRecovery.Concrete.LocalEnvStable (RichSeedFamilyFast.T L) κTop B)
    (supply : FreshSupply V) (M : Model (signature V) P) :
    (compile participants allP learners anchor bases supply).checkHistory M.history = true ↔
      M ∈ (selectedProtocol L participants allP learners anchor anchorListed bases basis B stable supply).executions := by
  unfold compile selectedProtocol
  split
  · rename_i hub found
    exact HubChecker.rulesCheck_spec participants allP hub learners M.history
  · rename_i noHub
    split
    · rename_i pair found
      letI := pairInstance participants allP bases pair found
      exact PairToken.Fast.Executable.rulesCheck_spec learners M.history
    · rename_i noPair
      split
      · rename_i triple
        exact RichSeedCompiledExecutable.protocol_check_spec L
          ((DepthThreeClassification.doubleTriple_iff L).mp
            ((DepthThreeQuorumCheck.doubleTripleCheck_spec L bases basis).mp triple))
          participants allP bases basis learners anchor anchorListed supply B stable M
      · exact EmptySeedFast.Executable.protocol_check_spec (RichSeedFamilyFast.T L) B participants allP
          learners (fun _ => bases) (uniformBasis L bases basis) anchor stable M

/-- info: 'ModalDistribution.LowerBound.ConstantTotalRuleCompiler.compile_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compile_depth
/-- info: 'ModalDistribution.LowerBound.ConstantTotalRuleCompiler.compile_check_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compile_check_spec

end ModalDistribution.LowerBound.ConstantTotalRuleCompiler
