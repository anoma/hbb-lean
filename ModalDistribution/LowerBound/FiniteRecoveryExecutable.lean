import ModalDistribution.LowerBound.GuardedLearnerRecoveryRules
import ModalDistribution.LowerBound.SeedReadyExecutable

/-! # Finite executable data for ranked recovery

Correlation classes use Boolean masks on the finite value list. Report sets
use filtered finite evidence lists. The specifications quantify over semantic
sets; every evaluator uses finite lists and structural equality.
-/

namespace ModalDistribution.LowerBound.FiniteRecoveryExecutable

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.FrozenRecovery.Concrete (View view Matches Seen Own Cert signs Code finiteCode)
open ExposureProfileEnvironment (QuorumBasis)
open SeedReady.Executable (labelCheck labelCheck_spec)
open scoped Formula PreHistory

variable {P V α : Type}

abbrev Mask (V : Type) := V → Bool
def asSet (mask : Mask V) : Set V := fun v => mask v = true

def encodeMask : List V → Mask V → Nat
  | [], _ => 0
  | v::vs, mask => if mask v then 2 * encodeMask vs mask + 1 else 2 * encodeMask vs mask

theorem encodeMask_spec (values : List V) (mask : Mask V) :
    encodeMask values mask = HBB4.FrozenRecovery.FiniteTags.encode values (asSet mask) := by
  classical
  induction values with
  | nil => rfl
  | cons v values ih =>
    by_cases yes : mask v = true
    · have member : v ∈ asSet mask := yes
      simp only [encodeMask,HBB4.FrozenRecovery.FiniteTags.encode,ih,yes,member,if_true]
    · have absent : ¬ v ∈ asSet mask := yes
      simp only [encodeMask,HBB4.FrozenRecovery.FiniteTags.encode,ih,yes,absent,Bool.false_eq_true,if_false]

variable [DecidableEq V]

def masks (values : List V) : List (Mask V) := ExposureProfileEnvironment.profiles values

theorem masks_complete (values : List V) (allV : ∀ v, v ∈ values) (C : Set V) :
    ∃ mask ∈ masks values, asSet mask = C := by
  classical
  let mask : Mask V := fun v => decide (v ∈ C)
  refine ⟨mask,ExposureProfileEnvironment.profiles_complete values allV mask,?_⟩
  funext v
  apply propext
  change decide (v ∈ C) = true ↔ v ∈ C
  exact Iff.of_eq (decide_eq_true_eq (p := v ∈ C))

section Subsets

variable [DecidableEq α]

def subLists (xs : List α) : List (List α) :=
  (ExposureProfileEnvironment.profiles xs).map fun mask => xs.filter mask

theorem subLists_within (xs : List α) {ys : List α} (member : ys ∈ subLists xs) :
    ∀ y ∈ ys, y ∈ xs := by
  obtain ⟨mask,_,rfl⟩ := List.mem_map.mp member
  exact fun _ hy => (List.mem_filter.mp hy).1

theorem subLists_complete (xs : List α) (C : Set α) (within : ∀ x ∈ C, x ∈ xs) :
    ∃ ys ∈ subLists xs, ∀ x, x ∈ ys ↔ x ∈ C := by
  classical
  let wanted : α → Bool := fun x => decide (x ∈ C)
  obtain ⟨mask,member,matching⟩ := ExposureProfileEnvironment.profiles_complete_on xs wanted
  refine ⟨xs.filter mask,List.mem_map.mpr ⟨mask,member,rfl⟩,?_⟩
  intro x
  constructor
  · intro inside
    obtain ⟨listed,yes⟩ := List.mem_filter.mp inside
    rw [matching x listed] at yes
    exact of_decide_eq_true yes
  · intro inside
    apply List.mem_filter.mpr
    refine ⟨within x inside,?_⟩
    rw [matching x (within x inside)]
    exact decide_eq_true inside

end Subsets

variable [DecidableEq P]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

abbrev W (P V : Type) := World P (signature V).EventType
abbrev H (P V : Type) := History P (signature V).EventType

def seenCheck (h : PreHistory P (signature V).EventType) (E : (signature V).EventType) : Bool :=
  h.toList.any fun w => labelCheck w E

def ownCheck (h : PreHistory P (signature V).EventType) (p : P) (E : (signature V).EventType) : Bool :=
  h.toList.any fun w => decide (w.place = p) && labelCheck w E

theorem seenCheck_spec (κ : Correlation (signature V) P) (p : P)
    (h : PreHistory P (signature V).EventType) (E : (signature V).EventType) :
    seenCheck h E = true ↔ Seen (view κ p h) E := by
  simp only [seenCheck,List.any_eq_true,labelCheck_spec,mem_toList,HBB4.FrozenRecovery.Concrete.seen_iff]

theorem ownCheck_spec (κ : Correlation (signature V) P) (observer p : P)
    (h : PreHistory P (signature V).EventType) (E : (signature V).EventType) :
    ownCheck h p E = true ↔ Own (view κ observer h) p E := by
  simp only [ownCheck,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,labelCheck_spec,
    mem_toList,HBB4.FrozenRecovery.Concrete.own_iff]

def signsCheck (bases : V → List (List P)) (records : List (W P V))
    (a : V) (predicate : W P V → Bool) : Bool :=
  decide (∃ Q ∈ bases a, ∀ p ∈ Q, ∃ w ∈ records, w.place = p ∧ predicate w = true)

omit [DecidableEq V] in
theorem signsCheck_spec (T : Topology (signature V) P)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (records : List (W P V)) (a : V) (predicate : W P V → Bool) :
    signsCheck bases records a predicate = true ↔
      signs T a (fun w => w ∈ records ∧ predicate w = true) := by
  rw [signsCheck,decide_eq_true_eq]
  constructor
  · rintro ⟨Q,listed,members⟩
    refine ⟨_,basis.sound a Q listed,?_⟩
    intro p hp
    obtain ⟨w,member,author,yes⟩ := members p hp
    exact ⟨w,author,member,yes⟩
  · rintro ⟨Q,quorum,members⟩
    obtain ⟨R,listed,within⟩ := basis.covers a Q quorum
    refine ⟨R,listed,?_⟩
    intro p hp
    obtain ⟨w,author,member,yes⟩ := members p (within p hp)
    exact ⟨w,member,author,yes⟩

def certCheck (bases : V → List (List P)) (h : PreHistory P (signature V).EventType)
    (a : V) (E : (signature V).EventType) : Bool := signsCheck bases h.toList a (labelCheck · E)

theorem certCheck_spec (T : Topology (signature V) P)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (κ : Correlation (signature V) P) (p : P)
    (h : PreHistory P (signature V).EventType) (a : V) (E : (signature V).EventType) :
    certCheck bases h a E = true ↔ Cert T (view κ p h) a E := by
  rw [certCheck,signsCheck_spec T bases basis]
  have predicates : (fun w : W P V => w ∈ h.toList ∧ labelCheck w E = true) =
      (fun w => w ∈ (view κ p h).evidence ∧ Matches E w) := by
    funext w
    apply propext
    simp only [mem_toList,labelCheck_spec,view,Matches]
    constructor
    · rintro ⟨member,label⟩
      refine ⟨⟨member,?_⟩,label⟩
      rw [label]
      exact fun impossible => nomatch impossible
    · rintro ⟨⟨member,_⟩,label⟩
      exact ⟨member,label⟩
  rw [predicates]
  rfl

theorem certCheck_hasCert (T : Topology (signature V) P)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (w : W P V) (a : V) (E : (signature V).EventType) :
    certCheck bases w.time a E = true ↔ HBB4.HasCert T a w E := by
  simp only [certCheck,signsCheck,decide_eq_true_eq,mem_toList,labelCheck_spec]
  constructor
  · rintro ⟨Q,hQ,members⟩
    exact ⟨_,basis.sound a Q hQ,members⟩
  · rintro ⟨Q,hQ,members⟩
    obtain ⟨R,hR,within⟩ := basis.covers a Q hQ
    exact ⟨R,hR,fun p hp => members p (within p hp)⟩

def voteRank (w : W P V) : Option Nat :=
  match w.event with
  | .none => none
  | .some E => match E.sym with
    | .vote n => some n
    | _ => none

def ranks (h : PreHistory P (signature V).EventType) : List Nat := h.toList.filterMap voteRank

omit [DecidableEq P] [DecidableEq V] in
theorem rank_mem_of_seen (κ : Correlation (signature V) P) (p : P)
    (h : PreHistory P (signature V).EventType) (a v : V) (n : Nat)
    (seen : Seen (view κ p h) ⟨.vote n,[a,v]⟩) : n ∈ ranks h := by
  obtain ⟨w,member,label⟩ := HBB4.FrozenRecovery.Concrete.seen_iff.mp seen
  apply List.mem_filterMap.mpr
  refine ⟨w,mem_toList.mpr member,?_⟩
  simp only [voteRank,label]

def triggerAtom (values : List V) (tag : Nat) (mask : Mask V) (a : V) : (signature V).EventType :=
  ⟨.vote (tag+4*encodeMask values mask),[a]⟩
def sealAtom (values : List V) (tag : Nat) (mask : Mask V) : (signature V).EventType :=
  ⟨.vote (tag+4*encodeMask values mask+1),[]⟩
def echoRAtom (values : List V) (tag : Nat) (mask : Mask V) (v : V) : (signature V).EventType :=
  ⟨.vote (tag+4*encodeMask values mask+2),[v]⟩
def readyRAtom (values : List V) (tag : Nat) (mask : Mask V) (v : V) : (signature V).EventType :=
  ⟨.vote (tag+4*encodeMask values mask+3),[v]⟩

omit [DecidableEq P] [DecidableEq V] in
theorem triggerAtom_spec (values : List V) (allV : ∀ v, v ∈ values)
    (tag r : Nat) (mask : Mask V) (a : V) :
    triggerAtom values tag mask a =
      (GuardedLearnerRecovery.Action.trigger (asSet mask) a : GuardedLearnerRecovery.Action V r).atom
        (finiteCode values allV) tag := by
  simp only [triggerAtom,GuardedLearnerRecovery.Action.atom,finiteCode,encodeMask_spec]

omit [DecidableEq P] [DecidableEq V] in
theorem sealAtom_spec (values : List V) (allV : ∀ v, v ∈ values)
    (tag r : Nat) (mask : Mask V) :
    sealAtom values tag mask =
      (GuardedLearnerRecovery.Action.seal (asSet mask) : GuardedLearnerRecovery.Action V r).atom
        (finiteCode values allV) tag := by
  simp only [sealAtom,GuardedLearnerRecovery.Action.atom,finiteCode,encodeMask_spec]

omit [DecidableEq P] [DecidableEq V] in
theorem echoRAtom_spec (values : List V) (allV : ∀ v, v ∈ values)
    (tag r : Nat) (mask : Mask V) (v : V) :
    echoRAtom values tag mask v =
      (GuardedLearnerRecovery.Action.echoR (asSet mask) v : GuardedLearnerRecovery.Action V r).atom
        (finiteCode values allV) tag := by
  simp only [echoRAtom,GuardedLearnerRecovery.Action.atom,finiteCode,encodeMask_spec]

omit [DecidableEq P] [DecidableEq V] in
theorem readyRAtom_spec (values : List V) (allV : ∀ v, v ∈ values)
    (tag r : Nat) (mask : Mask V) (v : V) :
    readyRAtom values tag mask v =
      (GuardedLearnerRecovery.Action.readyR (asSet mask) v : GuardedLearnerRecovery.Action V r).atom
        (finiteCode values allV) tag := by
  simp only [readyRAtom,GuardedLearnerRecovery.Action.atom,finiteCode,encodeMask_spec]

/-- info: 'ModalDistribution.LowerBound.FiniteRecoveryExecutable.signsCheck_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms signsCheck_spec

end ModalDistribution.LowerBound.FiniteRecoveryExecutable
