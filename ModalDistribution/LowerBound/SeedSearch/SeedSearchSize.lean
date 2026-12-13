import ModalDistribution.LowerBound.SeedSearch.SeedOptimumSearch

/-! # Exact sizes of the finite seed search

These counts include repeated list entries. They describe the lists actually
enumerated by the executable search, without assuming that the participant,
value, learner, or quorum input lists have no duplicates. They are size bounds,
not a claim that the exhaustive search is practical.
-/

namespace ModalDistribution.LowerBound.SeedSearchSize

open BudgetDepth.Rounds (signature)
open SeedHistoryFinite

variable {A C P V : Type}

private theorem flatMap_length_const (xs : List A) (f : A → List C) (n : Nat)
    (length : ∀ a ∈ xs, (f a).length = n) :
    (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatMap_cons,List.length_append,length a (List.mem_cons_self ..),
      ih (fun b hb => length b (List.mem_cons_of_mem _ hb)),List.length_cons]
    simp only [Nat.add_mul,Nat.one_mul,Nat.add_comm]

/-- The number of lists of length at most `bound` over an alphabet with
`letters` entries, counting repetitions in the supplied alphabet. -/
def listCount (letters : Nat) : Nat → Nat
  | 0 => 1
  | bound + 1 => 1 + letters * listCount letters bound

theorem listsUpTo_length (alphabet : List A) (bound : Nat) :
    (FiniteSeedSyntax.listsUpTo alphabet bound).length = listCount alphabet.length bound := by
  induction bound with
  | zero => rfl
  | succ n ih =>
    rw [FiniteSeedSyntax.listsUpTo,List.length_cons,
      flatMap_length_const alphabet _ (listCount alphabet.length n)
        (fun _ _ => by simpa only [List.length_map] using ih)]
    simp only [listCount,Nat.add_comm]

/-- Exact recursive syntax-list size. `listBound` bounds the length of each
stored predecessor list; `depth` bounds causal depth. -/
def worldCount (participants labels listBound : Nat) : Nat → Nat
  | 0 => 0
  | depth + 1 => participants * labels * listCount (worldCount participants labels listBound depth) listBound

theorem candidates_length {E : Type} (participants : List P)
    (alphabet : List (MaybeEvent E)) (listBound depth : Nat) :
    (FiniteSeedSyntax.candidates participants alphabet listBound depth).length =
      worldCount participants.length alphabet.length listBound depth := by
  induction depth with
  | zero => rfl
  | succ n ih =>
    rw [FiniteSeedSyntax.candidates,
      flatMap_length_const participants _
        (alphabet.length * listCount (worldCount participants.length alphabet.length listBound n) listBound)]
    · simp only [worldCount,Nat.mul_assoc]
    · intro _ _
      apply flatMap_length_const
      intro _ _
      simp only [List.length_map,listsUpTo_length,ih]

theorem criticalLabels_length (values : List V) :
    (FiniteSeedLabels.criticalLabels values).length =
      1 + values.length + values.length * values.length := by
  simp only [FiniteSeedLabels.criticalLabels,List.length_append,List.length_singleton]
  rw [flatMap_length_const values _ 1 (fun _ _ => rfl),Nat.mul_one]
  rw [flatMap_length_const values _ values.length]
  intro _ _
  simpa only [Nat.mul_one] using flatMap_length_const values _ 1 (fun _ _ => rfl)

def labelCount (values auxiliary : Nat) : Nat :=
  1 + values + values * values + auxiliary

theorem alphabet_length (values : List V) (auxiliary : Nat) :
    (FiniteSeedLabels.alphabet values auxiliary).length = labelCount values.length auxiliary := by
  simp only [FiniteSeedLabels.alphabet,List.length_append,List.length_map,List.length_range,
    criticalLabels_length,labelCount]

theorem vectors_length (alphabet : List A) (count : Nat) :
    (vectors alphabet count).length = alphabet.length ^ count := by
  induction count with
  | zero => rfl
  | succ n ih =>
    rw [vectors,flatMap_length_const alphabet _ (alphabet.length ^ n)
      (fun _ _ => by simpa only [List.length_map] using ih)]
    simp only [Nat.pow_succ,Nat.mul_comm]

/-- Number of length-`targets` assignments at a fixed advertised depth.
`K = targets * participants * depth` is the finite normalization bound. -/
def assignmentCount (participants values targets depth : Nat) : Nat :=
  let K := targets * (participants * depth)
  worldCount participants (labelCount values K) (2 * K) depth ^ targets

theorem boundedAssignments_length (participants : List P) (values : List V)
    (count depth : Nat) :
    (boundedAssignments participants values count depth).length =
      assignmentCount participants.length values.length count depth := by
  simp only [boundedAssignments,vectors_length,candidates_length,alphabet_length,assignmentCount]

variable [DecidableEq P]

theorem liveLists_length (participants : List P) :
    (ExposureSeedFiniteTest.liveLists participants).length = 2 ^ participants.length := by
  simp only [ExposureSeedFiniteTest.liveLists,List.length_map,
    ExposureProfileEnvironment.profiles_length]

theorem rawTargets_length (participants : List P) (values learners : List V) :
    (SeedTargetEnumeration.raw participants values learners).length =
      learners.length * (values.length * (2 ^ participants.length * participants.length)) := by
  unfold SeedTargetEnumeration.raw
  apply flatMap_length_const
  intro _ _
  apply flatMap_length_const
  intro _ _
  rw [flatMap_length_const (ExposureSeedFiniteTest.liveLists participants) _ participants.length
    (fun _ _ => List.length_map _),liveLists_length]

/-- The target list filters the raw product of learners, payloads, participant
masks, and designated deliverers. This upper bound includes every quorum
superset as required by the original target definition. -/
theorem targets_length_le (participants : List P) (values learners : List V)
    (bases : V → List (List P)) :
    (SeedTargetEnumeration.enumerate participants values learners bases).length ≤
      learners.length * (values.length * (2 ^ participants.length * participants.length)) := by
  rw [← rawTargets_length participants values learners]
  exact List.length_filter_le _ _

theorem assignments_length (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (depth : Nat) :
    (SeedOptimumSearch.assignments participants values learners bases depth).length =
      assignmentCount participants.length values.length
        (SeedTargetEnumeration.enumerate participants values learners bases).length depth := by
  exact boundedAssignments_length ..

/-- The full ledger before any early success: one entry for each assignment
at each cap from zero through `bound`. The actual first-success search can
stop before traversing this ledger. -/
def searchLedger (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (bound : Nat) : List (Nat × List (W P V)) :=
  (List.range (bound + 1)).flatMap fun cap =>
    (SeedOptimumSearch.assignments participants values learners bases cap).map (cap,·)

def assignmentBudget (participants values targets bound : Nat) : Nat :=
  ((List.range (bound + 1)).map (assignmentCount participants values targets)).sum

theorem searchLedger_length (participants : List P) (values learners : List V)
    (bases : V → List (List P)) (bound : Nat) :
    (searchLedger participants values learners bases bound).length =
      assignmentBudget participants.length values.length
        (SeedTargetEnumeration.enumerate participants values learners bases).length bound := by
  simp only [searchLedger,assignmentBudget,List.length_flatMap,List.length_map,assignments_length]

variable [DecidableEq V]

local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

/-- Number of finite reference histories used by the Happy checks. -/
theorem happyBases_length (F : H P V) (participants : List P) (values : List V) :
    (ExposureSeedFiniteTest.happyBases F participants values).length =
      2 ^ F.val.toList.length +
        2 ^ F.val.toList.length *
          (2 ^ F.val.toList.length * (participants.length * values.length)) := by
  rw [ExposureSeedFiniteTest.happyBases,List.length_append,ExposureSeedFiniteTest.cuts_length]
  congr 1
  rw [flatMap_length_const (ExposureSeedFiniteTest.cuts F) _
    (2 ^ F.val.toList.length * (participants.length * values.length)),
    ExposureSeedFiniteTest.cuts_length]
  intro _ _
  rw [flatMap_length_const (ExposureSeedFiniteTest.cuts F) _
    (participants.length * values.length),ExposureSeedFiniteTest.cuts_length]
  intro _ _
  exact flatMap_length_const participants _ values.length (fun _ _ => List.length_map _)

end ModalDistribution.LowerBound.SeedSearchSize
