import ModalDistribution.LowerBound.PayloadCutoff.FiniteUnaryCopies

/-! # Countably many pair-compatible unary seed copies

The ambient value type need not be finite. An injective sequence of payloads
has one coherent sequence of copies: choosing a new copy preserves every
previously chosen copy literally. This is a mathematical family-existence
theorem, not an executable compiler or a computable-guard theorem.
-/

namespace ModalDistribution.LowerBound.CountableUnaryCopies

private def PrefixSpec {A V : Type} (value : A → V) (payload : Nat → V)
    (compatible : A → A → Prop) (n : Nat) (xs : List A) : Prop :=
  (∀ x ∈ xs, ∃ i < n, value x = payload i) ∧
  (∀ i < n, ∃ x ∈ xs, value x = payload i) ∧
  ∀ x ∈ xs, ∀ y ∈ xs, value x ≠ value y → compatible x y

private noncomputable def nextPrefix {A V : Type} (value : A → V) (payload : Nat → V)
    (compatible : A → A → Prop)
    (symmetric : ∀ x y, compatible x y → compatible y x)
    (fresh : ∀ (xs : List A) (n : Nat), (∀ x ∈ xs, ∃ i < n, value x = payload i) →
      ∃ x, value x = payload n ∧ ∀ y ∈ xs, compatible y x)
    (n : Nat) (old : {xs : List A // PrefixSpec value payload compatible n xs}) :
    {xs : List A // PrefixSpec value payload compatible (n+1) xs} := by
  classical
  let witness := fresh old.val n old.property.1
  let x := Classical.choose witness
  have property := Classical.choose_spec witness
  refine ⟨x :: old.val,?_,?_,?_⟩
  · intro y member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨n,Nat.lt_succ_self n,property.1⟩
    · obtain ⟨i,less,equal⟩ := old.property.1 y member
      exact ⟨i,Nat.lt_trans less (Nat.lt_succ_self n),equal⟩
  · intro i less
    by_cases equal : i = n
    · subst i
      exact ⟨x,List.mem_cons_self ..,property.1⟩
    · obtain ⟨y,member,same⟩ := old.property.2.1 i (by omega)
      exact ⟨y,List.mem_cons_of_mem _ member,same⟩
  · intro y memberY z memberZ different
    rcases List.mem_cons.mp memberY with rfl | oldY
    · rcases List.mem_cons.mp memberZ with rfl | oldZ
      · exact (different rfl).elim
      · exact symmetric z x (property.2 z oldZ)
    · rcases List.mem_cons.mp memberZ with rfl | oldZ
      · exact property.2 y oldY
      · exact old.property.2.2 y oldY z oldZ different

private theorem nextPrefix_keeps {A V : Type} (value : A → V) (payload : Nat → V)
    (compatible : A → A → Prop)
    (symmetric : ∀ x y, compatible x y → compatible y x)
    (fresh : ∀ (xs : List A) (n : Nat), (∀ x ∈ xs, ∃ i < n, value x = payload i) →
      ∃ x, value x = payload n ∧ ∀ y ∈ xs, compatible y x)
    (n : Nat) (old : {xs : List A // PrefixSpec value payload compatible n xs})
    {x : A} (member : x ∈ old.val) :
    x ∈ (nextPrefix value payload compatible symmetric fresh n old).val :=
  List.mem_cons_of_mem _ member

/-- Finite extension by a literally fresh indexed value gives one coherent
countable family. The proof never chooses each finite prefix independently. -/
theorem countable_family {A V : Type} (value : A → V) (payload : Nat → V)
    (injective : Function.Injective payload) (compatible : A → A → Prop)
    (symmetric : ∀ x y, compatible x y → compatible y x)
    (fresh : ∀ (xs : List A) (n : Nat), (∀ x ∈ xs, ∃ i < n, value x = payload i) →
      ∃ x, value x = payload n ∧ ∀ y ∈ xs, compatible y x) :
    ∃ copies : Nat → A, (∀ n, value (copies n) = payload n) ∧
      ∀ i j, i ≠ j → compatible (copies i) (copies j) := by
  classical
  let initial : {xs : List A // PrefixSpec value payload compatible 0 xs} := by
    refine ⟨[],?_,?_,?_⟩
    · intro x member; cases member
    · intro i less; omega
    · intro x member; cases member
  let prefixes : (n : Nat) → {xs : List A // PrefixSpec value payload compatible n xs} :=
    Nat.rec initial (fun n old => nextPrefix value payload compatible symmetric fresh n old)
  have keeps (n : Nat) {x : A} (member : x ∈ (prefixes n).val) :
      x ∈ (prefixes (n+1)).val :=
    nextPrefix_keeps value payload compatible symmetric fresh n (prefixes n) member
  have monotone (m n : Nat) (less : m ≤ n) {x : A} (member : x ∈ (prefixes m).val) :
      x ∈ (prefixes n).val := by
    induction n with
    | zero =>
      have equal : m = 0 := by omega
      exact equal ▸ member
    | succ n ih =>
      by_cases equal : m = n+1
      · exact equal ▸ member
      · exact keeps n (ih (by omega))
  have present (n : Nat) : ∃ x ∈ (prefixes (n+1)).val, value x = payload n :=
    (prefixes (n+1)).property.2.1 n (Nat.lt_succ_self n)
  let copies : Nat → A := fun n => Classical.choose (present n)
  have copied (n : Nat) : copies n ∈ (prefixes (n+1)).val ∧ value (copies n) = payload n :=
    Classical.choose_spec (present n)
  refine ⟨copies,fun n => (copied n).2,?_⟩
  intro i j different
  let k := i+j+1
  have left : copies i ∈ (prefixes k).val := monotone (i+1) k (by omega) (copied i).1
  have right : copies j ∈ (prefixes k).val := monotone (j+1) k (by omega) (copied j).1
  apply (prefixes k).property.2.2 (copies i) left (copies j) right
  intro equal
  exact different (injective ((copied i).2.symm.trans (equal.trans (copied j).2)))

open BudgetDepth.Rounds (signature)
open FiniteUnaryDiagram FiniteUnaryCopies

variable {P V : Type} [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (W P V) := ExposureSeedFiniteTest.Executable.worldDecidableEq
local instance : DecidableEq (Label V) := labelDecidableEq
local instance : DecidableEq (PreHistory P (signature V).EventType) := predecessorDecidableEq

/-- The finite fresh-copy theorem extends to an injective countable payload
sequence, without a list covering the ambient value type. -/
theorem unary_family (participants : List P) (allP : ∀ p, p ∈ participants)
    (learners : List V) (source target : H P V) (sourceRoots targetRoots : List (W P V))
    (bound : Nat)
    (same : encode participants learners source sourceRoots = encode participants learners target targetRoots)
    (aligned : FiniteUnarySharedCore.AlignedSlots bound source target)
    (sourceBound : (nodes source).length ≤ bound)
    (sourceValue targetValue : V) (sourceUnary : Unary source sourceValue)
    (targetUnary : Unary target targetValue) (different : sourceValue ≠ targetValue)
    (sourceSlow : OnlyProtectedSlow source learners)
    (normal : GuardedLearnerFast.Compiler.NormalizedSeed source)
    (payload : Nat → V) (injective : Function.Injective payload) :
    ∃ copies : Nat → Clone source target sourceValue,
      (∀ n, (copies n).value = payload n) ∧
      ∀ i j, i ≠ j → PairPattern (copies i) (copies j) := by
  apply countable_family Clone.value payload injective PairPattern
    (fun _ _ pattern => pattern.symm)
  intro copies n indexed
  apply fresh_clone participants allP learners source target sourceRoots targetRoots bound same aligned
    sourceBound sourceValue targetValue sourceUnary targetUnary different sourceSlow normal copies (payload n)
  intro copy member equal
  obtain ⟨i,less,old⟩ := indexed copy member
  have identical : i = n := injective (old.symm.trans equal)
  omega

/-- info: 'ModalDistribution.LowerBound.CountableUnaryCopies.unary_family' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unary_family

end ModalDistribution.LowerBound.CountableUnaryCopies
