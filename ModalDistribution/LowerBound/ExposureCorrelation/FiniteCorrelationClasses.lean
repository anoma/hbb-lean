import ModalDistribution.LowerBound.ExposureCorrelation.ZeroBudgetExposureRows

/-! # Executable codes for finite partial equivalence classes

The code of an active row is the first index of a related value in the
supplied finite list. An empty row has code `none`. Duplicate values in the
input list do not affect the correctness statements.
-/

namespace ModalDistribution.LowerBound.FiniteCorrelationClasses

variable {V : Type}

def key (related : V → V → Bool) : List V → V → Option Nat
  | [], _ => none
  | b :: values, a => if related a b then some 0 else (key related values a).map Nat.succ

def representative (values : List V) (defaultValue : V) : Nat → V
  | 0 => match values with | [] => defaultValue | a :: _ => a
  | n + 1 => match values with | [] => defaultValue | _ :: rest => representative rest defaultValue n

def classes (related : V → V → Bool) (values learners : List V) : List Nat :=
  learners.filterMap (key related values)

def Related (related : V → V → Bool) (a b : V) : Prop := related a b = true

theorem key_some (related : V → V → Bool) (values : List V) (defaultValue : V)
    {a : V} {c : Nat} (coded : key related values a = some c) :
    c < values.length ∧ Related related a (representative values defaultValue c) := by
  induction values generalizing c with
  | nil => cases coded
  | cons b rest ih =>
    cases edge : related a b with
    | true =>
      have zero : c = 0 := by simpa only [key,edge,↓reduceIte,Option.some.injEq] using coded.symm
      subst c
      exact ⟨by simp,edge⟩
    | false =>
      simp only [key,edge,Bool.false_eq_true,↓reduceIte] at coded
      cases old : key related rest a with
      | none => rw [old] at coded; cases coded
      | some d =>
        have successor : c = d + 1 := by simpa only [old,Option.map_some,Option.some.injEq] using coded.symm
        subst c
        obtain ⟨bound,member⟩ := ih old
        exact ⟨by simpa only [List.length_cons] using Nat.succ_lt_succ bound,member⟩

theorem key_none_iff (related : V → V → Bool) (values : List V) (a : V) :
    key related values a = none ↔ ∀ b ∈ values, ¬ Related related a b := by
  induction values with
  | nil => simp [key]
  | cons b rest ih =>
    cases edge : related a b <;>
      simp only [key,edge,Bool.false_eq_true,↓reduceIte,Option.map_eq_none_iff,
        ih,List.forall_mem_cons,Related,not_true_eq_false,not_false_eq_true,
        true_and,false_and,reduceCtorEq]

theorem key_eq_of_row (related : V → V → Bool) (values : List V) {a b : V}
    (same : ∀ c, Related related a c ↔ Related related b c) :
    key related values a = key related values b := by
  induction values with
  | nil => rfl
  | cons c rest ih =>
    have equal : related a c = related b c := by
      have iff := same c
      cases left : related a c <;> cases right : related b c <;>
        simp only [Related,left,right] at iff ⊢ <;> simp_all
    simp only [key,equal,ih]

variable (related : V → V → Bool)
variable (symmetric : ∀ {a b}, Related related a b → Related related b a)
variable (transitive : ∀ {a b c}, Related related a b → Related related b c → Related related a c)

include symmetric transitive in
theorem key_eq_of_related (values : List V) {a b : V} (edge : Related related a b) :
    key related values a = key related values b := by
  apply key_eq_of_row
  intro c
  exact ⟨fun left => transitive (symmetric edge) left,fun right => transitive edge right⟩

theorem key_active (values : List V) (allV : ∀ v, v ∈ values) {a : V}
    (active : Related related a a) : ∃ c, key related values a = some c := by
  cases code : key related values a with
  | none => exact ((key_none_iff related values a).mp code a (allV a) active).elim
  | some c => exact ⟨c,rfl⟩

include symmetric transitive in
theorem related_iff_keys (values : List V) (allV : ∀ v, v ∈ values) (defaultValue : V)
    (a b : V) :
    Related related a b ↔ ∃ c, key related values a = some c ∧ key related values b = some c := by
  constructor
  · intro edge
    obtain ⟨c,code⟩ := key_active related values allV (transitive edge (symmetric edge))
    exact ⟨c,code,(key_eq_of_related related symmetric transitive values edge).symm.trans code⟩
  · rintro ⟨c,left,right⟩
    have first := (key_some related values defaultValue left).2
    have second := (key_some related values defaultValue right).2
    exact transitive first (symmetric second)

include symmetric transitive in
theorem representative_key (values : List V) (defaultValue : V) {a : V} {c : Nat}
    (code : key related values a = some c) :
    key related values (representative values defaultValue c) = some c :=
  (key_eq_of_related related symmetric transitive values
    (key_some related values defaultValue code).2).symm.trans code

theorem mem_classes (values learners : List V) (c : Nat) :
    c ∈ classes related values learners ↔ ∃ a ∈ learners, key related values a = some c := by
  simp only [classes,List.mem_filterMap]

theorem cover (values learners : List V) {a : V} {c : Nat}
    (member : a ∈ learners) (code : key related values a = some c) :
    c ∈ classes related values learners :=
  (mem_classes related values learners c).mpr ⟨a,member,code⟩

theorem all_cover (values : List V) (allV : ∀ v, v ∈ values) {a : V} {c : Nat}
    (code : key related values a = some c) : c ∈ classes related values values :=
  cover related values values (allV a) code

include symmetric transitive in
theorem classes_representative_key (values learners : List V) (defaultValue : V)
    {c : Nat} (member : c ∈ classes related values learners) :
    key related values (representative values defaultValue c) = some c := by
  obtain ⟨a,_,code⟩ := (mem_classes related values learners c).mp member
  exact representative_key related symmetric transitive values defaultValue code

theorem classes_length_le (values learners : List V) :
    (classes related values learners).length ≤ learners.length :=
  List.length_filterMap_le _ _

end ModalDistribution.LowerBound.FiniteCorrelationClasses
