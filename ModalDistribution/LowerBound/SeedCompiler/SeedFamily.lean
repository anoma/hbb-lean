import ModalDistribution.LowerBound.SeedSearch.SeedHistoryFinite

/-! # Hereditary families of exact seed tuples

A family may have infinitely many members, while every tuple has its own
finite hereditary causal past. A uniform depth bound is stated separately.
Finite histories and arbitrary indexed unions of histories give families.
-/

namespace ModalDistribution.LowerBound

open BudgetDepth.Rounds (signature)
open scoped PreHistory

structure SeedFamily (P V : Type) where
  member : World P (signature V).EventType → Prop
  hereditary : ∀ w, member w → isHereditarilyTransitive w.time
  closed : ∀ w, member w → ∀ t ∈ w.time, member t

namespace SeedFamily

variable {P V : Type}

abbrev Hist (P V : Type) := History P (signature V).EventType
abbrev W (P V : Type) := World P (signature V).EventType

def ofHistory (H : Hist P V) : SeedFamily P V where
  member := fun w => w ∈ H.val
  hereditary := fun _ member => H.time_hered member
  closed := fun _ member => H.time_subset member

def ofHistories {I : Type} (histories : I → Hist P V) : SeedFamily P V where
  member := fun w => ∃ i, w ∈ (histories i).val
  hereditary := fun _ ⟨i,member⟩ => (histories i).time_hered member
  closed := fun _ ⟨i,member⟩ t before => ⟨i,(histories i).time_subset member t before⟩

def Bounded (family : SeedFamily P V) (cap : Nat) : Prop :=
  ∀ w, family.member w → worldDepth w ≤ cap

def cone (family : SeedFamily P V) (d : W P V) (member : family.member d) : Hist P V :=
  SeedHistoryFinite.coneHistory d (family.hereditary d member)

theorem cone_val (family : SeedFamily P V) (d : W P V) (member : family.member d) :
    (family.cone d member).val = LowerBound.cone d := SeedHistoryFinite.coneHistory_val ..

theorem mem_cone (family : SeedFamily P V) {d : W P V} {member : family.member d} (w : W P V) :
    w ∈ (family.cone d member).val ↔ w = d ∨ w ≪ d := by
  rw [cone_val]
  exact LowerBound.mem_cone

theorem root_mem (family : SeedFamily P V) {d : W P V} (member : family.member d) :
    d ∈ (family.cone d member).val := (family.mem_cone d).mpr (Or.inl rfl)

theorem cone_members (family : SeedFamily P V) {d : W P V} {member : family.member d}
    {w : W P V} (inside : w ∈ (family.cone d member).val) : family.member w := by
  rcases (family.mem_cone w).mp inside with rfl | before
  · exact member
  · exact family.closed d member w before

theorem cone_eq (family : SeedFamily P V) {d : W P V} (member : family.member d)
    (H : Hist P V) (present : d ∈ H.val) : family.cone d member = coneHist H d present := by
  apply History.ext
  exact cone_val ..

theorem ofHistories_bounded {I : Type} (histories : I → Hist P V) (cap : Nat)
    (bound : ∀ i, ∀ w ∈ (histories i).val, worldDepth w ≤ cap) :
    Bounded (ofHistories histories) cap := by
  rintro w ⟨i,member⟩
  exact bound i w member

theorem finite_slice_bounded (family : SeedFamily P V) {cap : Nat}
    (bound : family.Bounded cap) (H : Hist P V) (within : ∀ w ∈ H.val, family.member w) :
    ∀ w ∈ H.val, worldDepth w ≤ cap := fun w member => bound w (within w member)

/-- info: 'ModalDistribution.LowerBound.SeedFamily.cone_members' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms cone_members

end SeedFamily
end ModalDistribution.LowerBound
