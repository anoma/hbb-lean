import ModalDistribution.LowerBound.SyntaxTransport.FiniteSeedEncoding

/-! # Fresh predecessor-list identities relative to a fixed finite core

Selected shared raw lists remain literally fixed. Every other selected list
is mapped to a list longer than every avoided list, without changing which
tuples are members. The empty list must be fixed because it is the only list
with empty membership. The partial map extends to one global ListIso.
-/

namespace ModalDistribution.LowerBound.FiniteListFreshening

open HistoryListAutomorphism FiniteSeedEncoding

variable {A : Type}

def totalLength : List (List A) → Nat
  | [] => 0
  | xs :: rest => xs.length + totalLength rest

theorem length_le_total {xs : List A} {family : List (List A)} (member : xs ∈ family) :
    xs.length ≤ totalLength family := by
  induction family with
  | nil => cases member
  | cons ys rest ih =>
    rcases List.mem_cons.mp member with rfl | member
    · dsimp only [totalLength]
      omega
    · have bound := ih member
      change xs.length ≤ ys.length + totalLength rest
      omega

noncomputable def padded (nodes : List A) (privateLists : List (List A))
    (offset : Nat) (xs : List A) : List A :=
  match xs with
  | [] => []
  | a :: rest => base nodes (a :: rest) ++
      List.replicate (offset + index privateLists (a :: rest) - (base nodes (a :: rest)).length) a

theorem padded_mem (nodes : List A) (privateLists : List (List A)) (offset : Nat) (xs : List A)
    (covered : ∀ a ∈ xs, a ∈ nodes) (a : A) : a ∈ padded nodes privateLists offset xs ↔ a ∈ xs := by
  cases xs with
  | nil => rfl
  | cons b rest =>
    rw [padded,List.mem_append]
    constructor
    · rintro (prior | repeated)
      · exact ((base_mem nodes _ a).mp prior).2
      · obtain rfl := List.eq_of_mem_replicate repeated
        exact List.mem_cons_self
    · intro member
      exact Or.inl ((base_mem nodes _ a).mpr ⟨covered a member,member⟩)

theorem padded_length (nodes : List A) (privateLists : List (List A)) (offset : Nat)
    (large : nodes.length ≤ offset) (a : A) (rest : List A) :
    (padded nodes privateLists offset (a :: rest)).length = offset + index privateLists (a :: rest) := by
  rw [padded,List.length_append,List.length_replicate]
  have bound := base_length nodes (a :: rest)
  omega

theorem freshen (nodes : List A) (inputs fixed avoided : List (List A))
    (covered : ∀ xs ∈ inputs, ∀ a ∈ xs, a ∈ nodes) (emptyFixed : [] ∈ fixed) :
    ∃ f : ListIso A,
      (∀ xs ∈ fixed, f.equiv.toFun xs = xs) ∧
      ∀ xs ∈ inputs, xs ∉ fixed → ∀ ys ∈ avoided, ys.length < (f.equiv.toFun xs).length := by
  classical
  let privateLists := inputs.filter (fun xs => decide (xs ∉ fixed))
  let offset := nodes.length + totalLength (fixed ++ avoided) + 1
  let target : List A → List A := fun xs =>
    if xs ∈ fixed then xs else padded nodes privateLists offset xs
  have large : nodes.length ≤ offset := by dsimp [offset]; omega
  have fixedSmall {xs : List A} (member : xs ∈ fixed) : xs.length < offset := by
    have bound := length_le_total (List.mem_append.mpr (Or.inl member) : xs ∈ fixed ++ avoided)
    dsimp [offset]
    omega
  have avoidedSmall {xs : List A} (member : xs ∈ avoided) : xs.length < offset := by
    have bound := length_le_total (List.mem_append.mpr (Or.inr member) : xs ∈ fixed ++ avoided)
    dsimp [offset]
    omega
  have privateMember {xs : List A} (member : xs ∈ inputs ++ fixed) (outside : xs ∉ fixed) :
      xs ∈ privateLists := by
    exact List.mem_filter.mpr ⟨(List.mem_append.mp member).resolve_right outside,decide_eq_true outside⟩
  have privateLength {xs : List A} (outside : xs ∉ fixed) :
      (target xs).length = offset + index privateLists xs := by
    rw [show target xs = padded nodes privateLists offset xs from if_neg outside]
    cases xs with
    | nil => exact (outside emptyFixed).elim
    | cons a rest => exact padded_length nodes privateLists offset large a rest
  have same : ∀ xs ∈ inputs ++ fixed, ∀ a, a ∈ target xs ↔ a ∈ xs := by
    intro xs member a
    by_cases retained : xs ∈ fixed
    · rw [show target xs = xs from if_pos retained]
    · rw [show target xs = padded nodes privateLists offset xs from if_neg retained]
      exact padded_mem nodes privateLists offset xs
        (covered xs ((List.mem_append.mp member).resolve_right retained)) a
  have injective : ∀ xs ∈ inputs ++ fixed, ∀ ys ∈ inputs ++ fixed, target xs = target ys → xs = ys := by
    intro xs hx ys hy equal
    by_cases xfixed : xs ∈ fixed
    · by_cases yfixed : ys ∈ fixed
      · simpa only [target,if_pos xfixed,if_pos yfixed] using equal
      · have lengths := congrArg List.length equal
        rw [show target xs = xs from if_pos xfixed,privateLength yfixed] at lengths
        have small := fixedSmall xfixed
        omega
    · by_cases yfixed : ys ∈ fixed
      · have lengths := congrArg List.length equal
        rw [privateLength xfixed,show target ys = ys from if_pos yfixed] at lengths
        have small := fixedSmall yfixed
        omega
      · have lengths := congrArg List.length equal
        rw [privateLength xfixed,privateLength yfixed] at lengths
        exact index_injective privateLists (privateMember hx xfixed) (privateMember hy yfixed) (by omega)
  obtain ⟨f,agrees⟩ := extend_partial (inputs ++ fixed) target injective same
  refine ⟨f,?_,?_⟩
  · intro xs member
    rw [agrees xs (List.mem_append.mpr (Or.inr member))]
    exact if_pos member
  · intro xs member outside ys avoidedMember
    rw [agrees xs (List.mem_append.mpr (Or.inl member)),privateLength outside]
    have small := avoidedSmall avoidedMember
    omega

/-- info: 'ModalDistribution.LowerBound.FiniteListFreshening.freshen' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms freshen

end ModalDistribution.LowerBound.FiniteListFreshening
