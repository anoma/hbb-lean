import ModalDistribution.Core.Set

/-!
# Finite enumeration and coding of correlation rows

A finite list covering the learner type suffices for both constructions.
Repeated learner identifiers are harmless.
-/

namespace ModalDistribution.LowerBound.HBB4.FrozenRecovery.FiniteTags

variable {V : Type}

noncomputable def encode : List V → Set V → Nat
  | [], _ => 0
  | v :: vs, C => by
    classical
    exact if v ∈ C then 2 * encode vs C + 1 else 2 * encode vs C

private theorem same_on (vs : List V) {A B : Set V} (eq : encode vs A = encode vs B)
    {v : V} (hv : v ∈ vs) : v ∈ A ↔ v ∈ B := by
  classical
  induction vs with
  | nil => simp at hv
  | cons q qs ih =>
    by_cases ha : q ∈ A <;> by_cases hb : q ∈ B <;> simp [encode,ha,hb] at eq
    all_goals try omega
    all_goals
      rcases List.mem_cons.mp hv with rfl | hmem
      · simp [ha,hb]
      · exact ih (by omega) hmem

theorem encode_injective (vs : List V) (all : ∀ v, v ∈ vs) {A B : Set V}
    (eq : encode vs A = encode vs B) : A = B := by
  funext v
  exact propext (same_on vs eq (all v))

def tags : List V → List (Set V)
  | [] => [∅]
  | q :: qs => List.append (α := Set V) (tags qs) <| (tags qs).map (β := Set V) (fun C => (fun v => v = q ∨ C v : Set V))

private theorem covers_subset (vs : List V) (C : Set V) (sub : ∀ v ∈ C, v ∈ vs) :
    C ∈ tags vs := by
  classical
  induction vs generalizing C with
  | nil =>
    have eq : C = ∅ := by
      funext v
      exact propext ⟨fun h => List.not_mem_nil (sub v h), False.elim⟩
    simp [eq,tags]
  | cons q qs ih =>
    change C ∈ List.append (α := Set V) (tags qs) ((tags qs).map (β := Set V) (fun D => (fun v => v = q ∨ D v : Set V)))
    apply List.mem_append.mpr
    by_cases hq : q ∈ C
    · right
      let D : Set V := fun v => v ≠ q ∧ v ∈ C
      have hd : D ∈ tags qs := ih D (fun v hv => (List.mem_cons.mp (sub v hv.2)).resolve_left hv.1)
      apply List.mem_map.mpr
      refine ⟨D,hd,?_⟩
      funext v
      apply propext
      change (v = q ∨ (v ≠ q ∧ v ∈ C)) ↔ v ∈ C
      by_cases hv : v = q
      · subst v
        simp [hq]
      · simp [hv]
    · left
      apply ih C
      intro v hv
      rcases List.mem_cons.mp (sub v hv) with rfl | h
      · exact (hq hv).elim
      · exact h

theorem mem_tags (vs : List V) (all : ∀ v, v ∈ vs) (C : Set V) : C ∈ tags vs :=
  covers_subset vs C (fun v _ => all v)

end ModalDistribution.LowerBound.HBB4.FrozenRecovery.FiniteTags
