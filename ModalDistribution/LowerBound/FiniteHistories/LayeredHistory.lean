import ModalDistribution.LowerBound.FuseLowerBound.Histories

/-! # Parallel-layer histories with exact causal heights -/
namespace ModalDistribution.LowerBound.Layers
open scoped PreHistory
variable {P E : Type} (actors : Nat → List P) (label : Nat → MaybeEvent E)
def entries : Nat → List (World P E)
  | 0 => []
  | k + 1 => (actors k).map (fun p => (p, label k, .mk (entries k))) ++ entries k

def time (k : Nat) : PreHistory P E := .mk (entries actors label k)

def event (k : Nat) (p : P) : World P E :=
  (p, label k, time actors label k)

theorem mem_time (t : World P E) (n : Nat) :
    t ∈ time actors label n ↔ ∃ k, k < n ∧ ∃ p ∈ actors k, t = event actors label k p := by
  induction n with
  | zero =>
    constructor
    · intro ht; cases ht
    · rintro ⟨k, hk, _⟩; omega
  | succ n ih =>
    have hs : t ∈ time actors label (n + 1) ↔
        (∃ p ∈ actors n, t = event actors label n p) ∨ t ∈ time actors label n := by
      change t ∈ (actors n).map (fun p => (p, label n, .mk (entries actors label n))) ++
        entries actors label n ↔ _
      rw [List.mem_append]
      constructor
      · rintro (ht | ht)
        · obtain ⟨p, hp, he⟩ := List.mem_map.mp ht
          exact Or.inl ⟨p, hp, he.symm⟩
        · exact Or.inr ht
      · rintro (⟨p, hp, he⟩ | ht)
        · exact Or.inl (List.mem_map.mpr ⟨p, hp, he.symm⟩)
        · exact Or.inr ht
    rw [hs, ih]
    constructor
    · rintro (⟨p, hp, he⟩ | ⟨k, hk, p, hp, he⟩)
      · exact ⟨n, by omega, p, hp, he⟩
      · exact ⟨k, by omega, p, hp, he⟩
    · rintro ⟨k, hk, p, hp, he⟩
      by_cases hn : k = n
      · subst k; exact Or.inl ⟨p, hp, he⟩
      · exact Or.inr ⟨k, by omega, p, hp, he⟩

theorem event_mem {k n : Nat} {p : P} (hk : k < n) (hp : p ∈ actors k) :
    event actors label k p ∈ time actors label n := (mem_time actors label _ n).mpr ⟨k, hk, p, hp, rfl⟩

theorem time_subset {k n : Nat} (h : k ≤ n) : time actors label k ⊆ time actors label n := by
  intro t ht
  obtain ⟨j, hj, p, hp, rfl⟩ := (mem_time actors label t k).mp ht
  exact event_mem actors label (by omega) hp

theorem hered (n : Nat) : isHereditarilyTransitive (time actors label n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [isHereditarilyTransitive_unfold]
    constructor
    · rintro h ⟨p, e, ht⟩
      obtain ⟨k, hk, q, _, he⟩ := (mem_time actors label (p, e, h) n).mp ht
      have hh : h = time actors label k := congrArg World.time he
      rw [hh]
      exact time_subset actors label (by omega)
    · rintro h ⟨p, e, ht⟩
      obtain ⟨k, hk, q, _, he⟩ := (mem_time actors label (p, e, h) n).mp ht
      have hh : h = time actors label k := congrArg World.time he
      rw [hh]
      exact ih k hk

theorem sequential (n : Nat) (p : P) :
    isSequential (Event := E) p (time actors label n) := by
  intro t u ht hu htp hup
  obtain ⟨i, _, q, hq, rfl⟩ := (mem_time actors label t n).mp ht
  obtain ⟨j, _, r, hr, rfl⟩ := (mem_time actors label u n).mp hu
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact Or.inl (event_mem actors label hij hq)
  · subst j
    have hqr : q = r := htp.trans hup.symm
    subst r
    exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (event_mem actors label hij hr))

theorem height_time (hne : ∀ k, ∃ p, p ∈ actors k) (n : Nat) : PreHistory.height (time actors label n) = n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply Nat.le_antisymm
    · apply PreHistory.height_mk_le
      intro t ht
      obtain ⟨k, hk, p, _, rfl⟩ := (mem_time actors label t n).mp ht
      change PreHistory.height (time actors label k) ≤ n
      rw [ih k hk]
      omega
    · cases n with
      | zero => exact Nat.le_refl _
      | succ k =>
        obtain ⟨p, hp⟩ := hne k
        have hh := PreHistory.height_lt_of_happensBefore
          (show time actors label k ≺− time actors label (k + 1) from
            ⟨p, label k, event_mem actors label (Nat.lt_succ_self k) hp⟩)
        rw [ih k (Nat.lt_succ_self k)] at hh
        omega

end ModalDistribution.LowerBound.Layers
