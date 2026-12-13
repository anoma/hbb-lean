import ModalDistribution.LowerBound.FuseLowerBound.Depth

/-! # A finite bound on distinct worlds in an honest cone

The pair consisting of the author and the causal depth identifies a world
within an honest cone. Consequently a depth-`d` cone on a list of `n`
participants has at most `n * d` distinct worlds.

This bounds distinct world tuples. It does not bound list multiplicities,
event-label syntax, completion replies, or the number of local histories that
a protocol must handle. In particular it is not a synthesis decision theorem.
-/

namespace ModalDistribution.LowerBound.HonestConeFinite

open scoped PreHistory

variable {S : Signature} {P : Type}

/-- Two worlds by one sequential participant have distinct depths unless they
are literally the same world tuple. -/
theorem eq_of_author_depth {H : PreHistory P S.EventType} {p : P}
    (sequential : isSequential p H) {u v : World P S.EventType}
    (hu : u ∈ H) (hv : v ∈ H) (up : u.place = p) (vp : v.place = p)
    (depth : worldDepth u = worldDepth v) : u = v := by
  rcases sequential u v hu hv up vp with before | after | same
  · have := worldDepth_lt_of_accessible before
    omega
  · have := worldDepth_lt_of_accessible after
    omega
  · exact same

/-- Author and depth are an injective key on a fixed honest cone. -/
theorem key_injective {d u v : World P S.EventType} (honest : HonestCone d)
    (hu : u ∈ cone d) (hv : v ∈ cone d)
    (key : (u.place, worldDepth u) = (v.place, worldDepth v)) : u = v :=
  eq_of_author_depth (honest u.place) hu hv rfl (congrArg Prod.fst key).symm
    (congrArg Prod.snd key)

private theorem length_le_of_keys {A B : Type} (xs : List A) (ys : List B)
    (key : A → B) (distinct : xs.Nodup)
    (injective : ∀ a ∈ xs, ∀ b ∈ xs, key a = key b → a = b)
    (covered : ∀ a ∈ xs, key a ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have nd := List.nodup_cons.mp distinct
    have present := covered a (List.mem_cons_self ..)
    have remaining := ih (ys.erase (key a)) nd.2
      (fun b hb c hc => injective b (List.mem_cons_of_mem _ hb)
        c (List.mem_cons_of_mem _ hc))
      (fun b hb => (List.mem_erase_of_ne (show key b ≠ key a from fun eq =>
        nd.1 ((injective b (List.mem_cons_of_mem _ hb) a
          (List.mem_cons_self ..) eq) ▸ hb))).mpr
        (covered b (List.mem_cons_of_mem _ hb)))
    have count := List.length_erase_of_mem present
    have nonempty : 0 < ys.length := List.length_pos_of_mem present
    simp only [List.length_cons] at ⊢
    omega

def keys (participants : List P) (depth : Nat) : List (P × Nat) :=
  participants.flatMap fun p => (List.range depth).map fun k => (p, k + 1)

theorem keys_length (participants : List P) (depth : Nat) :
    (keys participants depth).length = participants.length * depth := by
  induction participants with
  | nil => simp [keys]
  | cons p ps ih =>
    simp only [keys, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range, List.length_cons] at ih ⊢
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem key_mem {participants : List P} {depth : Nat} {p : P} {k : Nat}
    (hp : p ∈ participants) (positive : 1 ≤ k) (bound : k ≤ depth) :
    (p, k) ∈ keys participants depth := by
  apply List.mem_flatMap.mpr
  refine ⟨p, hp, List.mem_map.mpr ⟨k - 1, List.mem_range.mpr (by omega), ?_⟩⟩
  congr 1
  omega

/-- Every duplicate-free list of worlds from an honest cone satisfies the
explicit author-times-depth bound. The participant list need not be nodup. -/
theorem distinct_worlds_bound (participants : List P)
    (allP : ∀ p, p ∈ participants) {d : World P S.EventType}
    (honest : HonestCone d) (worlds : List (World P S.EventType))
    (distinct : worlds.Nodup) (within : ∀ w ∈ worlds, w ∈ cone d) :
    worlds.length ≤ participants.length * worldDepth d := by
  have bound (w : World P S.EventType) (hw : w ∈ worlds) :
      worldDepth w ≤ worldDepth d := by
    rcases mem_cone.mp (within w hw) with rfl | before
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (worldDepth_lt_of_accessible before)
  have count := length_le_of_keys worlds (keys participants (worldDepth d))
    (fun w => (w.place, worldDepth w)) distinct
    (fun u hu v hv => key_injective honest (within u hu) (within v hv))
    (fun w hw => key_mem (allP w.place) (worldDepth_pos w) (bound w hw))
  rwa [keys_length] at count

theorem distinct_worlds_bound_of_cap (participants : List P)
    (allP : ∀ p, p ∈ participants) {d : World P S.EventType} {cap : Nat}
    (honest : HonestCone d) (depth : worldDepth d ≤ cap)
    (worlds : List (World P S.EventType)) (distinct : worlds.Nodup)
    (within : ∀ w ∈ worlds, w ∈ cone d) :
    worlds.length ≤ participants.length * cap :=
  Nat.le_trans (distinct_worlds_bound participants allP honest worlds distinct within)
    (Nat.mul_le_mul_left participants.length depth)

end ModalDistribution.LowerBound.HonestConeFinite
