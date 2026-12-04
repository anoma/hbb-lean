import ModalDistribution.LowerBound.SyntaxTransport.HistoryRelabel

/-! # Hereditary automorphisms of predecessor lists

A permutation of raw lists that preserves membership induces a bijection of
hereditary histories. Forward mapping permutes each original predecessor list
before mapping its worlds; backward mapping reverses this order. No world is
identified with a distinct world, and event labels and authors are fixed.
-/

namespace ModalDistribution.LowerBound.HistoryListAutomorphism

open scoped PreHistory

universe u v
variable {P : Type u} {E : Type v}

structure ListIso (A : Type _) where
  equiv : List A ≃ List A
  mem : ∀ (a : A) (xs : List A), a ∈ equiv.toFun xs ↔ a ∈ xs

namespace ListIso

theorem inv_mem {A : Type _} (f : ListIso A) (a : A) (xs : List A) :
    a ∈ f.equiv.invFun xs ↔ a ∈ xs := by
  have h := f.mem a (f.equiv.invFun xs)
  rw [f.equiv.right_inv] at h
  exact h.symm

end ListIso

variable (f : ListIso (World P E))

def forward : PreHistory P E → PreHistory P E
  | .mk xs => .mk ((f.equiv.toFun xs).map fun t => (t.1,t.2.1,forward t.2.2))
termination_by h => PreHistory.height h
decreasing_by
  apply PreHistory.height_lt_of_happensBefore
  exact ⟨_,_,(f.mem _ _).mp (by assumption)⟩

def backward : PreHistory P E → PreHistory P E
  | .mk xs => .mk (f.equiv.invFun (xs.map fun t => (t.1,t.2.1,backward t.2.2)))
termination_by h => PreHistory.height h
decreasing_by
  apply PreHistory.height_lt_of_happensBefore
  exact ⟨_,_,by assumption⟩

def world (w : World P E) : World P E := (w.place,w.event,forward f w.time)
def unworld (w : World P E) : World P E := (w.place,w.event,backward f w.time)

theorem forward_backward (h : PreHistory P E) : forward f (backward f h) = h := by
  apply PreHistory.happensBefore_wellFounded.induction h
  intro h ih
  cases h with
  | mk xs =>
    rw [backward,forward,f.equiv.right_inv _]
    simp only [List.map_map,Function.comp_def]
    congr 1
    calc
      _ = xs.map id := by
        apply List.map_congr_left
        intro t ht
        exact congrArg (fun k => (t.1,t.2.1,k)) (ih t.2.2 ⟨t.1,t.2.1,ht⟩)
      _ = xs := List.map_id xs

theorem backward_forward (h : PreHistory P E) : backward f (forward f h) = h := by
  apply PreHistory.happensBefore_wellFounded.induction h
  intro h ih
  cases h with
  | mk xs =>
    simp only [forward,backward,List.map_map,Function.comp_def]
    have equal : (f.equiv.toFun xs).map
        (fun t => (t.1,t.2.1,backward f (forward f t.2.2))) = f.equiv.toFun xs := by
      calc
        _ = (f.equiv.toFun xs).map id := by
          apply List.map_congr_left
          intro t ht
          exact congrArg (fun k => (t.1,t.2.1,k))
            (ih t.2.2 ⟨t.1,t.2.1,(f.mem t xs).mp ht⟩)
        _ = f.equiv.toFun xs := List.map_id _
    rw [equal,f.equiv.left_inv _]

theorem world_unworld (w : World P E) : world f (unworld f w) = w := by
  rcases w with ⟨p,e,h⟩
  exact congrArg (fun k => (p,e,k)) (forward_backward f h)

theorem unworld_world (w : World P E) : unworld f (world f w) = w := by
  rcases w with ⟨p,e,h⟩
  exact congrArg (fun k => (p,e,k)) (backward_forward f h)

theorem forward_injective : Function.Injective (forward f) := by
  intro h k eq
  exact (backward_forward f h).symm.trans
    ((congrArg (backward f) eq).trans (backward_forward f k))

theorem backward_injective : Function.Injective (backward f) := by
  intro h k eq
  exact (forward_backward f h).symm.trans
    ((congrArg (forward f) eq).trans (forward_backward f k))

theorem world_injective : Function.Injective (world f) := by
  intro h k eq
  exact (unworld_world f h).symm.trans
    ((congrArg (unworld f) eq).trans (unworld_world f k))

theorem unworld_injective : Function.Injective (unworld f) := by
  intro h k eq
  exact (world_unworld f h).symm.trans
    ((congrArg (world f) eq).trans (world_unworld f k))

theorem mem_iff (h : PreHistory P E) (u : World P E) :
    u ∈ forward f h ↔ ∃ t ∈ h, u = world f t := by
  cases h with
  | mk xs =>
    rw [forward]
    change u ∈ (f.equiv.toFun xs).map (world f) ↔ ∃ t ∈ xs, u = world f t
    rw [List.mem_map]
    exact ⟨fun ⟨t,ht,eq⟩ => ⟨t,(f.mem t xs).mp ht,eq.symm⟩,
      fun ⟨t,ht,eq⟩ => ⟨t,(f.mem t xs).mpr ht,eq.symm⟩⟩

theorem mem_map {h : PreHistory P E} {t : World P E} (ht : t ∈ h) :
    world f t ∈ forward f h := (mem_iff f h _).mpr ⟨t,ht,rfl⟩

theorem mem_world_iff (h : PreHistory P E) (t : World P E) :
    world f t ∈ forward f h ↔ t ∈ h := by
  constructor
  · intro ht
    obtain ⟨u,hu,eq⟩ := (mem_iff f h _).mp ht
    exact world_injective f eq ▸ hu
  · exact mem_map f

theorem mem_backward_iff (h : PreHistory P E) (u : World P E) :
    u ∈ backward f h ↔ ∃ t ∈ h, u = unworld f t := by
  constructor
  · intro hu
    have mapped := mem_map f hu
    rw [forward_backward] at mapped
    exact ⟨world f u,mapped,(unworld_world f u).symm⟩
  · rintro ⟨t,ht,rfl⟩
    apply (mem_world_iff f _ _).mp
    rwa [world_unworld,forward_backward]

theorem accessible_iff (s t : World P E) : world f s ≪ world f t ↔ s ≪ t :=
  mem_world_iff f t.time s

theorem possible_forward {h k : PreHistory P E} (hp : h ⪯ k) :
    forward f h ⪯ forward f k := by
  rcases hp with ⟨p,e,ht⟩ | rfl
  · exact Or.inl ⟨p,e,mem_map f ht⟩
  · exact PreHistory.happensBeforeEq_refl _

theorem possible_image (h : PreHistory P E) {k : PreHistory P E}
    (hk : k ⪯ forward f h) : ∃ l, l ⪯ h ∧ k = forward f l := by
  rcases hk with ⟨p,e,ht⟩ | eq
  · obtain ⟨t,ht,eq⟩ := (mem_iff f h (p,e,k)).mp ht
    exact ⟨t.time,Or.inl ⟨t.place,t.event,ht⟩,congrArg World.time eq⟩
  · exact ⟨h,PreHistory.happensBeforeEq_refl _,eq⟩

theorem sequential_iff (h : PreHistory P E) (p : P) :
    isSequential p (forward f h) ↔ isSequential p h := by
  constructor
  · intro seq s t hs ht sp tp
    rcases seq (world f s) (world f t) (mem_map f hs) (mem_map f ht) sp tp with
      before | after | eq
    · exact Or.inl ((accessible_iff f s t).mp before)
    · exact Or.inr (Or.inl ((accessible_iff f t s).mp after))
    · exact Or.inr (Or.inr (world_injective f eq))
  · intro seq s t hs ht sp tp
    obtain ⟨s₀,hs₀,rfl⟩ := (mem_iff f h s).mp hs
    obtain ⟨t₀,ht₀,rfl⟩ := (mem_iff f h t).mp ht
    rcases seq s₀ t₀ hs₀ ht₀ sp tp with before | after | eq
    · exact Or.inl ((accessible_iff f s₀ t₀).mpr before)
    · exact Or.inr (Or.inl ((accessible_iff f t₀ s₀).mpr after))
    · exact Or.inr (Or.inr (congrArg (world f) eq))

theorem hereditary (h : PreHistory P E) (hh : isHereditarilyTransitive h) :
    isHereditarilyTransitive (forward f h) := by
  have go : ∀ h : PreHistory P E, isHereditarilyTransitive h →
      isHereditarilyTransitive (forward f h) := by
    intro h
    apply PreHistory.happensBefore_wellFounded.induction h
    intro h ih hh
    apply (isHereditarilyTransitive_unfold _).mpr
    constructor
    · rintro k ⟨p,e,hk⟩ u hu
      obtain ⟨t,ht,eq⟩ := (mem_iff f h (p,e,k)).mp hk
      have time : k = forward f t.time := congrArg World.time eq
      rw [time] at hu
      obtain ⟨s,hs,rfl⟩ := (mem_iff f t.time u).mp hu
      exact mem_map f (hh.trans t.time ⟨t.place,t.event,ht⟩ s hs)
    · rintro k ⟨p,e,hk⟩
      obtain ⟨t,ht,eq⟩ := (mem_iff f h (p,e,k)).mp hk
      have time : k = forward f t.time := congrArg World.time eq
      rw [time]
      exact ih t.time ⟨t.place,t.event,ht⟩ (hh.desc ⟨t.place,t.event,ht⟩)
  exact go h hh

theorem hereditary_iff (h : PreHistory P E) :
    isHereditarilyTransitive (forward f h) ↔ isHereditarilyTransitive h := by
  refine ⟨?_,hereditary f h⟩
  have go : ∀ h : PreHistory P E, isHereditarilyTransitive (forward f h) →
      isHereditarilyTransitive h := by
    intro h
    apply PreHistory.happensBefore_wellFounded.induction h
    intro h ih hh
    apply (isHereditarilyTransitive_unfold _).mpr
    constructor
    · rintro k ⟨p,e,hk⟩ u hu
      exact (mem_world_iff f h u).mp
        (hh.trans (forward f k) ⟨p,e,mem_map f hk⟩ (world f u) (mem_map f hu))
    · rintro k ⟨p,e,hk⟩
      exact ih k ⟨p,e,hk⟩ (hh.desc ⟨p,e,mem_map f hk⟩)
  exact go h

theorem height (h : PreHistory P E) : PreHistory.height (forward f h) = PreHistory.height h := by
  apply PreHistory.happensBefore_wellFounded.induction h
  intro h ih
  have pos (h : PreHistory P E) : 1 ≤ PreHistory.height h := by
    cases h
    change 1 ≤ _ + 1
    omega
  cases h with
  | mk xs =>
    have le : PreHistory.height (forward f (.mk xs)) ≤ PreHistory.height (.mk xs) := by
      rw [forward]
      have bound := PreHistory.height_mk_le
        (l := (f.equiv.toFun xs).map (world f))
        (n := PreHistory.height (PreHistory.mk xs) - 1) (by
          intro u hu
          obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
          have old := (f.mem t xs).mp ht
          have eq := ih t.time ⟨t.place,t.event,old⟩
          have lt := PreHistory.height_lt_of_happensBefore
            (h₁ := t.time) (h₂ := .mk xs) ⟨t.place,t.event,old⟩
          change PreHistory.height (forward f t.time) ≤ _
          rw [eq]
          omega)
      have positive := pos (.mk xs)
      exact Nat.le_trans bound (by omega)
    apply Nat.le_antisymm le
    have bound := PreHistory.height_mk_le (l := xs)
      (n := PreHistory.height (forward f (.mk xs)) - 1) (by
        intro t ht
        have eq := ih t.time ⟨t.place,t.event,ht⟩
        have lt := PreHistory.height_lt_of_happensBefore
          (History.happensBefore_of_mem (mem_map f (h := .mk xs) ht))
        change PreHistory.height (forward f t.time) < PreHistory.height (forward f (.mk xs)) at lt
        rw [eq] at lt
        change PreHistory.height t.time ≤ _
        omega)
    have positive := pos (forward f (.mk xs))
    omega

def map (H : History P E) : History P E := ⟨forward f H.val,hereditary f H.val H.hered⟩

def unmap (H : History P E) : History P E := ⟨backward f H.val,by
  apply (hereditary_iff f _).mp
  rw [forward_backward]
  exact H.hered⟩

theorem map_unmap (H : History P E) : map f (unmap f H) = H :=
  History.ext (forward_backward f H.val)

theorem unmap_map (H : History P E) : unmap f (map f H) = H :=
  History.ext (backward_forward f H.val)

/-- info: 'ModalDistribution.LowerBound.HistoryListAutomorphism.height' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms height

/-- info: 'ModalDistribution.LowerBound.HistoryListAutomorphism.unmap_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unmap_map

end ModalDistribution.LowerBound.HistoryListAutomorphism
