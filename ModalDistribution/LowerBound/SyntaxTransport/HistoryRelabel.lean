import ModalDistribution.LowerBound.FuseLowerBound.Histories

/-! # Injective relabeling of finite hereditary histories

The relabeling retains literal list order and duplicates. Labels are mapped as
optional events so partial event decoders can map unrecognized labels to null.
-/
namespace ModalDistribution.LowerBound.HistoryRelabel
open scoped PreHistory
universe uP uE uF uG
variable {P : Type uP} {E : Type uE} {F : Type uF} {G : Type uG}

def history (f : MaybeEvent E → MaybeEvent F) : PreHistory P E → PreHistory P F
  | .mk xs => .mk (xs.map (fun t => (t.1,f t.2.1,history f t.2.2)))
termination_by h => PreHistory.height h
decreasing_by
  apply PreHistory.height_lt_of_happensBefore
  exact ⟨_,_,by assumption⟩

def world (f : MaybeEvent E → MaybeEvent F) (w : World P E) : World P F :=
  (w.place,f w.event,history f w.time)

 theorem history_comp (f : MaybeEvent E → MaybeEvent F) (g : MaybeEvent F → MaybeEvent G)
    (h : PreHistory P E) : history g (history f h) = history (g ∘ f) h := by
  apply PreHistory.happensBefore_wellFounded.induction h
  intro h ih
  cases h with
  | mk xs =>
    simp only [history,List.map_map]
    congr 1
    apply List.map_congr_left
    intro t ht
    have hh := ih t.2.2 ⟨t.1,t.2.1,ht⟩
    exact congrArg (fun k => (t.1,g (f t.2.1),k)) hh

 theorem history_id (h : PreHistory P E) : history id h = h := by
  apply PreHistory.happensBefore_wellFounded.induction h
  intro h ih
  cases h with
  | mk xs =>
    rw [history]
    congr 1
    calc
      _ = List.map id xs := by
        apply List.map_congr_left
        intro t ht
        have hh := ih t.2.2 ⟨t.1,t.2.1,ht⟩
        rcases t with ⟨p,e,h⟩
        exact congrArg (fun k => (p,e,k)) hh
      _ = xs := List.map_id xs

 theorem world_comp (f : MaybeEvent E → MaybeEvent F) (g : MaybeEvent F → MaybeEvent G)
    (w : World P E) : world g (world f w) = world (g ∘ f) w := by
  exact congrArg (fun h => (w.place,g (f w.event),h)) (history_comp f g w.time)

 theorem mem_iff (f : MaybeEvent E → MaybeEvent F) (h : PreHistory P E) (u : World P F) :
    u ∈ history f h ↔ ∃ t ∈ h, u = world f t := by
  cases h with
  | mk xs =>
    rw [history]
    change u ∈ xs.map (world f) ↔ ∃ t ∈ xs, u = world f t
    rw [List.mem_map]
    exact ⟨fun ⟨t,ht,he⟩ => ⟨t,ht,he.symm⟩,fun ⟨t,ht,he⟩ => ⟨t,ht,he.symm⟩⟩

 theorem mem_map (f : MaybeEvent E → MaybeEvent F) {h : PreHistory P E} {t : World P E}
    (ht : t ∈ h) : world f t ∈ history f h := (mem_iff f h _).mpr ⟨t,ht,rfl⟩

noncomputable def inverse (f : MaybeEvent E → MaybeEvent F) (x : MaybeEvent F) : MaybeEvent E :=
  by
    classical
    exact if h : ∃ y, f y = x then Classical.choose h else .none

 theorem inverse_apply (f : MaybeEvent E → MaybeEvent F) (hf : Function.Injective f)
    (x : MaybeEvent E) : inverse f (f x) = x := by
  classical
  unfold inverse
  rw [dite_eq_left (show ∃ y, f y = f x from ⟨x,rfl⟩)]
  exact hf (Classical.choose_spec (show ∃ y, f y = f x from ⟨x,rfl⟩))

 theorem inverse_on_range (f : MaybeEvent E → MaybeEvent F) {x : MaybeEvent F}
    (hx : ∃ y, f y = x) : f (inverse f x) = x := by
  classical
  unfold inverse
  rw [dite_eq_left hx]
  exact Classical.choose_spec hx

 theorem history_left_inverse (f : MaybeEvent E → MaybeEvent F) (hf : Function.Injective f)
    (h : PreHistory P E) : history (inverse f) (history f h) = h := by
  rw [history_comp]
  have hid : inverse f ∘ f = id := funext (inverse_apply f hf)
  rw [hid,history_id]

 theorem world_left_inverse (f : MaybeEvent E → MaybeEvent F) (hf : Function.Injective f)
    (w : World P E) : world (inverse f) (world f w) = w := by
  rcases w with ⟨p,e,h⟩
  change (p,inverse f (f e),history (inverse f) (history f h)) = (p,e,h)
  rw [inverse_apply f hf,history_left_inverse f hf]

 theorem history_injective (f : MaybeEvent E → MaybeEvent F) (hf : Function.Injective f) :
    Function.Injective (history (P := P) f) := by
  intro h k he
  have h' := congrArg (history (inverse f)) he
  simpa only [history_left_inverse f hf] using h'

 theorem world_injective (f : MaybeEvent E → MaybeEvent F) (hf : Function.Injective f) :
    Function.Injective (world (P := P) f) := by
  intro w t he
  have h' := congrArg (world (inverse f)) he
  simpa only [world_left_inverse f hf] using h'

 theorem mem_world_iff (f : MaybeEvent E → MaybeEvent F) (hf : Function.Injective f)
    (h : PreHistory P E) (t : World P E) : world f t ∈ history f h ↔ t ∈ h := by
  constructor
  · intro ht
    obtain ⟨u,hu,he⟩ := (mem_iff f h _).mp ht
    exact world_injective f hf he ▸ hu
  · exact mem_map f

 theorem accessible_forward (f : MaybeEvent E → MaybeEvent F) {s t : World P E}
    (h : s ≪ t) : world f s ≪ world f t := mem_map f h

 theorem possible_forward (f : MaybeEvent E → MaybeEvent F) {h k : PreHistory P E}
    (hp : h ⪯ k) : history f h ⪯ history f k := by
  rcases (PreHistory.happensBeforeEq_iff _ _).mp hp with ⟨p,e,ht⟩ | he
  · exact (PreHistory.happensBeforeEq_iff _ _).mpr (Or.inl ⟨p,f e,mem_map f ht⟩)
  · exact (PreHistory.happensBeforeEq_iff _ _).mpr (Or.inr (congrArg (history f) he))

 theorem possible_image (f : MaybeEvent E → MaybeEvent F) (h : PreHistory P E)
    {k : PreHistory P F} (hk : k ⪯ history f h) :
    ∃ l : PreHistory P E, l ⪯ h ∧ k = history f l := by
  rcases (PreHistory.happensBeforeEq_iff _ _).mp hk with ⟨p,e,ht⟩ | he
  · obtain ⟨t,ht,het⟩ := (mem_iff f h (p,e,k)).mp ht
    exact ⟨t.time,(PreHistory.happensBeforeEq_iff _ _).mpr
      (Or.inl ⟨t.place,t.event,ht⟩),congrArg World.time het⟩
  · exact ⟨h,PreHistory.happensBeforeEq_refl _,he⟩

 theorem sequential_forward (f : MaybeEvent E → MaybeEvent F) {h : PreHistory P E} {p : P}
    (hs : isSequential (Event := E) p h) : isSequential (Event := F) p (history f h) := by
  intro s t hsH htH hsp htp
  obtain ⟨s₀,hs₀,hes⟩ := (mem_iff f h s).mp hsH
  obtain ⟨t₀,ht₀,het⟩ := (mem_iff f h t).mp htH
  subst s
  subst t
  rcases hs s₀ t₀ hs₀ ht₀ hsp htp with h | h | h
  · exact Or.inl (accessible_forward f h)
  · exact Or.inr (Or.inl (accessible_forward f h))
  · exact Or.inr (Or.inr (congrArg (world f) h))

 theorem accessible_iff (f : MaybeEvent E → MaybeEvent F) (hf : Function.Injective f)
    (s t : World P E) : world f s ≪ world f t ↔ s ≪ t := mem_world_iff f hf t.2.2 s

 theorem sequential_iff (f : MaybeEvent E → MaybeEvent F) (hf : Function.Injective f)
    (h : PreHistory P E) (p : P) :
    isSequential (Event := F) p (history f h) ↔ isSequential (Event := E) p h := by
  constructor
  · intro hs s t hsH htH hsp htp
    rcases hs (world f s) (world f t) (mem_map f hsH) (mem_map f htH) hsp htp with h | h | h
    · exact Or.inl ((accessible_iff f hf s t).mp h)
    · exact Or.inr (Or.inl ((accessible_iff f hf t s).mp h))
    · exact Or.inr (Or.inr (world_injective f hf h))
  · intro hs s t hsH htH hsp htp
    obtain ⟨s₀,hs₀,hes⟩ := (mem_iff f h s).mp hsH
    obtain ⟨t₀,ht₀,het⟩ := (mem_iff f h t).mp htH
    subst s
    subst t
    rcases hs s₀ t₀ hs₀ ht₀ hsp htp with h | h | h
    · exact Or.inl ((accessible_iff f hf s₀ t₀).mpr h)
    · exact Or.inr (Or.inl ((accessible_iff f hf t₀ s₀).mpr h))
    · exact Or.inr (Or.inr (congrArg (world f) h))

 theorem height (f : MaybeEvent E → MaybeEvent F) (h : PreHistory P E) :
    PreHistory.height (history f h) = PreHistory.height h := by
  apply PreHistory.happensBefore_wellFounded.induction h
  intro h ih
  have pos (h : PreHistory P E) : 1 ≤ PreHistory.height h := by
    cases h
    change 1 ≤ _+1
    omega
  have pos' (h : PreHistory P F) : 1 ≤ PreHistory.height h := by
    cases h
    change 1 ≤ _+1
    omega
  cases h with
  | mk xs =>
    have hle : PreHistory.height (history f (.mk xs)) ≤ PreHistory.height (.mk xs) := by
      rw [history]
      have hbound := PreHistory.height_mk_le (l := xs.map (world f)) (n := PreHistory.height (PreHistory.mk xs)-1) (by
        intro u hu
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
        have he := ih t.2.2 ⟨t.1,t.2.1,ht⟩
        have hlt := PreHistory.height_lt_of_happensBefore (h₁ := t.2.2) (h₂ := .mk xs) ⟨t.1,t.2.1,ht⟩
        change PreHistory.height (history f t.2.2) ≤ _
        rw [he]
        omega)
      change PreHistory.height (PreHistory.mk (xs.map (world f))) ≤ _ at hbound
      have hp := pos (.mk xs)
      have heq : (xs.map (world f)) = xs.map (fun t => (t.1,f t.2.1,history f t.2.2)) := rfl
      rw [heq] at hbound
      omega
    apply Nat.le_antisymm hle
    have hbound := PreHistory.height_mk_le (l := xs)
      (n := PreHistory.height (history f (.mk xs))-1) (by
        intro t ht
        have he := ih t.2.2 ⟨t.1,t.2.1,ht⟩
        have hlt := PreHistory.height_lt_of_happensBefore
          (History.happensBefore_of_mem (mem_map f (h := .mk xs) ht))
        change PreHistory.height (history f t.2.2) < PreHistory.height (history f (.mk xs)) at hlt
        rw [he] at hlt
        omega)
    have hp := pos' (history f (.mk xs))
    omega

 theorem hereditary (f : MaybeEvent E → MaybeEvent F) (h : PreHistory P E)
    (hh : isHereditarilyTransitive h) : isHereditarilyTransitive (history f h) := by
  have go : ∀ h : PreHistory P E, isHereditarilyTransitive h →
      isHereditarilyTransitive (history f h) := by
    intro h
    apply PreHistory.happensBefore_wellFounded.induction h
    intro h ih hh
    apply (isHereditarilyTransitive_unfold _).mpr
    constructor
    · rintro k ⟨p,e,hk⟩ u hu
      obtain ⟨t,ht,he⟩ := (mem_iff f h (p,e,k)).mp hk
      have hek : k = history f t.2.2 := congrArg World.time he
      rw [hek] at hu
      obtain ⟨s,hs,rfl⟩ := (mem_iff f t.2.2 u).mp hu
      exact mem_map f (hh.trans t.2.2 ⟨t.1,t.2.1,ht⟩ s hs)
    · rintro k ⟨p,e,hk⟩
      obtain ⟨t,ht,he⟩ := (mem_iff f h (p,e,k)).mp hk
      have hek : k = history f t.2.2 := congrArg World.time he
      rw [hek]
      exact ih t.2.2 ⟨t.1,t.2.1,ht⟩ (hh.desc ⟨t.1,t.2.1,ht⟩)
  exact go h hh

/-- A relabeling which fixes every actual label fixes the entire hereditary history. -/
theorem eq_self_on (f : MaybeEvent E → MaybeEvent E) (h : PreHistory P E)
    (hh : isHereditarilyTransitive h) (hfix : ∀ t ∈ h, f t.event = t.event) : history f h = h := by
  have go : ∀ h : PreHistory P E, isHereditarilyTransitive h →
      (∀ t ∈ h, f t.event = t.event) → history f h = h := by
    intro h
    apply PreHistory.happensBefore_wellFounded.induction h
    intro h ih hh hfix
    cases h with
    | mk xs =>
      rw [history]
      congr 1
      calc
        _ = xs.map id := by
          apply List.map_congr_left
          intro t ht
          have ht' : t ∈ (PreHistory.mk xs) := ht
          have htime := ih t.2.2 ⟨t.1,t.2.1,ht⟩ (hh.desc ⟨t.1,t.2.1,ht⟩)
            (fun s hs => hfix s (hh.trans t.2.2 ⟨t.1,t.2.1,ht⟩ s hs))
          have hlabel := hfix t ht'
          rcases t with ⟨p,e,h⟩
          change f e = e at hlabel
          change history f h = h at htime
          change (p,f e,history f h) = (p,e,h)
          rw [htime,hlabel]
        _ = xs := List.map_id xs
  exact go h hh hfix

 theorem possible_iff (f : MaybeEvent E → MaybeEvent F) (hf : Function.Injective f)
    (h k : PreHistory P E) : history f h ⪯ history f k ↔ h ⪯ k := by
  constructor
  · intro hp
    rcases (PreHistory.happensBeforeEq_iff _ _).mp hp with ⟨p,e,ht⟩ | he
    · obtain ⟨t,ht,het⟩ := (mem_iff f k (p,e,history f h)).mp ht
      have he : h = t.time := history_injective f hf (congrArg World.time het)
      apply (PreHistory.happensBeforeEq_iff _ _).mpr
      left
      rw [he]
      exact ⟨t.place,t.event,ht⟩
    · exact (PreHistory.happensBeforeEq_iff _ _).mpr (Or.inr (history_injective f hf he))
  · intro hp
    rcases (PreHistory.happensBeforeEq_iff _ _).mp hp with ⟨p,e,ht⟩ | he
    · exact (PreHistory.happensBeforeEq_iff _ _).mpr (Or.inl ⟨p,f e,mem_map f ht⟩)
    · exact (PreHistory.happensBeforeEq_iff _ _).mpr (Or.inr (congrArg (history f) he))

def map (f : MaybeEvent E → MaybeEvent F) (H : History P E) : History P F :=
  ⟨history f H.val,hereditary f H.val H.hered⟩

end ModalDistribution.LowerBound.HistoryRelabel
