import ModalDistribution.Core.Set

/-! # An executable greatest safety set on a finite transition graph

Starting from the supplied finite state list, each pass retains exactly the
states whose safety Boolean is true and whose listed successors remain in
the current list. After at most the original list length passes, the list is
fixed. Its membership predicate is the greatest successor-closed safe subset
of the original list. Duplicate input entries are permitted.

The evaluator takes only lists, Boolean safety tests, successor-list functions,
and decidable state equality. A successor absent from the supplied state list
prevents its predecessor from being retained. The semantic greatest-set
characterization is proved separately from that executable evaluator.
-/

namespace ModalDistribution.LowerBound.FiniteSafetyKernel

universe u
variable {State : Type u} [DecidableEq State]

def retain (safe : State → Bool) (successors : State → List State)
    (states : List State) (s : State) : Bool :=
  safe s && (successors s).all (fun t => decide (t ∈ states))

def prune (safe : State → Bool) (successors : State → List State)
    (states : List State) : List State := states.filter (retain safe successors states)

def iterate (safe : State → Bool) (successors : State → List State) : Nat → List State → List State
  | 0, states => states
  | n+1, states => iterate safe successors n (prune safe successors states)

def kernel (states : List State) (safe : State → Bool)
    (successors : State → List State) : List State :=
  iterate safe successors states.length states

def check (states : List State) (safe : State → Bool)
    (successors : State → List State) (s : State) : Bool :=
  decide (s ∈ kernel states safe successors)

def Postfixed (safe : State → Bool) (successors : State → List State) (X : Set State) : Prop :=
  ∀ s ∈ X, safe s = true ∧ ∀ t ∈ successors s, t ∈ X

theorem mem_prune (safe : State → Bool) (successors : State → List State)
    (states : List State) (s : State) :
    s ∈ prune safe successors states ↔
      s ∈ states ∧ safe s = true ∧ ∀ t ∈ successors s, t ∈ states := by
  simp only [prune,List.mem_filter,retain,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]

theorem prune_subset (safe : State → Bool) (successors : State → List State)
    (states : List State) : ∀ s ∈ prune safe successors states, s ∈ states :=
  fun s hs => ((mem_prune safe successors states s).mp hs).1

theorem prune_monotone (safe : State → Bool) (successors : State → List State)
    {xs ys : List State} (subset : ∀ s ∈ xs, s ∈ ys) :
    ∀ s ∈ prune safe successors xs, s ∈ prune safe successors ys := by
  intro s hs
  obtain ⟨member,yes,closed⟩ := (mem_prune safe successors xs s).mp hs
  exact (mem_prune safe successors ys s).mpr
    ⟨subset s member,yes,fun t ht => subset t (closed t ht)⟩

theorem iterate_subset (safe : State → Bool) (successors : State → List State)
    (n : Nat) (states : List State) : ∀ s ∈ iterate safe successors n states, s ∈ states := by
  induction n generalizing states with
  | zero => exact fun _ hs => hs
  | succ n ih =>
    intro s hs
    exact prune_subset safe successors states s (ih _ s hs)

theorem prune_fixed_iff (safe : State → Bool) (successors : State → List State) (states : List State) :
    prune safe successors states = states ↔ Postfixed safe successors (fun s => s ∈ states) := by
  simp only [prune,List.filter_eq_self,retain,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Postfixed]
  rfl

theorem iterate_of_fixed (safe : State → Bool) (successors : State → List State)
    {states : List State} (fixed : prune safe successors states = states) (n : Nat) :
    iterate safe successors n states = states := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [iterate,fixed] using ih

/-- A non-fixed pass strictly reduces list length, including for lists with
duplicates. Thus the stated finite bound does not require deduplication. -/
theorem iterate_fixed_of_length_le (safe : State → Bool) (successors : State → List State)
    (n : Nat) (states : List State) (enough : states.length ≤ n) :
    prune safe successors (iterate safe successors n states) = iterate safe successors n states := by
  induction n generalizing states with
  | zero =>
    have empty : states = [] := List.length_eq_zero_iff.mp (by omega)
    subst states
    rfl
  | succ n ih =>
    by_cases fixed : prune safe successors states = states
    · rw [iterate_of_fixed safe successors fixed (n+1)]
      exact fixed
    · change prune safe successors (iterate safe successors n (prune safe successors states)) = _
      apply ih
      have small := List.length_filter_le (retain safe successors states) states
      have different : (prune safe successors states).length ≠ states.length := by
        intro same
        apply fixed
        exact List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp same)
      change (prune safe successors states).length ≤ states.length at small
      omega

theorem kernel_fixed (states : List State) (safe : State → Bool) (successors : State → List State) :
    prune safe successors (kernel states safe successors) = kernel states safe successors :=
  iterate_fixed_of_length_le safe successors states.length states (Nat.le_refl _)

theorem kernel_subset (states : List State) (safe : State → Bool) (successors : State → List State) :
    ∀ s ∈ kernel states safe successors, s ∈ states :=
  iterate_subset safe successors states.length states

theorem kernel_postfixed (states : List State) (safe : State → Bool) (successors : State → List State) :
    Postfixed safe successors (fun s => s ∈ kernel states safe successors) :=
  (prune_fixed_iff safe successors _).mp (kernel_fixed states safe successors)

theorem postfixed_survives (safe : State → Bool) (successors : State → List State)
    (X : Set State) (closed : Postfixed safe successors X)
    (n : Nat) (states : List State) (subset : ∀ s ∈ X, s ∈ states) :
    ∀ s ∈ X, s ∈ iterate safe successors n states := by
  induction n generalizing states with
  | zero => exact subset
  | succ n ih =>
    apply ih
    intro s hs
    exact (mem_prune safe successors states s).mpr
      ⟨subset s hs,(closed s hs).1,fun t ht => subset t ((closed s hs).2 t ht)⟩

/-- Every postfixed subset of the original finite list is retained. -/
theorem greatest (states : List State) (safe : State → Bool) (successors : State → List State)
    (X : Set State) (subset : ∀ s ∈ X, s ∈ states) (closed : Postfixed safe successors X) :
    ∀ s ∈ X, s ∈ kernel states safe successors :=
  postfixed_survives safe successors X closed states.length states subset

/-- Membership is exactly membership in some safe successor-closed subset of
the supplied state list. Together with `kernel_postfixed`, this is greatestness. -/
theorem mem_kernel_iff (states : List State) (safe : State → Bool)
    (successors : State → List State) (s : State) :
    s ∈ kernel states safe successors ↔
      ∃ X : Set State, (∀ t ∈ X, t ∈ states) ∧ Postfixed safe successors X ∧ s ∈ X := by
  constructor
  · intro member
    exact ⟨fun t => t ∈ kernel states safe successors,kernel_subset states safe successors,
      kernel_postfixed states safe successors,member⟩
  · rintro ⟨X,subset,closed,member⟩
    exact greatest states safe successors X subset closed s member

theorem check_spec (states : List State) (safe : State → Bool)
    (successors : State → List State) (s : State) :
    check states safe successors s = true ↔
      ∃ X : Set State, (∀ t ∈ X, t ∈ states) ∧ Postfixed safe successors X ∧ s ∈ X := by
  rw [check,decide_eq_true_eq,mem_kernel_iff]

theorem check_sound (states : List State) (safe : State → Bool)
    (successors : State → List State) (s : State) (yes : check states safe successors s = true) :
    s ∈ states ∧ safe s = true ∧ ∀ t ∈ successors s, check states safe successors t = true := by
  have member : s ∈ kernel states safe successors := of_decide_eq_true yes
  obtain ⟨valid,closed⟩ := kernel_postfixed states safe successors s member
  exact ⟨kernel_subset states safe successors s member,valid,
    fun t ht => decide_eq_true (closed t ht)⟩

theorem kernel_monotone (safe : State → Bool) (successors : State → List State)
    {xs ys : List State} (subset : ∀ s ∈ xs, s ∈ ys) :
    ∀ s ∈ kernel xs safe successors, s ∈ kernel ys safe successors := by
  apply greatest ys safe successors (fun s => s ∈ kernel xs safe successors)
  · intro s hs
    exact subset s (kernel_subset xs safe successors s hs)
  · exact kernel_postfixed xs safe successors

/-- If the finite list covers the whole state type, its membership condition
can be omitted from the greatest-postfixed characterization. -/
theorem check_iff_postfixed (states : List State) (covers : ∀ s, s ∈ states)
    (safe : State → Bool) (successors : State → List State) (s : State) :
    check states safe successors s = true ↔ ∃ X : Set State, Postfixed safe successors X ∧ s ∈ X := by
  rw [check_spec]
  constructor
  · rintro ⟨X,_,closed,member⟩
    exact ⟨X,closed,member⟩
  · rintro ⟨X,closed,member⟩
    exact ⟨X,fun t _ => covers t,closed,member⟩

/-- A two-step path into an unsafe state is eliminated, while a safe self-loop
is retained. This example evaluates the definitions without an oracle. -/
example : kernel ([0,1,2,3] : List Nat) (fun s => decide (s ≠ 2))
    (fun s => if s = 0 then [1] else if s = 1 then [2] else if s = 3 then [3] else []) = [3] := by
  decide

/-- info: 'ModalDistribution.LowerBound.FiniteSafetyKernel.kernel_fixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernel_fixed

/-- info: 'ModalDistribution.LowerBound.FiniteSafetyKernel.check_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_spec

end ModalDistribution.LowerBound.FiniteSafetyKernel
