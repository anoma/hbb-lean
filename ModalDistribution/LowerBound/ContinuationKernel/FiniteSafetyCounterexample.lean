import ModalDistribution.LowerBound.ContinuationKernel.FiniteSafetyKernel

/-! # Finite counterexamples to the continuation safety kernel

A rejected node has a bounded successor path ending either outside the
supplied node list or at an unsafe node. If that list is successor-closed,
the latter is the only possibility. This isolates the endpoint needed for
payload-support arguments without asserting a payload cutoff.
-/

namespace ModalDistribution.LowerBound.FiniteSafetyCounterexample

open FiniteSafetyKernel

universe u
variable {State : Type u}

inductive Path (next : State → List State) : Nat → State → State → Prop
  | refl (s : State) : Path next 0 s s
  | step {n : Nat} {s t z : State} (member : t ∈ next s)
      (tail : Path next n t z) : Path next (n+1) s z

theorem Path.closed {next : State → List State} {X : Set State}
    (closed : ∀ s ∈ X, ∀ t ∈ next s, t ∈ X)
    {n : Nat} {s t : State} (path : Path next n s t) (member : s ∈ X) : t ∈ X := by
  induction path with
  | refl => exact member
  | step edge tail ih => exact ih (closed _ member _ edge)

variable [DecidableEq State]

theorem iterate_succ_last (safe : State → Bool) (next : State → List State)
    (n : Nat) (states : List State) :
    iterate safe next (n+1) states = prune safe next (iterate safe next n states) := by
  induction n generalizing states with
  | zero => rfl
  | succ n ih => exact ih (prune safe next states)

theorem rejected_iteration (safe : State → Bool) (next : State → List State)
    (n : Nat) (states : List State) (s : State)
    (rejected : s ∉ iterate safe next n states) :
    ∃ k ≤ n, ∃ t, Path next k s t ∧ (t ∉ states ∨ safe t = false) := by
  classical
  induction n generalizing s with
  | zero => exact ⟨0,Nat.le_refl 0,s,.refl s,Or.inl rejected⟩
  | succ n ih =>
    rw [iterate_succ_last] at rejected
    by_cases previous : s ∈ iterate safe next n states
    · by_cases valid : safe s = true
      · have missing : ∃ t ∈ next s, t ∉ iterate safe next n states := by
          apply Classical.byContradiction
          intro absent
          apply rejected
          apply (mem_prune safe next (iterate safe next n states) s).mpr
          refine ⟨previous,valid,?_⟩
          intro t edge
          apply Classical.byContradiction
          intro removed
          exact absent ⟨t,edge,removed⟩
        obtain ⟨t,edge,removed⟩ := missing
        obtain ⟨k,bound,z,path,bad⟩ := ih t removed
        exact ⟨k+1,Nat.add_le_add_right bound 1,z,.step edge path,bad⟩
      · have invalid : safe s = false := by
          cases value : safe s <;> simp_all
        exact ⟨0,Nat.zero_le _,s,.refl s,Or.inr invalid⟩
    · obtain ⟨k,bound,t,path,bad⟩ := ih s previous
      exact ⟨k,Nat.le_trans bound (Nat.le_succ n),t,path,bad⟩

theorem rejected_path (states : List State) (safe : State → Bool)
    (next : State → List State) (s : State)
    (rejected : check states safe next s = false) :
    ∃ k ≤ states.length, ∃ t, Path next k s t ∧ (t ∉ states ∨ safe t = false) := by
  apply rejected_iteration safe next states.length states s
  intro member
  have accepted : check states safe next s = true := decide_eq_true member
  exact Bool.noConfusion (accepted.symm.trans rejected)

theorem accepted_path (states : List State) (safe : State → Bool)
    (next : State → List State) {s t : State}
    (accepted : check states safe next s = true) {n : Nat} (path : Path next n s t) :
    t ∈ states ∧ safe t = true := by
  have member : s ∈ kernel states safe next := of_decide_eq_true accepted
  have endpoint := path.closed (fun x hx => (kernel_postfixed states safe next x hx).2) member
  exact ⟨kernel_subset states safe next t endpoint,(kernel_postfixed states safe next t endpoint).1⟩

theorem check_false_iff_path (states : List State) (safe : State → Bool)
    (next : State → List State) (s : State) :
    check states safe next s = false ↔
      ∃ k ≤ states.length, ∃ t, Path next k s t ∧ (t ∉ states ∨ safe t = false) := by
  constructor
  · exact rejected_path states safe next s
  · rintro ⟨_,_,t,path,bad⟩
    cases result : check states safe next s with
    | false => rfl
    | true =>
      obtain ⟨member,valid⟩ := accepted_path states safe next result path
      rcases bad with missing | invalid
      · exact (missing member).elim
      · exact Bool.noConfusion (valid.symm.trans invalid)

theorem check_false_iff_unsafe (states : List State) (safe : State → Bool)
    (next : State → List State)
    (closed : ∀ s ∈ states, ∀ t ∈ next s, t ∈ states)
    (s : State) (member : s ∈ states) :
    check states safe next s = false ↔
      ∃ k ≤ states.length, ∃ t, Path next k s t ∧ safe t = false := by
  rw [check_false_iff_path]
  constructor
  · rintro ⟨k,bound,t,path,bad⟩
    refine ⟨k,bound,t,path,?_⟩
    rcases bad with missing | invalid
    · exact (missing (path.closed closed member)).elim
    · exact invalid
  · rintro ⟨k,bound,t,path,invalid⟩
    exact ⟨k,bound,t,path,Or.inr invalid⟩

/-- info: 'ModalDistribution.LowerBound.FiniteSafetyCounterexample.check_false_iff_unsafe' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_false_iff_unsafe

end ModalDistribution.LowerBound.FiniteSafetyCounterexample
