import ModalDistribution.LowerBound.ContinuationKernel.FiniteSafetyKernel

/-! # Factorization of a finite safety kernel on a fixed transition graph

Weakening the safety predicate enlarges the greatest safe set. On a
successor-closed node list, checking a conjunction of safety predicates is
equivalent to checking each predicate separately. The node list and the
successor function are identical on both sides: this theorem does not justify
removing anchor events from a continuation graph.
-/

namespace ModalDistribution.LowerBound.FiniteSafetyKernel

universe u v
variable {State : Type u} [DecidableEq State]

theorem safety_monotone (states : List State) (next : State → List State)
    {safe weak : State → Bool} (implies : ∀ s, safe s = true → weak s = true)
    {s : State} (accepted : check states safe next s = true) :
    check states weak next s = true := by
  have member : s ∈ kernel states safe next := of_decide_eq_true accepted
  apply decide_eq_true
  apply greatest states weak next (fun t => t ∈ kernel states safe next)
    (kernel_subset states safe next) _ s member
  intro t ht
  obtain ⟨valid,closed⟩ := kernel_postfixed states safe next t ht
  exact ⟨implies t valid,closed⟩

theorem true_check (states : List State) (next : State → List State)
    (closed : ∀ s ∈ states, ∀ t ∈ next s, t ∈ states)
    {s : State} (member : s ∈ states) :
    check states (fun _ => true) next s = true := by
  apply decide_eq_true
  exact greatest states (fun _ => true) next (fun t => t ∈ states)
    (fun _ ht => ht) (fun t ht => ⟨rfl,closed t ht⟩) s member

/-- Graph validity is kept as a separate conjunct, so this statement also
applies to an empty index type and to a node list that is not successor-closed. -/
theorem check_conjunction_graph {I : Type v}
    (states : List State) (next : State → List State)
    (safe : State → Bool) (part : I → State → Bool)
    (conjunction : ∀ s, safe s = true ↔ ∀ i, part i s = true) (s : State) :
    check states safe next s = true ↔
      check states (fun _ => true) next s = true ∧
      ∀ i, check states (part i) next s = true := by
  constructor
  · intro accepted
    exact ⟨safety_monotone states next (fun _ _ => rfl) accepted,
      fun i => safety_monotone states next (fun t ht => (conjunction t).mp ht i) accepted⟩
  · rintro ⟨graph,accepted⟩
    let X : Set State := fun t =>
      t ∈ kernel states (fun _ => true) next ∧ ∀ i, t ∈ kernel states (part i) next
    have subset : ∀ t ∈ X, t ∈ states := fun t ht =>
      kernel_subset states (fun _ => true) next t ht.1
    have postfixed : Postfixed safe next X := by
      intro t ht
      constructor
      · exact (conjunction t).mpr (fun i => (kernel_postfixed states (part i) next t (ht.2 i)).1)
      · intro z edge
        exact ⟨(kernel_postfixed states (fun _ => true) next t ht.1).2 z edge,
          fun i => (kernel_postfixed states (part i) next t (ht.2 i)).2 z edge⟩
    apply decide_eq_true
    exact greatest states safe next X subset postfixed s
      ⟨of_decide_eq_true graph,fun i => of_decide_eq_true (accepted i)⟩

/-- Once the graph is closed, a conjunction can be checked one predicate at
a time without changing the graph. No finiteness assumption on the index
type is needed for this semantic equivalence. -/
theorem check_conjunction {I : Type v}
    (states : List State) (next : State → List State)
    (closed : ∀ s ∈ states, ∀ t ∈ next s, t ∈ states)
    (safe : State → Bool) (part : I → State → Bool)
    (conjunction : ∀ s, safe s = true ↔ ∀ i, part i s = true)
    (s : State) (member : s ∈ states) :
    check states safe next s = true ↔ ∀ i, check states (part i) next s = true := by
  rw [check_conjunction_graph states next safe part conjunction s]
  exact ⟨And.right,fun h => ⟨true_check states next closed member,h⟩⟩

/-- info: 'ModalDistribution.LowerBound.FiniteSafetyKernel.check_conjunction' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_conjunction

end ModalDistribution.LowerBound.FiniteSafetyKernel
