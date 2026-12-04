import ModalDistribution.Core.Set

/-! # Finite exploration with one representative per observable state

The representative type need not be finite. A finite covering list bounds
its observable keys. Each pass selects an unexplored key from the initial
representative or the finite successors of previously selected representatives.
It removes that key from the remaining list and records the representative.

The algorithm stops after at most the key-list length passes. Exact successor
simulation between representatives with equal keys makes its result complete
for arbitrary finite semantic paths. No bound on the representative type or
on the length of a semantic path is assumed.
-/

namespace ModalDistribution.LowerBound.FiniteRepresentativeReachability

universe u v
variable {Rep : Type u} {Key : Type v} [DecidableEq Key]

inductive Reach (R : Rep → Rep → Prop) (start : Rep) : Rep → Prop
  | initial : Reach R start start
  | step {a b : Rep} : Reach R start a → R a b → Reach R start b

def pick (key : Rep → Key) (remaining : List Key) : List Rep → Option Rep
  | [] => none
  | r::rs => if key r ∈ remaining then some r else pick key remaining rs

def remove (remaining : List Key) (k : Key) : List Key :=
  remaining.filter (fun other => decide (other ≠ k))

def candidates (start : Rep) (next : Rep → List Rep) (seen : List Rep) : List Rep :=
  start :: seen.flatMap next

def loop (key : Rep → Key) (start : Rep) (next : Rep → List Rep) :
    Nat → List Key → List Rep → List Rep
  | 0, _, seen => seen
  | fuel+1, remaining, seen =>
    match pick key remaining (candidates start next seen) with
    | none => seen
    | some r => loop key start next fuel (remove remaining (key r)) (r::seen)

def explore (keys : List Key) (key : Rep → Key) (start : Rep)
    (next : Rep → List Rep) : List Rep := loop key start next keys.length keys []

def check (keys : List Key) (key : Rep → Key) (start : Rep)
    (next : Rep → List Rep) (target : Key) : Bool :=
  (explore keys key start next).any (fun r => decide (key r = target))

theorem pick_some (key : Rep → Key) (remaining : List Key) (rs : List Rep)
    {r : Rep} (found : pick key remaining rs = some r) : r ∈ rs ∧ key r ∈ remaining := by
  induction rs with
  | nil => cases found
  | cons a rs ih =>
    simp only [pick] at found
    split at found
    · have same : a = r := Option.some.inj found
      subst r
      exact ⟨List.mem_cons_self ..,‹key a ∈ remaining›⟩
    · obtain ⟨member,unused⟩ := ih found
      exact ⟨List.mem_cons_of_mem _ member,unused⟩

theorem pick_none (key : Rep → Key) (remaining : List Key) (rs : List Rep)
    (none : pick key remaining rs = Option.none) : ∀ r ∈ rs, key r ∉ remaining := by
  induction rs with
  | nil => intro r impossible; cases impossible
  | cons a rs ih =>
    simp only [pick] at none
    split at none
    · cases none
    · intro r member
      rcases List.mem_cons.mp member with rfl | member
      · assumption
      · exact ih none r member

theorem mem_remove (remaining : List Key) (k other : Key) :
    other ∈ remove remaining k ↔ other ∈ remaining ∧ other ≠ k := by
  simp only [remove,List.mem_filter,decide_eq_true_eq]

theorem remove_length_lt (remaining : List Key) (k : Key) (member : k ∈ remaining) :
    (remove remaining k).length < remaining.length := by
  induction remaining with
  | nil => cases member
  | cons a xs ih =>
    by_cases equal : a = k
    · subst a
      have bound := List.length_filter_le (fun other => decide (other ≠ k)) xs
      simpa [remove] using Nat.lt_succ_of_le bound
    · have member' : k ∈ xs := (List.mem_cons.mp member).resolve_left (Ne.symm equal)
      have strict := ih member'
      simpa [remove,equal] using Nat.succ_lt_succ strict

theorem loop_length (key : Rep → Key) (start : Rep) (next : Rep → List Rep)
    (fuel : Nat) (remaining : List Key) (seen : List Rep) :
    (loop key start next fuel remaining seen).length ≤ seen.length + fuel := by
  induction fuel generalizing remaining seen with
  | zero => simp [loop]
  | succ fuel ih =>
    simp only [loop]
    split
    · omega
    · have bound := ih (remove remaining (key ‹Rep›)) (‹Rep›::seen)
      simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using bound

theorem explore_length (keys : List Key) (key : Rep → Key) (start : Rep)
    (next : Rep → List Rep) : (explore keys key start next).length ≤ keys.length := by
  simpa only [explore,List.length_nil,Nat.zero_add] using
    loop_length key start next keys.length keys []

def Covered (key : Rep → Key) (remaining : List Key) (seen : List Rep) : Prop :=
  ∀ r, key r ∈ remaining ∨ ∃ s ∈ seen, key s = key r

theorem covered_remove (key : Rep → Key) {remaining : List Key} {seen : List Rep}
    (covered : Covered key remaining seen) (r : Rep) :
    Covered key (remove remaining (key r)) (r::seen) := by
  intro t
  rcases covered t with unused | ⟨s,member,same⟩
  · by_cases equal : key t = key r
    · exact Or.inr ⟨r,List.mem_cons_self ..,equal.symm⟩
    · exact Or.inl ((mem_remove remaining (key r) (key t)).mpr ⟨unused,equal⟩)
  · exact Or.inr ⟨s,List.mem_cons_of_mem _ member,same⟩

structure Result (key : Rep → Key) (start : Rep) (next : Rep → List Rep)
    (seen : List Rep) : Prop where
  sound : ∀ r ∈ seen, Reach (fun a b => b ∈ next a) start r
  initial : ∃ r ∈ seen, key r = key start
  closed : ∀ r ∈ seen, ∀ s ∈ next r, ∃ t ∈ seen, key t = key s

theorem loop_spec (key : Rep → Key) (start : Rep) (next : Rep → List Rep)
    (fuel : Nat) (remaining : List Key) (seen : List Rep)
    (covered : Covered key remaining seen) (enough : remaining.length ≤ fuel)
    (sound : ∀ r ∈ seen, Reach (fun a b => b ∈ next a) start r) :
    Result key start next (loop key start next fuel remaining seen) := by
  induction fuel generalizing remaining seen with
  | zero =>
    have empty : remaining = [] := List.length_eq_zero_iff.mp (by omega)
    have represented (r : Rep) : ∃ s ∈ seen, key s = key r := by
      rcases covered r with impossible | yes
      · rw [empty] at impossible
        cases impossible
      · exact yes
    exact ⟨sound,represented start,fun _ _ s _ => represented s⟩
  | succ fuel ih =>
    simp only [loop]
    split
    · rename_i none
      have used := pick_none key remaining (candidates start next seen) none
      have represented (r : Rep) (member : r ∈ candidates start next seen) :
          ∃ s ∈ seen, key s = key r := (covered r).resolve_left (used r member)
      refine ⟨sound,represented start (List.mem_cons_self ..),?_⟩
      intro r hr s hs
      exact represented s (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,hr,hs⟩))
    · rename_i r found
      obtain ⟨candidate,unused⟩ := pick_some key remaining (candidates start next seen) found
      have smaller := remove_length_lt remaining (key r) unused
      apply ih (remove remaining (key r)) (r::seen) (covered_remove key covered r) (by omega)
      intro t member
      rcases List.mem_cons.mp member with rfl | member
      · rcases List.mem_cons.mp candidate with rfl | generated
        · exact .initial
        · obtain ⟨s,hs,step⟩ := List.mem_flatMap.mp generated
          exact .step (sound s hs) step
      · exact sound t member

theorem explore_spec (keys : List Key) (key : Rep → Key)
    (allKeys : ∀ r, key r ∈ keys) (start : Rep) (next : Rep → List Rep) :
    Result key start next (explore keys key start next) :=
  loop_spec key start next keys.length keys [] (fun r => Or.inl (allKeys r))
    (Nat.le_refl _) (fun _ impossible => by cases impossible)

/-- Every finite semantic path is represented if each semantic step can be
simulated by an enumerated successor of every equal-key representative. -/
theorem complete (keys : List Key) (key : Rep → Key) (allKeys : ∀ r, key r ∈ keys)
    (start : Rep) (next : Rep → List Rep) (R : Rep → Rep → Prop)
    (simulate : ∀ a b c, key a = key b → R a c → ∃ d ∈ next b, key d = key c)
    {r : Rep} (reachable : Reach R start r) :
    ∃ s ∈ explore keys key start next, key s = key r := by
  have result := explore_spec keys key allKeys start next
  induction reachable with
  | initial => exact result.initial
  | @step a b prior step ih =>
    obtain ⟨s,member,same⟩ := ih
    obtain ⟨d,successor,equal⟩ := simulate a s b same.symm step
    obtain ⟨t,selected,keyT⟩ := result.closed s member d successor
    exact ⟨t,selected,keyT.trans equal⟩

theorem sound_semantic (keys : List Key) (key : Rep → Key) (allKeys : ∀ r, key r ∈ keys)
    (start : Rep) (next : Rep → List Rep) (R : Rep → Rep → Prop)
    (sound : ∀ a b, b ∈ next a → R a b) {r : Rep}
    (member : r ∈ explore keys key start next) : Reach R start r := by
  have path := (explore_spec keys key allKeys start next).sound r member
  clear member
  induction path with
  | initial => exact .initial
  | @step a b prior edge ih => exact .step ih (sound a b edge)

/-- The Boolean evaluator decides reachability of an observable key, even
when the representative type and the semantic path lengths are unbounded. -/
theorem check_spec (keys : List Key) (key : Rep → Key) (allKeys : ∀ r, key r ∈ keys)
    (start : Rep) (next : Rep → List Rep) (R : Rep → Rep → Prop)
    (sound : ∀ a b, b ∈ next a → R a b)
    (simulate : ∀ a b c, key a = key b → R a c → ∃ d ∈ next b, key d = key c)
    (target : Key) :
    check keys key start next target = true ↔ ∃ r, Reach R start r ∧ key r = target := by
  simp only [check,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨r,member,equal⟩
    exact ⟨r,sound_semantic keys key allKeys start next R sound member,equal⟩
  · rintro ⟨r,path,equal⟩
    obtain ⟨s,member,same⟩ := complete keys key allKeys start next R simulate path
    exact ⟨s,member,same.trans equal⟩

example : explore ([0,1,2] : List Nat) (fun n : Nat => n % 3) 0
    (fun n => [n+1]) = [2,1,0] := by decide

/-- info: 'ModalDistribution.LowerBound.FiniteRepresentativeReachability.explore_spec' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms explore_spec

/-- info: 'ModalDistribution.LowerBound.FiniteRepresentativeReachability.check_spec' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_spec

end ModalDistribution.LowerBound.FiniteRepresentativeReachability
