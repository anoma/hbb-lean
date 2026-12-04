import ModalDistribution.LowerBound.SyntaxTransport.FiniteSeedEncoding
import ModalDistribution.LowerBound.HBB4Analysis.BudgetDepth

/-! # Finite auxiliary-label normalization

A finite family of auxiliary labels can be moved into a bounded reserved
alphabet by a permutation fixing every label used by the original slow
contract. The permutation is defined on all labels, not only seed labels.
-/

namespace ModalDistribution.LowerBound.FiniteSeedLabels

open FiniteSeedEncoding

universe u
variable {A : Type u}

private theorem equiv_injective (e : A ≃ A) : Function.Injective e.toFun := by
  intro a b eq
  exact (e.left_inv a).symm.trans ((congrArg e.invFun eq).trans (e.left_inv b))

/-- Extend a finite partial injection while fixing a prescribed set pointwise. -/
theorem extend_fixed (inputs : List A) (target : A → A) (fixed : A → Prop)
    (injective : ∀ a ∈ inputs, ∀ b ∈ inputs, target a = target b → a = b)
    (avoid : ∀ a ∈ inputs, ¬ fixed a ∧ ¬ fixed (target a)) :
    ∃ e : A ≃ A, (∀ a ∈ inputs, e.toFun a = target a) ∧
      ∀ a, fixed a → e.toFun a = a := by
  classical
  induction inputs with
  | nil => exact ⟨⟨id,id,fun _ => rfl,fun _ => rfl⟩,by simp,fun _ _ => rfl⟩
  | cons a rest ih =>
    obtain ⟨e,agrees,fixes⟩ := ih
      (fun x hx y hy => injective x (List.mem_cons_of_mem _ hx)
        y (List.mem_cons_of_mem _ hy))
      (fun x hx => avoid x (List.mem_cons_of_mem _ hx))
    by_cases old : a ∈ rest
    · exact ⟨e,fun x hx => (List.mem_cons.mp hx).elim
        (fun eq => eq ▸ agrees a old) (agrees x),fixes⟩
    · let out : A ≃ A := {
        toFun := fun x => swap (e.toFun a) (target a) (e.toFun x)
        invFun := fun x => e.invFun (swap (e.toFun a) (target a) x)
        left_inv := fun x => by dsimp; rw [swap_twice,e.left_inv _]
        right_inv := fun x => by dsimp; rw [e.right_inv _,swap_twice] }
      refine ⟨out,?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact swap_self _ _
        · change swap (e.toFun a) (target a) (e.toFun x) = target x
          rw [swap_fixed,agrees x hx]
          · intro eq
            exact old (equiv_injective e eq ▸ hx)
          · intro eq
            have equal := injective x (List.mem_cons_of_mem _ hx) a
              (List.mem_cons_self ..) ((agrees x hx).symm.trans eq)
            exact old (equal ▸ hx)
      · intro x hx
        change swap (e.toFun a) (target a) (e.toFun x) = x
        rw [fixes x hx]
        apply swap_fixed
        · intro eq
          have equal := equiv_injective e ((fixes x hx).trans eq)
          exact (avoid a (List.mem_cons_self ..)).1 (equal ▸ hx)
        · intro eq
          exact (avoid a (List.mem_cons_self ..)).2 (eq ▸ hx)

theorem bounded_alphabet (labels fixedLabels : List A) (fixed : A → Prop)
    (fixedCovered : ∀ a, fixed a → a ∈ fixedLabels)
    (reserved : Nat → A) (injective : Function.Injective reserved)
    (fresh : ∀ n, ¬ fixed (reserved n)) :
    ∃ e : A ≃ A, (∀ a, fixed a → e.toFun a = a) ∧
      ∀ a ∈ labels, e.toFun a ∈ fixedLabels ++ (List.range labels.length).map reserved := by
  classical
  let auxiliary := labels.filter (fun a => decide (¬ fixed a))
  have mem (a : A) : a ∈ auxiliary ↔ a ∈ labels ∧ ¬ fixed a := by
    simp [auxiliary]
  obtain ⟨e,agrees,fixes⟩ := extend_fixed auxiliary
    (fun a => reserved (index auxiliary a)) fixed
    (fun a ha b hb eq => index_injective auxiliary ha hb (injective eq))
    (fun a ha => ⟨((mem a).mp ha).2,fresh _⟩)
  refine ⟨e,fixes,?_⟩
  intro a ha
  by_cases critical : fixed a
  · rw [fixes a critical]
    exact List.mem_append.mpr (Or.inl (fixedCovered a critical))
  · have member := (mem a).mpr ⟨ha,critical⟩
    rw [agrees a member]
    apply List.mem_append.mpr
    apply Or.inr
    apply List.mem_map.mpr
    refine ⟨index auxiliary a,List.mem_range.mpr ?_,rfl⟩
    exact Nat.lt_of_lt_of_le (index_lt_length auxiliary member) (List.length_filter_le _ _)

open BudgetDepth.Rounds (signature)

variable {V : Type}

/-- The labels fixed by normalization of the original slow contract. Echoes,
fast deliveries, and rank votes may be renamed before adding a fresh fast layer. -/
def Critical : MaybeEvent (signature V).EventType → Prop
  | .none => True
  | .some ⟨.propose,[_]⟩ => True
  | .some ⟨.deliverSlow,[_,_]⟩ => True
  | _ => False

def criticalLabels (values : List V) : List (MaybeEvent (signature V).EventType) :=
  [.none] ++
  values.flatMap (fun v => [.some ⟨.propose,[v]⟩]) ++
  values.flatMap (fun l => values.flatMap (fun v =>
    [.some ⟨.deliverSlow,[l,v]⟩]))

theorem critical_covered (values : List V) (allV : ∀ v, v ∈ values)
    (e : MaybeEvent (signature V).EventType) (critical : Critical e) : e ∈ criticalLabels values := by
  cases e with
  | none => simp [criticalLabels]
  | some e =>
    rcases e with ⟨sym,args⟩
    cases sym <;> cases args with
    | nil => cases critical
    | cons a rest =>
      cases rest with
      | nil => simp_all [Critical,criticalLabels] <;> exact ⟨a, rfl⟩
      | cons b tail =>
        cases tail with
        | nil => simp_all [Critical,criticalLabels] <;> exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
        | cons c tail => cases critical

def reserved (n : Nat) : MaybeEvent (signature V).EventType := .some ⟨.vote n,[]⟩

theorem reserved_injective : Function.Injective (reserved (V := V)) := by
  intro m n eq
  cases eq
  rfl

theorem reserved_fresh (n : Nat) : ¬ Critical (reserved (V := V) n) := by
  intro impossible
  exact impossible

def alphabet (values : List V) (bound : Nat) : List (MaybeEvent (signature V).EventType) :=
  criticalLabels values ++ (List.range bound).map reserved

theorem alphabet_no_echo (values : List V) (bound : Nat) (v : V) :
    (MaybeEvent.some ⟨.echo,[v]⟩) ∉ alphabet values bound := by
  simp [alphabet,criticalLabels,reserved]

theorem alphabet_no_fast (values : List V) (bound : Nat) (a v : V) :
    (MaybeEvent.some ⟨.deliverFast,[a,v]⟩) ∉ alphabet values bound := by
  simp [alphabet,criticalLabels,reserved]

/-- Every finite seed-label family admits a global permutation fixing the
null, proposal, and slow-delivery labels, with finitely many auxiliary labels. -/
theorem bounded_seed_labels (values : List V) (allV : ∀ v, v ∈ values)
    (labels : List (MaybeEvent (signature V).EventType)) :
    ∃ e : MaybeEvent (signature V).EventType ≃ MaybeEvent (signature V).EventType,
      (∀ a, Critical a → e.toFun a = a) ∧
      ∀ a ∈ labels, e.toFun a ∈ alphabet values labels.length :=
  bounded_alphabet labels (criticalLabels values) Critical (critical_covered values allV)
    reserved reserved_injective reserved_fresh

/-- info: 'ModalDistribution.LowerBound.FiniteSeedLabels.bounded_seed_labels' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bounded_seed_labels

end ModalDistribution.LowerBound.FiniteSeedLabels
