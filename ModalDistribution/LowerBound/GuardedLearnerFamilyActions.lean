import ModalDistribution.LowerBound.FiniteExposureRowCode
import ModalDistribution.LowerBound.GuardedLearnerFastRules

/-! # Recovery actions with a finite range of full row codes

Recovery actions may use only rows listed by `FiniteExposureRows.Code`.
The event-label injectivity theorem states and uses this premise. Public and
private echo, proposal, delivery, learner and payload labels retain their
original meanings. `Action.toFast` gives an exact label-preserving bridge to
the old action syntax whenever an old global code is available.
-/

namespace ModalDistribution.LowerBound.GuardedLearnerFamily

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature)
open FiniteExposureRows (Code)

variable {V : Type}

inductive Action (V : Type) (r : Nat) where
  | echo (a v : V)
  | publicEcho (v : V)
  | fast (a v : V)
  | vote (a v : V) (n : Fin (r+2))
  | deliver (a v : V)
  | trigger (C : Set V) (a : V)
  | seal (C : Set V)
  | echoR (C : Set V) (v : V)
  | readyR (C : Set V) (v : V)

def Qualified {r : Nat} (code : Code V) : Action V r → Prop
  | .trigger C _ | .seal C | .echoR C _ | .readyR C _ => C ∈ code.rows
  | _ => True

abbrev IndexedAction (code : Code V) (r : Nat) := {act : Action V r // Qualified code act}

def echoAtom (a v : V) : (signature V).EventType := ⟨.echo,[a,v]⟩

def Action.atom {r : Nat} (act : Action V r) (code : Code V) (tag : Nat) :
    (signature V).EventType :=
  match act with
  | .echo a v => echoAtom a v
  | .publicEcho v => ⟨.echo,[v]⟩
  | .fast a v => ⟨.deliverFast,[a,v]⟩
  | .vote a v n => ⟨.vote n.val,[a,v]⟩
  | .deliver a v => ⟨.deliverSlow,[a,v]⟩
  | .trigger C a => ⟨.vote (tag+4*code.index C),[a]⟩
  | .seal C => ⟨.vote (tag+4*code.index C+1),[]⟩
  | .echoR C v => ⟨.vote (tag+4*code.index C+2),[v]⟩
  | .readyR C v => ⟨.vote (tag+4*code.index C+3),[v]⟩

def Action.auxiliary {r : Nat} : Action V r → Prop
  | .deliver _ _ | .fast _ _ => False
  | _ => True

theorem Action.atom_nonproposal {r : Nat} (act : Action V r) (code : Code V) (tag : Nat) :
    (act.atom code tag).sym ≠ .propose := by
  cases act <;> simp [Action.atom,echoAtom]

/-- One qualified source action suffices: no unsupported action can alias
its row label. Unsupported actions are never admitted by the local rules. -/
theorem Action.atom_injective {r : Nat} (code : Code V) (tag : Nat)
    {a b : Action V r} (qualified : Qualified code a)
    (same : a.atom code tag = b.atom code tag) : a = b := by
  cases a <;> cases b <;> simp only [Qualified] at qualified
    <;> simp_all [Action.atom,echoAtom,Fin.ext_iff]
  all_goals first
    | have he := BudgetDepth.Rounds.EventSymbol.vote.inj same.1
    | have he := BudgetDepth.Rounds.EventSymbol.vote.inj same
  all_goals first | exact he | exact code.injective qualified (by omega) | omega

theorem indexed_atom_injective {r : Nat} (code : Code V) (tag : Nat)
    {a b : IndexedAction code r} (same : a.val.atom code tag = b.val.atom code tag) : a = b :=
  Subtype.ext (Action.atom_injective code tag a.property same)

def Action.toFast {r : Nat} : Action V r → GuardedLearnerFast.Action V r
  | .echo a v => .echo a v
  | .publicEcho v => .publicEcho v
  | .fast a v => .fast a v
  | .vote a v n => .vote a v n
  | .deliver a v => .deliver a v
  | .trigger C a => .trigger C a
  | .seal C => .seal C
  | .echoR C v => .echoR C v
  | .readyR C v => .readyR C v

def Action.ofFast {r : Nat} : GuardedLearnerFast.Action V r → Action V r
  | .echo a v => .echo a v
  | .publicEcho v => .publicEcho v
  | .fast a v => .fast a v
  | .vote a v n => .vote a v n
  | .deliver a v => .deliver a v
  | .trigger C a => .trigger C a
  | .seal C => .seal C
  | .echoR C v => .echoR C v
  | .readyR C v => .readyR C v

@[simp] theorem Action.ofFast_toFast {r : Nat} (a : Action V r) :
    Action.ofFast a.toFast = a := by cases a <;> rfl

@[simp] theorem Action.toFast_ofFast {r : Nat} (a : GuardedLearnerFast.Action V r) :
    (Action.ofFast a).toFast = a := by cases a <;> rfl

theorem Action.toFast_injective {r : Nat} {a b : Action V r}
    (same : a.toFast = b.toFast) : a = b := by
  simpa using congrArg Action.ofFast same

@[simp] theorem Action.atom_ofConcrete {r : Nat} (a : Action V r)
    (rows : List (Set V)) (code : HBB4.FrozenRecovery.Concrete.Code V) (tag : Nat) :
    a.atom (Code.ofConcrete rows code) tag = a.toFast.atom code tag := by
  cases a <;> rfl

/-- Changing proof fields or the supported list does not change an event
label when the numerical row codes agree. Qualification is a separate premise. -/
theorem Action.atom_congr {r : Nat} (a : Action V r) {left right : Code V}
    (same : left.index = right.index) (tag : Nat) : a.atom left tag = a.atom right tag := by
  cases a <;> simp [Action.atom,same]

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerFamily.Action.atom_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Action.atom_injective

end ModalDistribution.LowerBound.GuardedLearnerFamily
