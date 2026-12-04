import ModalDistribution.LowerBound.GuardedLearnerRules

/-! # Public fast and guarded learner-indexed recovery rules

The seed is an exact finite history, and every class code is supported.
These are the shared guarded learner rules with public echoes and fast
deliveries present. `rules_iff` and `fresh_iff` state the correspondence.
-/

namespace ModalDistribution.LowerBound.GuardedLearnerFast

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.FrozenRecovery.Concrete (View view Matches signs Seen Own Cert)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

abbrev Hist (P V : Type) := History P (signature V).EventType

structure Config (P V : Type) [Nonempty P] where
  seed : History P (signature V).EventType
  topology : Topology (signature V) P
  correlation : Correlation (signature V) P
  budget : V → Nat
  learners : Set V
  classCode : HBB4.FrozenRecovery.Concrete.Code V
  tag : Nat
  ceiling : Nat
  guarded : History P (signature V).EventType → V → V → Prop

/-- The shared configuration with this seed history and code. The flag
`fast` selects whether public echoes and fast deliveries are present. -/
abbrev Config.core (cfg : Config P V) (fast : Bool) : GuardedLearner.Config P V where
  seed := SeedFamily.ofHistory cfg.seed
  topology := cfg.topology
  correlation := cfg.correlation
  budget := cfg.budget
  learners := cfg.learners
  rows := Set.univ
  index := cfg.classCode.index
  injective := fun _ same => cfg.classCode.injective same
  tag := cfg.tag
  ceiling := cfg.ceiling
  guarded := cfg.guarded
  fast := fast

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

def echoAtom (a v : V) : (signature V).EventType := ⟨.echo,[a,v]⟩

def Action.atom {r : Nat} (act : Action V r)
    (code : HBB4.FrozenRecovery.Concrete.Code V) (tag : Nat) : (signature V).EventType :=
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

def Action.core {r : Nat} : Action V r → GuardedLearner.Action V r
  | .echo a v => .echo a v
  | .publicEcho v => .publicEcho v
  | .fast a v => .fast a v
  | .vote a v n => .vote a v n
  | .deliver a v => .deliver a v
  | .trigger C a => .trigger C a
  | .seal C => .seal C
  | .echoR C v => .echoR C v
  | .readyR C v => .readyR C v

def Action.ofCore {r : Nat} : GuardedLearner.Action V r → Action V r
  | .echo a v => .echo a v
  | .publicEcho v => .publicEcho v
  | .fast a v => .fast a v
  | .vote a v n => .vote a v n
  | .deliver a v => .deliver a v
  | .trigger C a => .trigger C a
  | .seal C => .seal C
  | .echoR C v => .echoR C v
  | .readyR C v => .readyR C v

@[simp] theorem Action.ofCore_core {r : Nat} (act : Action V r) : Action.ofCore act.core = act := by
  cases act <;> rfl

@[simp] theorem Action.core_ofCore {r : Nat} (act : GuardedLearner.Action V r) :
    (Action.ofCore act).core = act := by
  cases act <;> rfl

theorem Action.core_atom {r : Nat} (act : Action V r)
    (code : HBB4.FrozenRecovery.Concrete.Code V) (tag : Nat) :
    act.core.atom code.index tag = act.atom code tag := by
  cases act <;> rfl

theorem Action.core_auxiliary {r : Nat} (act : Action V r) :
    act.core.auxiliary true ↔ act.auxiliary := by
  cases act <;> simp [Action.core,Action.auxiliary,GuardedLearner.Action.auxiliary]

def Permitted (cfg : Config P V) (p : P) (H : History P (signature V).EventType)
    (act : Action V cfg.ceiling) : Prop :=
  GuardedLearner.Permitted (cfg.core true) p H act.core

inductive Step (cfg : Config P V) (w : World P (signature V).EventType) : Prop
  | seed (member : w ∈ cfg.seed.val)
  | proposal (v : V) (label : w.event = .some ⟨.propose,[v]⟩)
  | late (act : Action V cfg.ceiling) (label : w.event = .some (act.atom cfg.classCode cfg.tag))
      (past : isHereditarilyTransitive w.time)
      (nonempty : ∃ e, e ∈ w.time)
      (permitted : Permitted cfg w.place ⟨w.time,past⟩ act)

def Rules (cfg : Config P V) (H : History P (signature V).EventType) : Prop :=
  ∀ w ∈ H.val, ∀ E, w.event = .some E → Step cfg w

def Fresh (cfg : Config P V) : Prop :=
  (∀ w ∈ cfg.seed.val, ∀ a v n, w.event ≠ .some ⟨.vote n,[a,v]⟩) ∧
  ∀ w ∈ cfg.seed.val, ∀ act : Action V cfg.ceiling,
    act.auxiliary → w.event ≠ .some (act.atom cfg.classCode cfg.tag)

theorem step_iff (cfg : Config P V) (w : World P (signature V).EventType) :
    Step cfg w ↔ GuardedLearner.Step (cfg.core true) w := by
  constructor
  · intro step
    cases step with
    | seed member => exact .seed member
    | proposal v label => exact .proposal v label
    | late act label past nonempty permitted =>
      exact .late act.core ((act.core_atom cfg.classCode cfg.tag).symm ▸ label) past nonempty
        (by cases act <;> trivial) permitted
  · intro step
    cases step with
    | seed member => exact .seed member
    | proposal v label => exact .proposal v label
    | late act label past nonempty _ permitted =>
      refine .late (Action.ofCore act) ?_ past nonempty (by simpa [Permitted] using permitted)
      rw [← Action.core_atom,Action.core_ofCore]
      exact label

theorem rules_iff (cfg : Config P V) (H : History P (signature V).EventType) :
    Rules cfg H ↔ GuardedLearner.Rules (cfg.core true) H :=
  forall₂_congr fun w _ => forall₂_congr fun _ _ => step_iff cfg w

theorem fresh_iff (cfg : Config P V) : Fresh cfg ↔ GuardedLearner.Fresh (cfg.core true) := by
  refine and_congr Iff.rfl (forall₂_congr fun w _ => ?_)
  constructor
  · intro fresh act auxiliary
    have result := fresh (Action.ofCore act)
      ((Action.ofCore act).core_auxiliary.mp (by rw [Action.core_ofCore]; exact auxiliary))
    rwa [← Action.core_atom,Action.core_ofCore] at result
  · intro fresh act auxiliary
    rw [← Action.core_atom]
    exact fresh act.core (act.core_auxiliary.mpr auxiliary)

end ModalDistribution.LowerBound.GuardedLearnerFast
