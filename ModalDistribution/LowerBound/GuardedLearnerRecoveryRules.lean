import ModalDistribution.LowerBound.GuardedLearnerFastRules

/-! # Concrete guarded learner-indexed recovery rules

The seed is an exact finite history, and every class code is supported.
These are the shared guarded learner rules without public echoes or fast
deliveries. `rules_iff` and `fresh_iff` state the correspondence.
-/

namespace ModalDistribution.LowerBound.GuardedLearnerRecovery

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

abbrev Config.toFast (cfg : Config P V) : GuardedLearnerFast.Config P V :=
  ⟨cfg.seed,cfg.topology,cfg.correlation,cfg.budget,cfg.learners,cfg.classCode,cfg.tag,
    cfg.ceiling,cfg.guarded⟩

/-- The shared configuration with this seed history and code, without public
echoes or fast deliveries. -/
abbrev Config.core (cfg : Config P V) : GuardedLearner.Config P V := cfg.toFast.core false

inductive Action (V : Type) (r : Nat) where
  | echo (a v : V)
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
  | .vote a v n => ⟨.vote n.val,[a,v]⟩
  | .deliver a v => ⟨.deliverSlow,[a,v]⟩
  | .trigger C a => ⟨.vote (tag+4*code.index C),[a]⟩
  | .seal C => ⟨.vote (tag+4*code.index C+1),[]⟩
  | .echoR C v => ⟨.vote (tag+4*code.index C+2),[v]⟩
  | .readyR C v => ⟨.vote (tag+4*code.index C+3),[v]⟩

def Action.auxiliary {r : Nat} : Action V r → Prop
  | .deliver _ _ => False
  | _ => True

def Action.core {r : Nat} : Action V r → GuardedLearner.Action V r
  | .echo a v => .echo a v
  | .vote a v n => .vote a v n
  | .deliver a v => .deliver a v
  | .trigger C a => .trigger C a
  | .seal C => .seal C
  | .echoR C v => .echoR C v
  | .readyR C v => .readyR C v

theorem Action.core_atom {r : Nat} (act : Action V r)
    (code : HBB4.FrozenRecovery.Concrete.Code V) (tag : Nat) :
    act.core.atom code.index tag = act.atom code tag := by
  cases act <;> rfl

def Input (H : PreHistory P (signature V).EventType) (v : V) : Prop :=
  PaddedEcho.Proposed H v ∨
    ∃ x y : V, x ≠ y ∧ PaddedEcho.Proposed H x ∧ PaddedEcho.Proposed H y

def Permitted (cfg : Config P V) (p : P) (H : History P (signature V).EventType)
    (act : Action V cfg.ceiling) : Prop :=
  GuardedLearner.Permitted cfg.core p H act.core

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
    Step cfg w ↔ GuardedLearner.Step cfg.core w := by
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
      cases act with
      | publicEcho v => exact nomatch permitted.1
      | fast a v => exact nomatch permitted.1
      | echo a v => exact .late (.echo a v) label past nonempty permitted
      | vote a v n => exact .late (.vote a v n) label past nonempty permitted
      | deliver a v => exact .late (.deliver a v) label past nonempty permitted
      | trigger C a => exact .late (.trigger C a) label past nonempty permitted
      | «seal» C => exact .late (.seal C) label past nonempty permitted
      | echoR C v => exact .late (.echoR C v) label past nonempty permitted
      | readyR C v => exact .late (.readyR C v) label past nonempty permitted

theorem rules_iff (cfg : Config P V) (H : History P (signature V).EventType) :
    Rules cfg H ↔ GuardedLearner.Rules cfg.core H :=
  forall₂_congr fun w _ => forall₂_congr fun _ _ => step_iff cfg w

theorem fresh_iff (cfg : Config P V) : Fresh cfg ↔ GuardedLearner.Fresh cfg.core := by
  refine and_congr Iff.rfl (forall₂_congr fun w _ => ?_)
  constructor
  · intro fresh act auxiliary
    cases act with
    | publicEcho v => exact nomatch auxiliary
    | fast a v => exact nomatch auxiliary
    | echo a v => exact fresh (.echo a v) trivial
    | vote a v n => exact fresh (.vote a v n) trivial
    | deliver a v => exact auxiliary.elim
    | trigger C a => exact fresh (.trigger C a) trivial
    | «seal» C => exact fresh (.seal C) trivial
    | echoR C v => exact fresh (.echoR C v) trivial
    | readyR C v => exact fresh (.readyR C v) trivial
  · intro fresh act auxiliary
    rw [← Action.core_atom]
    exact fresh act.core (by cases act <;> first | trivial | exact auxiliary)

end ModalDistribution.LowerBound.GuardedLearnerRecovery
