import ModalDistribution.LowerBound.GuardedLearnerFamilyHandoff

/-! # Finite action pools for hereditary-seed recovery

This module enumerates finite learner, full-row and payload pools for the new
family configuration. No globally injective set code or finite seed history
is used. Pool qualification implies the local rule's row qualification when
the selected class list is a sublist by membership of the coded rows.
-/

namespace ModalDistribution.LowerBound.GuardedLearnerFamily.Pool

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append append_mem append_subset)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

abbrev Hist (P V : Type) := History P (signature V).EventType

def Present (cfg : Config P V) (H : Hist P V) (p : P)
    (act : Action V cfg.ceiling) : Prop :=
  ∃ w ∈ H.val, w.place = p ∧ w.event = .some (act.atom cfg.classCode cfg.tag)

def arguments (H : Hist P V) : List V :=
  H.val.toList.flatMap fun w => match w.event with
    | .none => []
    | .some E => E.args

def ArgumentsIn (H : Hist P V) (values : List V) : Prop :=
  ∀ w ∈ H.val, ∀ E, w.event = .some E → ∀ v ∈ E.args, v ∈ values

omit [Nonempty P] in
theorem arguments_cover (H : Hist P V) : ArgumentsIn H (arguments H) := by
  intro w hw E label v hv
  apply List.mem_flatMap.mpr
  refine ⟨w,mem_toList.mpr hw,?_⟩
  change v ∈ (match w.event with | .none => [] | .some E => E.args)
  rwa [label]

omit [Nonempty P] in
theorem ArgumentsIn.mono {H : Hist P V} {values more : List V}
    (bound : ArgumentsIn H values) (sub : ∀ v ∈ values, v ∈ more) : ArgumentsIn H more :=
  fun w hw E label v hv => sub v (bound w hw E label v hv)

omit [Nonempty P] in
theorem ArgumentsIn.sub {H J : Hist P V} {values : List V}
    (bound : ArgumentsIn H values) (sub : J.val ⊆ H.val) : ArgumentsIn J values :=
  fun w hw => bound w (sub w hw)

omit [Nonempty P] in
theorem ArgumentsIn.twice {H : Hist P V} {live : List P} {values : List V}
    (bound : ArgumentsIn H values) : ArgumentsIn (ObservationClosure.twice H live) values :=
  fun w hw E label => bound w (ObservationClosure.twice_atom_original hw label) E label

omit [Nonempty P] in
theorem ArgumentsIn.union {H J : Hist P V} {values : List V}
    (left : ArgumentsIn H values) (right : ArgumentsIn J values) :
    ArgumentsIn (unionHist H J) values := by
  intro w hw
  exact (mem_unionHist.mp hw).elim (left w) (right w)

def Qualified (learners : List V) (classes : List (Set V)) {r : Nat} : Action V r → Prop
  | .echo a _ | .vote a _ _ | .deliver a _ | .fast a _ => a ∈ learners
  | .publicEcho _ => True
  | .trigger C a => C ∈ classes ∧ a ∈ learners
  | .seal C | .echoR C _ | .readyR C _ => C ∈ classes

def HasValue (values : List V) {r : Nat} : Action V r → Prop
  | .echo _ v | .publicEcho v | .vote _ v _ | .deliver _ v | .fast _ v |
      .echoR _ v | .readyR _ v => v ∈ values
  | .trigger _ _ | .seal _ => True

def actions (learners values : List V) (classes : List (Set V)) (r : Nat) : List (Action V r) :=
  learners.flatMap (fun a => values.map (Action.echo a)) ++
    values.map Action.publicEcho ++
    learners.flatMap (fun a => values.map (Action.fast a)) ++
    learners.flatMap (fun a => values.flatMap (fun v => (List.finRange (r+2)).map (Action.vote a v))) ++
    learners.flatMap (fun a => values.map (Action.deliver a)) ++
    classes.flatMap (fun C => learners.map (Action.trigger C)) ++
    classes.map Action.seal ++
    classes.flatMap (fun C => values.map (Action.echoR C)) ++
    classes.flatMap (fun C => values.map (Action.readyR C))

theorem mem_actions {learners values : List V} {classes : List (Set V)} {r : Nat}
    {act : Action V r} (qualified : Qualified learners classes act) (value : HasValue values act) :
    act ∈ actions learners values classes r := by
  have ranks (n : Fin (r+2)) : n ∈ List.finRange (r+2) := List.mem_ofFn.mpr ⟨n,rfl⟩
  cases act <;> simp only [Qualified] at qualified <;> simp only [HasValue] at value
    <;> simp [actions,List.mem_flatMap,List.mem_map, *]

theorem action_arguments {cfg : Config P V} {learners values : List V}
    {classes : List (Set V)} (names : ∀ a ∈ learners, a ∈ values)
    {act : Action V cfg.ceiling} (qualified : Qualified learners classes act)
    (value : HasValue values act) : ∀ v ∈ (act.atom cfg.classCode cfg.tag).args, v ∈ values := by
  cases act with
  | echo a v => have hs := And.intro (names a qualified) value; simp [Action.atom,echoAtom] at hs ⊢; exact hs
  | publicEcho v => simp [Action.atom] at value ⊢; exact value
  | fast a v => have hs := And.intro (names a qualified) value; simp [Action.atom] at hs ⊢; exact hs
  | vote a v n => have hs := And.intro (names a qualified) value; simp [Action.atom] at hs ⊢; exact hs
  | deliver a v => have hs := And.intro (names a qualified) value; simp [Action.atom] at hs ⊢; exact hs
  | trigger C a => have hs := names a qualified.2; simp [Action.atom] at hs ⊢; exact hs
  | «seal» C => simp [Action.atom]
  | echoR C v => simp [Action.atom] at value ⊢; exact value
  | readyR C v => simp [Action.atom] at value ⊢; exact value

def SaturatedOn (cfg : Config P V) (live : List P) (H : Hist P V)
    (learners values : List V) (classes : List (Set V)) : Prop :=
  ∀ p ∈ live, ∀ act : Action V cfg.ceiling,
    Qualified learners classes act → HasValue values act →
    Permitted cfg p H act → Present cfg H p act

def SaturatedValue (cfg : Config P V) (live : List P) (H : Hist P V)
    (learners : List V) (classes : List (Set V)) (v : V) : Prop :=
  SaturatedOn cfg live H learners [v] classes

theorem SaturatedOn.for_value {cfg : Config P V} {live : List P} {H : Hist P V}
    {learners values : List V} {classes : List (Set V)}
    (sat : SaturatedOn cfg live H learners values classes) {v : V} (member : v ∈ values) :
    SaturatedValue cfg live H learners classes v := by
  intro p hp act qualified value permission
  apply sat p hp act qualified _ permission
  cases act <;> simp only [HasValue] at value ⊢
    <;> first | trivial | exact (List.mem_singleton.mp value) ▸ member

theorem qualified_rows {cfg : Config P V} {learners : List V} {classes : List (Set V)}
    (within : ∀ C ∈ classes, C ∈ cfg.classCode.rows) {act : Action V cfg.ceiling}
    (qualified : Qualified learners classes act) : GuardedLearnerFamily.Qualified cfg.classCode act := by
  cases act <;> simp only [Qualified] at qualified
    <;> simp only [GuardedLearnerFamily.Qualified]
    <;> first | trivial | exact within _ qualified | exact within _ qualified.1

end ModalDistribution.LowerBound.GuardedLearnerFamily.Pool
