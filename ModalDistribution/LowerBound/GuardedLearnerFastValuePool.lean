import ModalDistribution.LowerBound.GuardedLearnerFastSaturation

/-! # Guarded recovery saturation over a finite per-history payload pool

The scheduling theorem in this file does not enumerate the entire value
type. It schedules a finite learner list, a finite list of frozen classes,
and a finite pool of arguments already supplied by the initial history.
The original local permissions and history-dependent guards are unchanged.

This is a scheduling generalization, not yet an infinite-payload compiler:
the imported `Config` still has a finite seed history and a globally injective
class code, and the imported normalization still uses finite anchors.
-/

namespace ModalDistribution.LowerBound.GuardedLearnerFast.ValuePool

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (append mem_append append_mem append_subset)
open HBB4.FrozenRecovery.Concrete.EnvironmentTransfer (ExposureBased)
open Completion FiniteFrontierExtension FiniteContinuationReachability
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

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
theorem ArgumentsIn.normalized {A H : Hist P V} {live : List P} {values : List V}
    (bound : ArgumentsIn H values) : ArgumentsIn (normalized A H live) values :=
  fun w hw E label => bound w (normalized_atom_original hw label) E label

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

theorem grow_arguments
    {cfg : Config P V} {A Old Start H : Hist P V} {live : List P} {values learners : List V}
    {classes : List (Set V)} (anchors : Anchors cfg A)
    (good : Good cfg A Old Start live H) (normal : NormalizedGood cfg A Old Start live H)
    (visible : ∀ w ∈ Old.val, w.place ∈ live → w ∈ Start.val)
    (arguments : ArgumentsIn H values) (names : ∀ a ∈ learners, a ∈ values)
    {p : P} (member : p ∈ live) {act : Action V cfg.ceiling}
    (qualified : Qualified learners classes act) (value : HasValue values act)
    (permission : Permitted cfg p H act) :
    ∃ K, Good cfg A Old Start live K ∧ NormalizedGood cfg A Old Start live K ∧
      ArgumentsIn K values ∧ H.val ⊆ K.val ∧ Present cfg K p act := by
  let J := append H p (.some (act.atom cfg.classCode cfg.tag))
  have oldAuthor : ∀ w ∈ Old.val, w.place = p → w ∈ H.val :=
    fun w hw author => good.subset w (visible w hw (author ▸ member))
  have outside : (p,.some (act.atom cfg.classCode cfg.tag),H.val) ∉ cfg.seed.val := by
    obtain ⟨s,inside,_,notAnchor⟩ := normalized_outside normal member
    intro seed
    exact notAnchor (A.time_subset (anchors.1 _ seed) s inside)
  have rulesJ : Rules cfg J := by
    intro w hw E label
    rcases mem_append.mp hw with rfl | old
    · exact .late act rfl H.hered (normalized_nonempty normal) permission
    · exact good.rules w old E label
  have subHJ : H.val ⊆ J.val := append_subset H p _
  have goodJ : Good cfg A Old Start live J := by
    refine ⟨rulesJ,fun w hw => subHJ w (good.subset w hw),?_,?_,?_,rules_initial anchors rulesJ,?_⟩
    · intro w hw old
      rcases mem_append.mp hw with rfl | prior
      · exact visible _ old member
      · exact good.oldVisible w prior old
    · intro w hw fresh
      rcases mem_append.mp hw with rfl | prior
      · refine ⟨member,?_⟩
        intro v label
        exact (Action.atom_nonproposal act cfg.classCode cfg.tag)
          (congrArg Signature.Event.sym (MaybeEvent.some.inj label))
      · exact good.newOnly w prior fresh
    · intro q
      exact (HiddenObservation.union_append_sequential_iff oldAuthor).trans (good.sequential q)
    · intro w hw seed a v label
      rcases mem_append.mp hw with rfl | prior
      · exact (outside seed).elim
      · exact good.early w prior seed a v label
  have argsJ : ArgumentsIn J values := by
    intro w hw E label v hv
    rcases mem_append.mp hw with rfl | prior
    · have same := MaybeEvent.some.inj label
      exact action_arguments names qualified value v (same.symm ▸ hv)
    · exact arguments w prior E label v hv
  have nonemptyJ : ∃ w, w ∈ J.val := ⟨(p,.some (act.atom cfg.classCode cfg.tag),H.val),append_mem ..⟩
  refine ⟨normalized A J live,normalize_good goodJ nonemptyJ visible,
    ⟨J,goodJ,nonemptyJ,rfl⟩,argsJ.normalized,
    fun w hw => normalized_subset A J live w (subHJ w hw),?_⟩
  exact ⟨(p,.some (act.atom cfg.classCode cfg.tag),H.val),
    normalized_subset A J live _ (append_mem ..),rfl,rfl⟩

/-- A finite action pool suffices for this explicitly restricted saturation.
No list covering every element of `V` is assumed. -/
theorem saturated_on
    (cfg : Config P V) (A Old Start : Hist P V) (live participants : List P)
    (allP : ∀ p, p ∈ participants) (learners values : List V) (classes : List (Set V))
    (names : ∀ a ∈ learners, a ∈ values)
    (anchors : Anchors cfg A) (initial : Good cfg A Old Start live Start)
    (initialArguments : ArgumentsIn Start values) (nonempty : ∃ w, w ∈ Start.val)
    (visible : ∀ w ∈ Old.val, w.place ∈ live → w ∈ Start.val) :
    ∃ H, Good cfg A Old Start live H ∧ NormalizedGood cfg A Old Start live H ∧
      ArgumentsIn H values ∧ SaturatedOn cfg live H learners values classes := by
  classical
  let pairs := participants.flatMap fun p => (actions learners values classes cfg.ceiling).map fun act => (p,act)
  let GoodState := fun H => Good cfg A Old Start live H ∧ NormalizedGood cfg A Old Start live H ∧
    ArgumentsIn H values
  let Enabled := fun H (x : P × Action V cfg.ceiling) =>
    x.1 ∈ live ∧ Qualified learners classes x.2 ∧ HasValue values x.2 ∧ Permitted cfg x.1 H x.2
  obtain ⟨H,⟨good,normal,args⟩,sat⟩ := FiniteSaturation.exists_saturated pairs GoodState
    (fun H x => Present cfg H x.1 x.2) Enabled
    ⟨normalized A Start live,normalize_good initial nonempty visible,
      ⟨Start,initial,nonempty,rfl⟩,initialArguments.normalized⟩ (by
      intro H state x _ enabled _
      obtain ⟨K,good,normal,args,sub,present⟩ := grow_arguments anchors state.1 state.2.1
        visible state.2.2 names enabled.1 enabled.2.1 enabled.2.2.1 enabled.2.2.2
      refine ⟨K,⟨good,normal,args⟩,?_,present⟩
      rintro y ⟨w,inside,author,label⟩
      exact ⟨w,sub w inside,author,label⟩)
  refine ⟨H,good,normal,args,?_⟩
  intro p member act qualified value permission
  apply sat (p,act)
  · exact List.mem_flatMap.mpr ⟨p,allP p,List.mem_map.mpr
      ⟨act,mem_actions qualified value,rfl⟩⟩
  · exact ⟨member,qualified,value,permission⟩

end ModalDistribution.LowerBound.GuardedLearnerFast.ValuePool
