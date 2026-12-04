import ModalDistribution.LowerBound.GuardedLearnerFastInitial
import ModalDistribution.LowerBound.FiniteSaturation

/-! # Finite saturation with normalization after each new action

The guard need not remain true after an arbitrary single action. Every
candidate state ends in two fresh common-view null layers. Progress is
measured only by the finite set of participant/action pairs already present.
-/

namespace ModalDistribution.LowerBound.GuardedLearnerFast.Completion

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.FrozenRecovery
open HBB4.Stable.Construction (append mem_append append_mem append_subset)
open FiniteFrontierExtension FiniteContinuationReachability
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

def actions (values : List V) (r : Nat) : List (Action V r) :=
  let tags := FiniteTags.tags values
  values.flatMap (fun a => values.map (Action.echo a)) ++
    values.map Action.publicEcho ++
    values.flatMap (fun a => values.map (Action.fast a)) ++
    values.flatMap (fun a => values.flatMap (fun v => (List.finRange (r+2)).map (Action.vote a v))) ++
    values.flatMap (fun a => values.map (Action.deliver a)) ++
    tags.flatMap (fun C => values.map (Action.trigger C)) ++
    tags.map Action.seal ++
    tags.flatMap (fun C => values.map (Action.echoR C)) ++
    tags.flatMap (fun C => values.map (Action.readyR C))

theorem mem_actions (values : List V) (allV : ∀ v, v ∈ values) (r : Nat) (a : Action V r) :
    a ∈ actions values r := by
  have tags (C : Set V) : C ∈ FiniteTags.tags values := FiniteTags.mem_tags values allV C
  have ranks (n : Fin (r+2)) : n ∈ List.finRange (r+2) := List.mem_ofFn.mpr ⟨n,rfl⟩
  cases a <;> simp [actions,List.mem_flatMap,List.mem_map,allV,tags,ranks]

def Present (cfg : Config P V) (H : Hist P V) (p : P) (act : Action V cfg.ceiling) : Prop :=
  ∃ w ∈ H.val, w.place = p ∧ w.event = .some (act.atom cfg.classCode cfg.tag)

def Saturated (cfg : Config P V) (live : List P) (H : Hist P V) : Prop :=
  ∀ p ∈ live, ∀ act : Action V cfg.ceiling, Permitted cfg p H act → Present cfg H p act

theorem normalized_nonempty {cfg : Config P V} {A Old Start H : Hist P V} {live : List P}
    (normal : NormalizedGood cfg A Old Start live H) : ∃ w, w ∈ H.val := by
  obtain ⟨G,_,⟨w,member⟩,rfl⟩ := normal
  exact ⟨w,normalized_subset A G live w member⟩

theorem normalized_outside {cfg : Config P V} {A Old Start H : Hist P V} {live : List P}
    (normal : NormalizedGood cfg A Old Start live H) {p : P} (member : p ∈ live) :
    FiniteFrontierExtension.HasOutside A H p := by
  obtain ⟨G,_,nonempty,rfl⟩ := normal
  exact ⟨ObservationClosure.tick (rebase A G) p,
    ObservationClosure.subset_layer _ live _ (ObservationClosure.tick_mem member),rfl,
    rebase_fresh A G nonempty p⟩

theorem grow
    {cfg : Config P V} {A Old Start H : Hist P V} {live : List P}
    (anchors : Anchors cfg A) (good : Good cfg A Old Start live H)
    (normal : NormalizedGood cfg A Old Start live H)
    (visible : ∀ w ∈ Old.val, w.place ∈ live → w ∈ Start.val)
    {p : P} (member : p ∈ live) {act : Action V cfg.ceiling}
    (permission : Permitted cfg p H act) :
    ∃ K, Good cfg A Old Start live K ∧ NormalizedGood cfg A Old Start live K ∧
      H.val ⊆ K.val ∧ Present cfg K p act := by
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
  have nonemptyJ : ∃ w, w ∈ J.val := ⟨(p,.some (act.atom cfg.classCode cfg.tag),H.val),append_mem ..⟩
  refine ⟨normalized A J live,normalize_good goodJ nonemptyJ visible,
    ⟨J,goodJ,nonemptyJ,rfl⟩,fun w hw => normalized_subset A J live w (subHJ w hw),?_⟩
  exact ⟨(p,.some (act.atom cfg.classCode cfg.tag),H.val),
    normalized_subset A J live _ (append_mem ..),rfl,rfl⟩

theorem saturated
    (cfg : Config P V) (A Old Start : Hist P V) (live participants : List P)
    (allP : ∀ p, p ∈ participants) (values : List V) (allV : ∀ v, v ∈ values)
    (anchors : Anchors cfg A) (initial : Good cfg A Old Start live Start)
    (nonempty : ∃ w, w ∈ Start.val)
    (visible : ∀ w ∈ Old.val, w.place ∈ live → w ∈ Start.val) :
    ∃ H, Good cfg A Old Start live H ∧ NormalizedGood cfg A Old Start live H ∧ Saturated cfg live H := by
  classical
  let pairs := participants.flatMap fun p => (actions values cfg.ceiling).map fun act => (p,act)
  let GoodState := fun H => Good cfg A Old Start live H ∧ NormalizedGood cfg A Old Start live H
  let Enabled := fun H (x : P × Action V cfg.ceiling) => x.1 ∈ live ∧ Permitted cfg x.1 H x.2
  obtain ⟨H,⟨good,normal⟩,sat⟩ := FiniteSaturation.exists_saturated pairs GoodState
    (fun H x => Present cfg H x.1 x.2) Enabled
    ⟨normalized A Start live,normalize_good initial nonempty visible,Start,initial,nonempty,rfl⟩ (by
      intro H state x _ enabled _
      obtain ⟨K,good,normal,sub,present⟩ := grow anchors state.1 state.2 visible enabled.1 enabled.2
      refine ⟨K,⟨good,normal⟩,?_,present⟩
      rintro y ⟨w,inside,author,label⟩
      exact ⟨w,sub w inside,author,label⟩)
  refine ⟨H,good,normal,?_⟩
  intro p member act permission
  apply sat (p,act)
  · exact List.mem_flatMap.mpr ⟨p,allP p,List.mem_map.mpr ⟨act,mem_actions values allV _ act,rfl⟩⟩
  · exact ⟨member,permission⟩

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerFast.Completion.saturated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms saturated

end ModalDistribution.LowerBound.GuardedLearnerFast.Completion
