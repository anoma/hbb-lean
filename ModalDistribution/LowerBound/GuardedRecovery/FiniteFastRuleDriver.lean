import ModalDistribution.LowerBound.GuardedRecovery.FiniteRecoveryActionEncoding
import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerFastEchoExecutable

/-! # Executable local action driver

Given the finite permission evaluator, these functions check one tuple,
check a well-formed history, and append one permitted proper action. Label
construction uses Boolean class masks throughout.
-/

namespace ModalDistribution.LowerBound.GuardedLearnerFast.Executable

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature)
open FiniteRecoveryExecutable (H W)
open FiniteRecoveryActionEncoding (FastAction MaskAction enumerateFast enumerate_fast_complete)
open SeedReady.Executable (labelCheck labelCheck_spec)
open GuardedLearner (echoAtom)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P] [DecidableEq P] [DecidableEq V]
local instance : DecidableEq (World P (signature V).EventType) :=
  ExposureSeedFiniteTest.Executable.worldDecidableEq

omit [DecidableEq P] [DecidableEq V] in
theorem encoded_atom_match (cfg : Config P V) (values : List V)
    (matching : ∀ C, cfg.classCode.index C = HBB4.FrozenRecovery.FiniteTags.encode values C)
    (action : FastAction V cfg.ceiling) :
    action.semantic.atom cfg.classCode cfg.tag = action.atom values cfg.tag := by
  cases action with
  | ordinary action =>
    cases action <;>
      simp only [FastAction.semantic,FastAction.atom,MaskAction.fast,MaskAction.atom,
        Action.atom,echoAtom,matching,FiniteRecoveryExecutable.encodeMask_spec]
  | publicEcho v => rfl
  | fast a v => rfl

def stepCheck (F : H P V) (values : List V) (tag ceiling : Nat)
    (permission : P → H P V → FastAction V ceiling → Bool)
    (w : W P V) (past : isHereditarilyTransitive w.time) : Bool :=
  decide (w ∈ F.val.toList) ||
    (values.any fun v => labelCheck w ⟨.propose,[v]⟩) ||
    (w.time.toList.any (fun _ => true) &&
      (enumerateFast values ceiling).any fun action =>
        labelCheck w (action.atom values tag) && permission w.place ⟨w.time,past⟩ action)

theorem stepCheck_spec (cfg : Config P V) (values : List V) (allV : ∀ v, v ∈ values)
    (matching : ∀ C, cfg.classCode.index C = HBB4.FrozenRecovery.FiniteTags.encode values C)
    (permission : P → H P V → FastAction V cfg.ceiling → Bool)
    (permissionSpec : ∀ p H action,
      permission p H action = true ↔ Permitted cfg p H action.semantic)
    (w : W P V) (past : isHereditarilyTransitive w.time) :
    stepCheck cfg.seed values cfg.tag cfg.ceiling permission w past = true ↔ Step cfg w := by
  simp only [stepCheck,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,
    decide_eq_true_eq,mem_toList,labelCheck_spec,and_true]
  constructor
  · rintro ((seed | ⟨v,_,proposal⟩) | ⟨nonempty,action,_,label,permitted⟩)
    · exact .seed seed
    · exact .proposal v proposal
    · exact .late action.semantic
        (label.trans (congrArg MaybeEvent.some (encoded_atom_match cfg values matching action).symm))
        past nonempty ((permissionSpec w.place ⟨w.time,past⟩ action).mp permitted)
  · intro step
    cases step with
    | seed member => exact Or.inl (Or.inl member)
    | proposal v label => exact Or.inl (Or.inr ⟨v,allV v,label⟩)
    | late action label _ nonempty permitted =>
      obtain ⟨encoded,member,equal⟩ := enumerate_fast_complete values allV cfg.ceiling action
      refine Or.inr ⟨nonempty,encoded,member,?_,?_⟩
      · rw [← encoded_atom_match cfg values matching encoded,equal]
        exact label
      · exact (permissionSpec w.place ⟨w.time,past⟩ encoded).mpr (equal.symm ▸ permitted)

def rulesCheck (F : H P V) (values : List V) (tag ceiling : Nat)
    (permission : P → H P V → FastAction V ceiling → Bool) (history : H P V) : Bool :=
  history.val.toList.attach.all fun entry =>
    match entry.val.event with
    | .none => true
    | .some _ => stepCheck F values tag ceiling permission entry.val
        (history.time_hered (mem_toList.mp entry.property))

theorem rulesCheck_spec (cfg : Config P V) (values : List V) (allV : ∀ v, v ∈ values)
    (matching : ∀ C, cfg.classCode.index C = HBB4.FrozenRecovery.FiniteTags.encode values C)
    (permission : P → H P V → FastAction V cfg.ceiling → Bool)
    (permissionSpec : ∀ p H action,
      permission p H action = true ↔ Permitted cfg p H action.semantic)
    (history : H P V) :
    rulesCheck cfg.seed values cfg.tag cfg.ceiling permission history = true ↔ Rules cfg history := by
  simp only [rulesCheck,List.all_eq_true]
  constructor
  · intro test w member E label
    have checked := test ⟨w,mem_toList.mpr member⟩ (List.mem_attach _ _)
    simp only [label] at checked
    exact (stepCheck_spec cfg values allV matching permission permissionSpec w
      (history.time_hered member)).mp checked
  · intro rules entry _
    cases label : entry.val.event with
    | none => rfl
    | some E =>
      exact (stepCheck_spec cfg values allV matching permission permissionSpec entry.val
        (history.time_hered (mem_toList.mp entry.property))).mpr
        (rules entry.val (mem_toList.mp entry.property) E label)

def perform (F : H P V) (values : List V) (tag ceiling : Nat)
    (permission : P → H P V → FastAction V ceiling → Bool)
    (history : H P V) (p : P) (event : (signature V).EventType) : Option (H P V) :=
  if stepCheck F values tag ceiling permission (p,.some event,history.val) history.hered then
    some (HBB4.Stable.Construction.append history p (.some event)) else none

theorem perform_spec (cfg : Config P V) (values : List V) (allV : ∀ v, v ∈ values)
    (matching : ∀ C, cfg.classCode.index C = HBB4.FrozenRecovery.FiniteTags.encode values C)
    (permission : P → H P V → FastAction V cfg.ceiling → Bool)
    (permissionSpec : ∀ p H action,
      permission p H action = true ↔ Permitted cfg p H action.semantic)
    (history : H P V) (p : P) (event : (signature V).EventType) :
    perform cfg.seed values cfg.tag cfg.ceiling permission history p event =
      some (HBB4.Stable.Construction.append history p (.some event)) ↔
      Step cfg (p,.some event,history.val) := by
  simp only [perform]
  split
  · rename_i accepted
    exact ⟨fun _ => (stepCheck_spec cfg values allV matching permission permissionSpec
      (p,.some event,history.val) history.hered).mp accepted,fun _ => rfl⟩
  · rename_i rejected
    constructor
    · intro impossible
      cases impossible
    · intro step
      exact (rejected ((stepCheck_spec cfg values allV matching permission permissionSpec
        (p,.some event,history.val) history.hered).mpr step)).elim

/-- info: 'ModalDistribution.LowerBound.GuardedLearnerFast.Executable.rulesCheck_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rulesCheck_spec

end ModalDistribution.LowerBound.GuardedLearnerFast.Executable
