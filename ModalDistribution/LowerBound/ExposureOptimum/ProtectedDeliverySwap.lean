import ModalDistribution.LowerBound.SyntaxTransport.SelectiveEventProtocolTransport
import ModalDistribution.LowerBound.GuardedRecovery.GuardedLearnerFastProtocol

/-! # Removing unprotected slow deliveries by an unused vote-label swap

Two-argument votes at rank `ceiling + 2` are absent from every execution of
the guarded compiler with fresh seeds. Swapping those labels with slow
deliveries of unprotected learners therefore creates no new slow delivery.
All protected slow deliveries, proposals, and null labels remain fixed.
-/

namespace ModalDistribution.LowerBound.ProtectedDeliverySwap

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open SelectiveEventAutomorphism
open scoped Formula PreHistory

variable {P V : Type}

def swapSymbol (keep : Bool) (tag : Nat) : BudgetDepth.Rounds.EventSymbol → BudgetDepth.Rounds.EventSymbol
  | .deliverSlow => if keep then .deliverSlow else .vote tag
  | .vote n => if keep then .vote n else if n = tag then .deliverSlow else .vote n
  | symbol => symbol

theorem swapSymbol_twice (keep : Bool) (tag : Nat) (symbol : BudgetDepth.Rounds.EventSymbol) :
    swapSymbol keep tag (swapSymbol keep tag symbol) = symbol := by
  cases keep <;> cases symbol with
  | vote n =>
    by_cases equal : n = tag
    · subst n
      simp [swapSymbol]
    · simp [swapSymbol,equal]
  | _ => simp [swapSymbol]

def swapLabel (keep : V → Bool) (tag : Nat) :
    MaybeEvent (signature V).EventType → MaybeEvent (signature V).EventType
  | .some ⟨symbol,[a,v]⟩ => .some ⟨swapSymbol (keep a) tag symbol,[a,v]⟩
  | label => label

theorem swapLabel_twice (keep : V → Bool) (tag : Nat) (label : MaybeEvent (signature V).EventType) :
    swapLabel keep tag (swapLabel keep tag label) = label := by
  cases label with
  | none => rfl
  | some event =>
    rcases event with ⟨symbol,args⟩
    cases args with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => rfl
      | cons v tail =>
        cases tail with
        | nil => simp only [swapLabel,swapSymbol_twice]
        | cons b tail => rfl

def iso (keep : V → Bool) (tag : Nat) : Iso V (fun a => keep a = true) where
  equiv := ⟨swapLabel keep tag,swapLabel keep tag,swapLabel_twice keep tag,swapLabel_twice keep tag⟩
  critical := by
    intro label critical
    cases label with
    | none => rfl
    | some event =>
      rcases event with ⟨symbol,args⟩
      cases symbol <;> cases args with
      | nil => cases critical
      | cons a rest =>
        cases rest with
        | nil => simp_all [Critical,swapLabel]
        | cons v tail =>
          cases tail with
          | nil => simp_all [Critical,swapLabel,swapSymbol] <;> exact if_pos critical
          | cons b tail => cases critical

theorem slow_to_vote (keep : V → Bool) (tag : Nat) {a : V} (unprotected : keep a = false) (v : V) :
    swapLabel keep tag (.some ⟨.deliverSlow,[a,v]⟩) = .some ⟨.vote tag,[a,v]⟩ := by
  simp [swapLabel,swapSymbol,unprotected]

theorem rules_no_reserved_vote [Nonempty P] (cfg : GuardedLearnerFast.Config P V)
    (fresh : GuardedLearnerFast.Fresh cfg)
    {H : History P (signature V).EventType} (rules : GuardedLearnerFast.Rules cfg H)
    {w : World P (signature V).EventType} (member : w ∈ H.val) (a v : V) :
    w.event ≠ .some ⟨.vote (cfg.ceiling+2),[a,v]⟩ := by
  intro label
  cases rules w member _ label with
  | seed early => exact fresh.1 w early a v (cfg.ceiling+2) label
  | proposal u proposal => cases label.symm.trans proposal
  | late action actionLabel _ _ _ =>
    have equal := MaybeEvent.some.inj (actionLabel.symm.trans label)
    cases action with
    | vote b u n =>
      have rank : n.val = cfg.ceiling+2 := by
        exact BudgetDepth.Rounds.EventSymbol.vote.inj (congrArg Signature.Event.sym equal)
      have bound := n.isLt
      omega
    | _ => simp_all [GuardedLearnerFast.Action.atom,GuardedLearner.echoAtom]

variable [Nonempty P]

def NoVote (Proto : Protocol (signature V) P (symbols 0).toBase) (tag : Nat) : Prop :=
  ∀ M ∈ Proto.executions, ∀ w ∈ M.history.val, ∀ a v : V,
    w.event ≠ .some ⟨.vote tag,[a,v]⟩

theorem transformed_slow_protected (keep : V → Bool) (tag : Nat)
    (Proto : Protocol (signature V) P (symbols 0).toBase) (absent : NoVote Proto tag)
    {M : Model (signature V) P}
    (execution : M ∈ (SelectiveEventProtocolTransport.protocol (iso keep tag) Proto).executions)
    {w : World P (signature V).EventType} (member : w ∈ M.history.val) {a v : V}
    (label : w.event = .some ⟨.deliverSlow,[a,v]⟩) : keep a = true := by
  cases keepA : keep a with
  | true => rfl
  | false =>
    have prior := (SelectiveEventProtocolTransport.mem_unworld_iff (iso keep tag) M.history.val w).mpr member
    have oldLabel : (unworld (iso keep tag).toBaseIso w).event = .some ⟨.vote tag,[a,v]⟩ := by
      change swapLabel keep tag w.event = _
      rw [label,slow_to_vote keep tag keepA]
    exact (absent (inverseModel (iso keep tag).toBaseIso M) execution _ prior a v oldLabel).elim

theorem correctOn (keep : V → Bool) (tag : Nat)
    (Proto : Protocol (signature V) P (symbols 0).toBase) (absent : NoVote Proto tag)
    (correct : HBB4.Local.CorrectOn Proto (fun a => keep a = true)) :
    HBB4.Local.CorrectOn (SelectiveEventProtocolTransport.protocol (iso keep tag) Proto)
      (fun a => keep a = true) := by
  apply SelectiveEventProtocolTransport.correctOn (iso keep tag) Proto correct
  intro M execution a v delivery
  obtain ⟨w,member,label⟩ := delivery
  exact transformed_slow_protected keep tag Proto absent execution member (ofEvent_iff.mp label).1

theorem compiler_noVote [DecidableEq P] {cfg : GuardedLearnerFast.Config P V}
    {A : History P (signature V).EventType} {participants : List P} {learners : List V}
    (assumptions : GuardedLearnerFast.Assumptions cfg A participants learners) :
    NoVote (GuardedLearnerFast.protocol assumptions) (cfg.ceiling+2) := by
  intro M execution w member a v
  exact rules_no_reserved_vote cfg assumptions.fresh execution member a v

/-- info: 'ModalDistribution.LowerBound.ProtectedDeliverySwap.correctOn'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correctOn

end ModalDistribution.LowerBound.ProtectedDeliverySwap
