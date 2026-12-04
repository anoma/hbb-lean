import ModalDistribution.LowerBound.SyntaxTransport.SelectiveEventAutomorphism

/-! # Payload permutations that leave learner identifiers fixed

Only the payload slot of a proper proposal or proper delivery is renamed.
The learner slot of every delivery, every quorum index, every predicate, and
all auxiliary labels remain unchanged. Equality between a learner identifier
and a payload value imposes no restriction on this event permutation.
-/

namespace ModalDistribution.LowerBound.PayloadEventAutomorphism

open ModalDistribution.Logic ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open SelectiveEventAutomorphism
open scoped Formula PreHistory

variable {P V : Type}

def relabel (f : V → V) : MaybeEvent (signature V).EventType → MaybeEvent (signature V).EventType
  | .some ⟨.propose,[v]⟩ => .some ⟨.propose,[f v]⟩
  | .some ⟨.deliverSlow,[a,v]⟩ => .some ⟨.deliverSlow,[a,f v]⟩
  | .some ⟨.deliverFast,[a,v]⟩ => .some ⟨.deliverFast,[a,f v]⟩
  | e => e

theorem relabel_inverse (f g : V → V) (left : ∀ v, g (f v) = v)
    (e : MaybeEvent (signature V).EventType) : relabel g (relabel f e) = e := by
  cases e with
  | none => rfl
  | some e =>
    cases e with
    | mk symbol args =>
      cases symbol <;> cases args with
      | nil => rfl
      | cons a rest =>
        cases rest with
        | nil => simp only [relabel,left]
        | cons v tail =>
          cases tail <;> simp only [relabel,left]

def iso (f : V ≃ V) : BaseIso V where
  equiv := ⟨relabel f.toFun,relabel f.invFun,
    relabel_inverse f.toFun f.invFun f.left_inv,
    relabel_inverse f.invFun f.toFun f.right_inv⟩
  null_eq := rfl

variable (f : V ≃ V)

@[simp] theorem apply_inverse (v : V) : f.toFun (f.invFun v) = v := f.right_inv v
@[simp] theorem inverse_apply (v : V) : f.invFun (f.toFun v) = v := f.left_inv v

@[simp] theorem relabel_propose (v : V) :
    relabel f.toFun (.some ⟨.propose,[v]⟩) = .some ⟨.propose,[f.toFun v]⟩ := rfl

@[simp] theorem relabel_slow (a v : V) :
    relabel f.toFun (.some ⟨.deliverSlow,[a,v]⟩) = .some ⟨.deliverSlow,[a,f.toFun v]⟩ := rfl

@[simp] theorem relabel_fast (a v : V) :
    relabel f.toFun (.some ⟨.deliverFast,[a,v]⟩) = .some ⟨.deliverFast,[a,f.toFun v]⟩ := rfl

theorem proposal_iff (w : World P (signature V).EventType) (v : V) :
    (world (iso f) w).event = .some ⟨.propose,[f.toFun v]⟩ ↔
      w.event = .some ⟨.propose,[v]⟩ :=
  atom_iff (iso f) w.event ⟨.propose,[v]⟩

theorem slow_iff (w : World P (signature V).EventType) (a v : V) :
    (world (iso f) w).event = .some ⟨.deliverSlow,[a,f.toFun v]⟩ ↔
      w.event = .some ⟨.deliverSlow,[a,v]⟩ :=
  atom_iff (iso f) w.event ⟨.deliverSlow,[a,v]⟩

theorem inverse_proposal_iff (w : World P (signature V).EventType) (v : V) :
    (unworld (iso f) w).event = .some ⟨.propose,[f.invFun v]⟩ ↔
      w.event = .some ⟨.propose,[v]⟩ :=
  atom_iff (inv (iso f)) w.event ⟨.propose,[v]⟩

@[simp] theorem frm_propose (r : Nat) (v : V) :
    frm (iso f) ((symbols r).toBase.propose v) = (symbols r).toBase.propose (f.toFun v) := rfl

@[simp] theorem frm_deliver (r : Nat) (a v : V) :
    frm (iso f) ((symbols r).toBase.deliver a v) = (symbols r).toBase.deliver a (f.toFun v) := rfl

/-- info: 'ModalDistribution.LowerBound.PayloadEventAutomorphism.relabel_inverse' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms relabel_inverse

end ModalDistribution.LowerBound.PayloadEventAutomorphism
