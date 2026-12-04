import ModalDistribution.LowerBound.SeedSearch.SeedProtectedOptimumBounds

/-! # Scoring selected payloads in an unchanged ambient protocol

Only the target quantifier below is restricted. The protocol still permits
free proposals of every ambient value and satisfies the original correctness,
hiding-completion and network contracts in the original environment. This
definition does not impose an `Inputs` restriction on executions.
-/

namespace ModalDistribution.LowerBound.SelectedPayloadDepth

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open TopologyDepth.Synthesis (Target Within)

variable {P V : Type} [Nonempty P]

def RealizableOn (T : Topology (signature V) P) (E : Model (signature V) P → Prop)
    (learners payloads : List V) (cap : Nat) : Prop :=
  ∃ Proto : Protocol (signature V) P (symbols 0).toBase,
    HBB4.Local.CorrectOn Proto (fun a => a ∈ learners) ∧
    Proto.HidingCompletion ∧ Proto.env = E ∧
    (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
    ∀ x : Target T, x.learner ∈ learners → x.value ∈ payloads →
      ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within cap x M

theorem of_full (T : Topology (signature V) P) (E : Model (signature V) P → Prop)
    (learners payloads : List V) {cap : Nat}
    (full : SeedProtectedOptimum.RealizableOn T E learners cap) :
    RealizableOn T E learners payloads cap := by
  obtain ⟨Proto,correct,hidden,environment,network,targets⟩ := full
  exact ⟨Proto,correct,hidden,environment,network,fun x member _ => targets x member⟩

theorem iff_full (T : Topology (signature V) P) (E : Model (signature V) P → Prop)
    (learners payloads : List V) (allV : ∀ v, v ∈ payloads) (cap : Nat) :
    RealizableOn T E learners payloads cap ↔ SeedProtectedOptimum.RealizableOn T E learners cap := by
  constructor
  · rintro ⟨Proto,correct,hidden,environment,network,targets⟩
    exact ⟨Proto,correct,hidden,environment,network,fun x member => targets x member (allV _)⟩
  · exact of_full T E learners payloads

theorem learners_mono (T : Topology (signature V) P) (E : Model (signature V) P → Prop)
    (learners more payloads : List V) (included : ∀ a ∈ learners, a ∈ more) {cap : Nat}
    (realized : RealizableOn T E more payloads cap) : RealizableOn T E learners payloads cap := by
  obtain ⟨Proto,correct,hidden,environment,network,targets⟩ := realized
  exact ⟨Proto,⟨correct.1,
    fun M hx he hf a v member => correct.2.1 M hx he hf a v (included a member),
    fun M hx he hf a b v member => correct.2.2 M hx he hf a b v (included b member)⟩,
    hidden,environment,network,fun x member value => targets x (included x.learner member) value⟩

theorem payloads_mono (T : Topology (signature V) P) (E : Model (signature V) P → Prop)
    (learners payloads more : List V) (included : ∀ v ∈ payloads, v ∈ more) {cap : Nat}
    (realized : RealizableOn T E learners more cap) : RealizableOn T E learners payloads cap := by
  obtain ⟨Proto,correct,hidden,environment,network,targets⟩ := realized
  exact ⟨Proto,correct,hidden,environment,network,
    fun x member value => targets x member (included x.value value)⟩

theorem lower_two (T : Topology (signature V) P) (E : Model (signature V) P → Prop)
    (learners payloads : List V) {cap : Nat} (realized : RealizableOn T E learners payloads cap)
    (targetExists : ∃ x : Target T, x.learner ∈ learners ∧ x.value ∈ payloads) : 2 ≤ cap := by
  obtain ⟨x,learner,payload⟩ := targetExists
  obtain ⟨_,_,_,_,_,targets⟩ := realized
  obtain ⟨_,_,_,_,within⟩ := targets x learner payload
  obtain ⟨_,_,_,d,_,_,_,_,_,after,depth⟩ := within
  exact Nat.le_trans (TopologyDepth.after_lower after) depth

/-- info: 'ModalDistribution.LowerBound.SelectedPayloadDepth.iff_full' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms iff_full

end ModalDistribution.LowerBound.SelectedPayloadDepth
