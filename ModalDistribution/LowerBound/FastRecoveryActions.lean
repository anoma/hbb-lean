import ModalDistribution.LowerBound.FastRecoveryProtocol
import ModalDistribution.LowerBound.FrozenRecoveryTags

/-! # Enumerating every local frozen-recovery action for finite learner/value types -/

namespace ModalDistribution.LowerBound.HBB4.FastRecovery.Concrete

open HBB4.FrozenRecovery

variable {V : Type}

noncomputable def finiteCode (vs : List V) (all : ∀ v, v ∈ vs) : Code V :=
  ⟨FiniteTags.encode vs, FiniteTags.encode_injective vs all⟩

def actions (vs : List V) (r : Nat) : List (Action V r) :=
  let tags := FiniteTags.tags vs
  vs.map Action.echo ++
    vs.flatMap (fun a => vs.flatMap (fun v => (List.finRange (r+2)).map (Action.vote a v))) ++
    vs.flatMap (fun a => vs.map (Action.deliver a)) ++
    vs.flatMap (fun a => vs.map (Action.fast a)) ++
    tags.flatMap (fun C => vs.map (Action.trigger C)) ++
    tags.map Action.seal ++
    tags.flatMap (fun C => vs.map (Action.echoR C)) ++
    tags.flatMap (fun C => vs.map (Action.readyR C))

theorem mem_actions (vs : List V) (all : ∀ v, v ∈ vs) (r : Nat) (a : Action V r) :
    a ∈ actions vs r := by
  have ht (C : Set V) : C ∈ FiniteTags.tags vs := FiniteTags.mem_tags vs all C
  have hr (k : Fin (r+2)) : k ∈ List.finRange (r+2) := List.mem_ofFn.mpr ⟨k, rfl⟩
  cases a <;> simp [actions, List.mem_flatMap, List.mem_map, all, ht, hr]

end ModalDistribution.LowerBound.HBB4.FastRecovery.Concrete
