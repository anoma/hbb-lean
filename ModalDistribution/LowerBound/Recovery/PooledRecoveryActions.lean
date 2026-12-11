import ModalDistribution.LowerBound.Recovery.HeterogeneousPooledProtocol
import ModalDistribution.LowerBound.Recovery.FrozenRecoveryTags

/-! # Coding finite learner pools with unbounded proposed values -/

namespace ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled

variable {V : Type}

def pool (ls : List V) : Set V := fun a => a ∈ ls

/-- Unsupported tags map to zero. Every supported tag has its own positive index. -/
noncomputable def poolCode (ls : List V) : Code V := by
  classical
  let idx (C : Set V) := if C ⊆ pool ls then FiniteTags.encode ls C + 1 else 0
  refine ⟨pool ls,idx,?_⟩
  intro C D hC eq
  by_cases hD : D ⊆ pool ls
  · simp only [idx,ite_eq_left hC,ite_eq_left hD,Nat.add_right_cancel_iff] at eq
    funext a
    by_cases ha : a ∈ ls
    · exact propext (FiniteTags.same_on ls eq ha)
    · exact propext ⟨fun hc => (ha (hC hc)).elim,fun hd => (ha (hD hd)).elim⟩
  · simp [idx,hC,hD] at eq

def actions (ls vs : List V) (r : Nat) : List (Action V r) :=
  let tags := FiniteTags.tags ls
  vs.map Action.echo ++
    ls.flatMap (fun a => vs.flatMap (fun v => (List.finRange (r+2)).map (Action.vote a v))) ++
    ls.flatMap (fun a => vs.map (Action.deliver a)) ++
    ls.flatMap (fun a => vs.map (Action.fast a)) ++
    tags.flatMap (fun C => ls.map (Action.trigger C)) ++
    tags.map Action.seal ++
    tags.flatMap (fun C => vs.map (Action.echoR C)) ++
    tags.flatMap (fun C => vs.map (Action.readyR C))

def HasValue {r : Nat} (vs : List V) : Action V r → Prop
  | .echo v | .vote _ v _ | .deliver _ v | .fast _ v | .echoR _ v | .readyR _ v => v ∈ vs
  | .trigger _ _ | .seal _ => True

theorem mem_actions {code : Code V} {ls vs : List V} (all : ∀ a ∈ code.targets, a ∈ ls)
    {r : Nat} {a : Action V r} (qual : Qualified code a) (hv : HasValue vs a) :
    a ∈ actions ls vs r := by
  have tags (C : Set V) (sub : C ⊆ code.targets) : C ∈ FiniteTags.tags ls :=
    FiniteTags.covers_subset ls C (fun a ha => all a (sub ha))
  have ranks (k : Fin (r+2)) : k ∈ List.finRange (r+2) := List.mem_ofFn.mpr ⟨k,rfl⟩
  cases a <;> simp only [HasValue] at hv <;> simp only [Qualified] at qual
    <;> simp [actions,List.mem_flatMap,List.mem_map, *]

end ModalDistribution.LowerBound.HBB4.FrozenRecovery.Pooled
