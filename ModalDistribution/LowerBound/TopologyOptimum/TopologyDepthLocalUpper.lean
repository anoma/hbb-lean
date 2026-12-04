import ModalDistribution.LowerBound.TopologyOptimum.TopologyDepthSynthesis

/-! # The original local protocol attains B+4 for every eligible target

The bound uses the original environment, generic scheduling stability and null
invariance. It does not assume that the correlation ignores delivery labels.
-/

namespace ModalDistribution.LowerBound.TopologyDepth.Synthesis.HBB4CLocal

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (mem_append distinct_symbols backward_of_local local_of_backward)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

def Environment (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : Nat) (M : Mdl P V) : Prop :=
  HBB4.Env (symbols B) M ∧ M.learner = T ∧ corrOf (σ V) M = κ

theorem prefix_backward (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (B : Nat) (ps : List P) (p q : P) (a v : V) {Q : Set P}
    (list : ∀ b, b ∈ ps ↔ b ∈ Q) (hQ : Q ∈ (T a).quorums) :
    BackwardRules
      (HBB4.Local.Hiding.model T κ ∅
        (HBB4.FrozenRecovery.Concrete.Witness.history ps p q a v B)) (symbols B) := by
  let R := HBB4.FrozenRecovery.Concrete.Witness.rounds ps p a v B
  let M := HBB4.Local.Hiding.model T κ ∅ R
  have hb : BackwardRules M (symbols B) :=
    QuorumRounds.backward ps p a v list hQ B _ rfl rfl
  apply backward_of_local
  intro w hw
  rw [HBB4.Local.Hiding.model_correlation T κ B]
  rcases mem_append.mp hw with rfl | hw
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro u h; cases h
    · intro l u h; cases h
    · intro l u n h; cases h
    · intro l u h
      obtain ⟨rfl,rfl⟩ : a = l ∧ v = u := by
        have hs := congrArg Signature.Event.args (MaybeEvent.some.inj h)
        simp at hs
        exact hs
      refine ⟨Q,hQ,fun b hq =>
        ⟨QuorumRounds.event ps p a v (B+2) b,Layers.event_mem _ _ (by omega) ?_,rfl,rfl⟩⟩
      change b ∈ QuorumRounds.actors ps p (B+2)
      rw [QuorumRounds.actors,if_neg (by omega)]
      exact (list b).mpr hq
    · intro l u h; cases h
    · intro u z h; cases h
    · intro l b u z n h; cases h
  · have loc := local_of_backward hb hw
    rw [show corrOf (symbols B).toBase M = κ from HBB4.Local.Hiding.model_correlation ..] at loc
    exact loc

theorem upper (T : Topology (signature V) P) (κ : Correlation (signature V) P) (B : Nat)
    (stable : HBB4.Local.Hiding.EnvStable T κ B)
    (tick : HBB4.Local.Hiding.TickInvariant κ)
    (ps : List P) (allP : ∀ p, p ∈ ps) (vs : List V) (allV : ∀ v, v ∈ vs)
    (seed : ∃ M, Environment T κ B M) :
    Realizable (Environment T κ B) (Within (T := T) (B+4)) := by
  classical
  let all : ∀ v : V, v ∈ (Set.univ : Set V) → v ∈ vs := fun v _ => allV v
  let completion := HBB4.Local.Hiding.completion stable tick ps allP vs all
  let proto := HBB4.Local.localProtocol (symbols B) Set.univ (distinct_symbols B) T κ completion
  have correct := HBB4.Local.localProtocol_correct (symbols B) (distinct_symbols B) T κ completion
  have hide := HBB4.Local.Hiding.hidingCompletion stable tick ps allP vs all completion
  refine ⟨proto,correct,hide,rfl,fun _ hf => hf.1,?_⟩
  intro x
  obtain ⟨p,hp,hne⟩ := x.other
  let qs := ps.filter (fun b => decide (b ∈ x.quorum))
  have list (b : P) : b ∈ qs ↔ b ∈ x.quorum := by simp [qs,allP]
  let H := HBB4.FrozenRecovery.Concrete.Witness.history qs p x.deliverer x.learner x.value B
  let M₀ := HBB4.Local.Hiding.model T κ ∅ H
  have hb : BackwardRules M₀ (symbols B) :=
    prefix_backward T κ B qs p x.deliverer x.learner x.value list x.quorum_ok
  obtain ⟨N,hN⟩ := seed
  have he : proto.env M₀ := ⟨stable N hN.1 hN.2.1 hN.2.2 ∅ H hb
    (fun b _ => HBB4.FrozenRecovery.Concrete.Witness.sequential _ _ _ _ _ _ b),
    rfl,HBB4.Local.Hiding.model_correlation ..⟩
  obtain ⟨M,exec,henv,fair,_,_,live,happy,unique,d,hd,hD,place,only,hon,after,depth⟩ :=
    HBB4.FrozenRecovery.Concrete.Witness.fair_exact_of_prefix qs p x.deliverer x.learner x.value B
      proto hb he list x.quorum_ok hp x.member hne
  exact ⟨M,exec,henv,fair,live,happy,unique,d,hd,hD,place,only,hon,after,Nat.le_of_eq depth⟩

/-- info: 'ModalDistribution.LowerBound.TopologyDepth.Synthesis.HBB4CLocal.upper' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upper

end ModalDistribution.LowerBound.TopologyDepth.Synthesis.HBB4CLocal
