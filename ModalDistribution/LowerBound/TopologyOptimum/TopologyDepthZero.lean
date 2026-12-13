import ModalDistribution.LowerBound.TopologyOptimum.TopologyDepthExposure

/-! # The per-instance optimum with zero budget

On finite stable instances, a nonvacuous optimum belongs to {2,3,4}.
The least passing reply-table test selects the exact number. The star attains
two for constant total correlation, and two-out-of-three has optimum four.
-/

namespace ModalDistribution.LowerBound.TopologyDepth.Synthesis.Zero

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds (signature symbols)
open HBB4.Stable.Construction (mem_append distinct_symbols backward_of_local local_of_backward)
open scoped Formula PreHistory
variable {P V : Type} [Nonempty P]

def Environment (T : Topology (signature V) P) (κ : Correlation (signature V) P) (M : Mdl P V) : Prop :=
  HBB4.Env (symbols 0) M ∧ M.learner = T ∧ corrOf (σ V) M = κ

theorem prefix_backward (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (ps : List P) (p q : P) (a v : V) {Q : Set P} (list : ∀ b, b ∈ ps ↔ b ∈ Q)
    (hQ : Q ∈ (T a).quorums) :
    BackwardRules
      (HBB4.Local.Hiding.model T κ ∅ (HBB4.FrozenRecovery.Concrete.Witness.history ps p q a v 0))
      (symbols 0) := by
  let R := HBB4.FrozenRecovery.Concrete.Witness.rounds ps p a v 0
  let M := HBB4.Local.Hiding.model T κ ∅ R
  have hb : BackwardRules M (symbols 0) :=
    QuorumRounds.backward ps p a v list hQ 0 _ rfl rfl
  apply backward_of_local
  intro w hw
  rw [HBB4.Local.Hiding.model_correlation T κ 0]
  rcases mem_append.mp hw with rfl | hw
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro u h; cases h
    · intro l u h; cases h
    · intro l u n h; cases h
    · intro l u h
      obtain ⟨rfl,rfl⟩ : a = l ∧ v = u := by
        have hs := congrArg Signature.Event.args (MaybeEvent.some.inj h); simp at hs; exact hs
      refine ⟨Q,hQ,fun b hq => ⟨QuorumRounds.event ps p a v 2 b,Layers.event_mem _ _ (by decide) ?_,rfl,rfl⟩⟩
      change b ∈ QuorumRounds.actors ps p 2
      rw [QuorumRounds.actors,ite_eq_right (by decide)]
      exact (list b).mpr hq
    · intro l u h; cases h
    · intro u z h; cases h
    · intro l b u z n h; cases h
  · have loc := local_of_backward hb hw
    rw [show corrOf (symbols 0).toBase M = κ from HBB4.Local.Hiding.model_correlation ..] at loc
    exact loc

theorem upper (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (stable : HBB4.Local.Hiding.EnvStable T κ 0) (tick : HBB4.Local.Hiding.TickInvariant κ)
    (ps : List P) (allP : ∀ p, p ∈ ps) (vs : List V) (allV : ∀ v, v ∈ vs)
    (seed : ∃ M, Environment T κ M) : Realizable (Environment T κ) (Within (T := T) 4) := by
  classical
  let all : ∀ v : V, v ∈ (Set.univ : Set V) → v ∈ vs := fun v _ => allV v
  let completion := HBB4.Local.Hiding.completion stable tick ps allP vs all
  let proto := HBB4.Local.localProtocol (symbols 0) Set.univ (distinct_symbols 0) T κ completion
  have correct := HBB4.Local.localProtocol_correct (symbols 0) (distinct_symbols 0) T κ completion
  have hide := HBB4.Local.Hiding.hidingCompletion stable tick ps allP vs all completion
  refine ⟨proto,correct,hide,rfl,fun _ hf => hf.1,?_⟩
  intro x
  obtain ⟨p,hp,hne⟩ := x.other
  let qs := ps.filter (fun b => decide (b ∈ x.quorum))
  have list (b : P) : b ∈ qs ↔ b ∈ x.quorum := by simp [qs,allP]
  let H := HBB4.FrozenRecovery.Concrete.Witness.history qs p x.deliverer x.learner x.value 0
  let M₀ := HBB4.Local.Hiding.model T κ ∅ H
  have hb : BackwardRules M₀ (symbols 0) := prefix_backward T κ qs p x.deliverer x.learner x.value list x.quorum_ok
  obtain ⟨N,hN⟩ := seed
  have he : proto.env M₀ := ⟨stable N hN.1 hN.2.1 hN.2.2 ∅ H hb
    (fun b _ => HBB4.FrozenRecovery.Concrete.Witness.sequential _ _ _ _ _ _ b),
    rfl,HBB4.Local.Hiding.model_correlation ..⟩
  obtain ⟨M,exec,henv,fair,_,_,live,happy,unique,d,hd,hD,place,only,hon,after,depth⟩ :=
    HBB4.FrozenRecovery.Concrete.Witness.fair_exact_of_prefix qs p x.deliverer x.learner x.value 0
      proto hb he list x.quorum_ok hp x.member hne
  exact ⟨M,exec,henv,fair,live,happy,unique,d,hd,hD,place,only,hon,after,Nat.le_of_eq depth⟩

theorem optimum (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (stable : HBB4.Local.Hiding.EnvStable T κ 0) (tick : HBB4.Local.Hiding.TickInvariant κ)
    (ps : List P) (allP : ∀ p, p ∈ ps) (vs : List V) (allV : ∀ v, v ∈ vs)
    (seed : ∃ M, Environment T κ M) :
    ∃ n, first (Environment T κ) T 4 = some n ∧ Realizable (Environment T κ) (Within (T := T) n) ∧
      (∀ k, Realizable (Environment T κ) (Within (T := T) k) → n ≤ k) ∧
      (Nonempty (Target T) → n = 2 ∨ n = 3 ∨ n = 4) := by
  have fixed (M : Mdl P V) (he : Environment T κ M) := he.2
  obtain ⟨n,eq,bnd,yes,minimal⟩ := first_spec T κ _ fixed 4 (upper T κ stable tick ps allP vs allV seed)
  refine ⟨n,eq,yes,minimal,?_⟩
  rintro ⟨x⟩
  obtain ⟨_,_,_,_,_,all⟩ := yes
  obtain ⟨_,_,_,_,_,_,_,d,_,_,_,_,_,ha,dep⟩ := all x
  have lower := Nat.le_trans (after_lower ha) dep
  omega

theorem tri_lower (τ : Tri P) (hxy : τ.x ≠ τ.y) (a v u : V) (different : v ≠ u) (n : Nat)
    (real : Realizable (Environment (V := V) (fun _ => τ.sys) κTop) (Within (T := fun _ => τ.sys) n)) :
    4 ≤ n := by
  let T : Topology (signature V) P := fun _ => τ.sys
  let left : Set P := fun p => p = τ.x ∨ p = τ.z
  let right : Set P := fun p => p = τ.y ∨ p = τ.z
  let l : Target T := ⟨a,v,left,Or.inr (Or.inl ⟨Or.inl rfl,Or.inr rfl⟩),
    τ.z,Or.inr rfl,τ.x,Or.inl rfl,Ne.symm τ.hxz⟩
  let r : Target T := ⟨a,u,right,Or.inr (Or.inr ⟨Or.inl rfl,Or.inr rfl⟩),
    τ.z,Or.inr rfl,τ.y,Or.inl rfl,Ne.symm τ.hyz⟩
  obtain ⟨proto,hc,hide,env,_,all⟩ := real
  obtain ⟨M,hM,em,_,_,_,_,d,hd,hD,hp,only,hon,after,dep⟩ := all l
  obtain ⟨N,hN,en,_,_,_,_,e,he,hE,hq,only',hon',after',dep'⟩ := all r
  have hMe : Environment T κTop M := env ▸ em
  have hNe : Environment T κTop N := env ▸ en
  have coneplace {w : W P V} {Q : Set P} (hs : UsesOnly Q w) {t} (ht : t ∈ cone w) : t.place ∈ Q :=
    (mem_cone.mp ht).elim (fun e => e ▸ hs.1) (hs.2 t)
  have later {w : W P V} (after : AfterProposal (σ V) w) (hq : w.place = τ.z)
      (s : W P V) (hs : s ∈ cone w) (hplace : s.place = τ.z) : 2 ≤ worldDepth s := by
    obtain ⟨z,hz,_⟩ := after s hs (hplace.trans hq.symm)
    have hlt := worldDepth_lt_of_accessible hz
    have hpos := worldDepth_pos z
    omega
  have c := one_round_depth proto hc hide τ (fun M ht he hk =>
    env ▸ (show Environment T κTop M from ⟨HBB4.Local.ThreeAcceptors.env_of_envOK he hk,ht,hk⟩))
    hM hN hMe.2.1 hNe.2.1 hMe.2.2 hNe.2.2 hd he hD hE different hon hon'
    (fun t ht eq => (coneplace only ht).elim (fun h => hxy (h.symm.trans eq))
      (fun h => τ.hyz (h.symm.trans eq)))
    (fun t ht eq => (coneplace only' ht).elim (fun h => hxy (eq.symm.trans h))
      (fun h => τ.hxz (h.symm.trans eq)))
    (hp ▸ τ.hxz) (hq ▸ τ.hyz) (later after hp) (later after' hq)
  exact c.elim (fun h => Nat.le_trans h dep) (fun h => Nat.le_trans h dep')

/-- Every finite nondegenerate two-out-of-three class with two values has
instance optimum exactly four, uniformly over all its eligible quorums and
all their designated deliverers. -/
theorem tri_optimum_four (τ : Tri P) (hxy : τ.x ≠ τ.y) (a v u : V) (different : v ≠ u)
    (ps : List P) (allP : ∀ p, p ∈ ps) (vs : List V) (allV : ∀ v, v ∈ vs) :
    first (Environment (V := V) (fun _ => τ.sys) κTop) (fun _ => τ.sys) 4 = some 4 := by
  let T : Topology (signature V) P := fun _ => τ.sys
  let M := τ.model (σ V) emptyHist ∅
  have hk := τ.model_corr (σ := σ V) (emptyHist : H P V) ∅
  have seq (p : P) : isSequential p M.history.val := by
    intro t _ h _ _ _; exact (mem_emptyHist t h).elim
  have good : Environment T κTop M :=
    ⟨HBB4.Local.ThreeAcceptors.env_of_envOK (τ.envOK_of rfl (seq _) (seq _) (seq _)) hk,rfl,hk⟩
  obtain ⟨n,eq,bnd,yes,_⟩ := first_spec T κTop (Environment T κTop) (fun _ he => he.2) 4
    (upper T κTop (HBB4.Local.Hiding.top_envStable T 0) HBB4.Local.Hiding.top_tickInvariant
      ps allP vs allV ⟨M,good⟩)
  have same := Nat.le_antisymm bnd (tri_lower τ hxy a v u different n yes)
  rwa [same] at eq

end ModalDistribution.LowerBound.TopologyDepth.Synthesis.Zero
