import ModalDistribution.LowerBound.Uncomputability.InvariantHistoryLower
import ModalDistribution.LowerBound.Uncomputability.InvariantHistoryUpper

/-! # Exact three/four classification and the effective-compiler obstruction -/

namespace ModalDistribution.LowerBound.InvariantHistoryOptimality

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open TopologyDepth.Synthesis
open scoped Formula PreHistory

theorem within_mono {m n : Nat} (bound : m ≤ n) {x : Target T} {M : Mdl}
    (h : Within m x M) : Within n x M := by
  obtain ⟨live,happy,unique,d,mem,del,place,only,honest,after,depth⟩ := h
  exact ⟨live,happy,unique,d,mem,del,place,only,honest,after,Nat.le_trans depth bound⟩

theorem realizable_mono (R : Nat → Prop) {m n : Nat} (bound : m ≤ n)
    (h : Realizable (standard R) (Within (T := T) m)) :
    Realizable (standard R) (Within (T := T) n) := by
  obtain ⟨proto,correct,hide,env,network,all⟩ := h
  refine ⟨proto,correct,hide,env,network,?_⟩
  intro target
  obtain ⟨M,exec,env,fair,goal⟩ := all target
  exact ⟨M,exec,env,fair,within_mono bound goal⟩

theorem realizable_iff (R : Nat → Prop) (n : Nat) :
    Realizable (standard R) (Within (T := T) n) ↔
      3 ≤ n ∧ ((∃ k, R k) → 4 ≤ n) := by
  classical
  constructor
  · intro h
    exact ⟨Lower.lower_three R n h,fun hit => Lower.lower_four R hit n h⟩
  · rintro ⟨small,large⟩
    by_cases hit : ∃ k, R k
    · exact realizable_mono R (large hit) (upper_four R)
    · exact realizable_mono R small (upper_three R (fun k hk => hit ⟨k,hk⟩))

theorem optimum_three (R : Nat → Prop) (none : ∀ k, ¬ R k) :
    first (standard R) T 4 = some 3 := by
  obtain ⟨n,eq,_,yes,minimal⟩ := first_spec T (κ R) (standard R)
    (fun _ he => he.2) 4 (upper_four R)
  have same : n = 3 := Nat.le_antisymm (minimal 3 (upper_three R none))
    (Lower.lower_three R n yes)
  rwa [same] at eq

theorem optimum_four (R : Nat → Prop) (hit : ∃ k, R k) :
    first (standard R) T 4 = some 4 := by
  obtain ⟨n,eq,bound,yes,_⟩ := first_spec T (κ R) (standard R)
    (fun _ he => he.2) 4 (upper_four R)
  have same : n = 4 := Nat.le_antisymm bound (Lower.lower_four R hit n yes)
  rwa [same] at eq

theorem optimum_three_iff (R : Nat → Prop) :
    first (standard R) T 4 = some 3 ↔ ∀ k, ¬ R k := by
  constructor
  · intro eq k hit
    have impossible := eq.symm.trans (optimum_four R ⟨k,hit⟩)
    cases impossible
  · exact optimum_three R

theorem optimum_four_iff (R : Nat → Prop) :
    first (standard R) T 4 = some 4 ↔ ∃ k, R k := by
  classical
  constructor
  · intro eq
    by_cases hit : ∃ k, R k
    · exact hit
    · have impossible := eq.symm.trans (optimum_three R (fun k hk => hit ⟨k,hk⟩))
      cases impossible
  · exact optimum_four R

theorem feasible_three_iff (R : Nat → Prop) :
    Feasible (standard R) (Within (T := T) 3) ↔ ∀ k, ¬ R k := by
  rw [iff_protocol T (κ R) (standard R) (fun _ he => he.2),realizable_iff]
  constructor
  · rintro ⟨_,bound⟩ k hit
    have impossible := bound ⟨k,hit⟩
    omega
  · intro none
    exact ⟨Nat.le_refl _,fun ⟨k,hit⟩ => (none k hit).elim⟩

/-- Only finite execution membership and finite tuple tests occur here.
Fairness and environment validity are deliberately absent. -/
def EarlyPair (R : Nat → Prop) (proto : Protocol Sig P σ) : Prop :=
  ∃ (H0 H1 : H) (d0 d1 : W),
    Lower.model R H0 ∅ ∈ proto.executions ∧ Lower.model R H1 ∅ ∈ proto.executions ∧
    d0 ∈ H0.val ∧ d1 ∈ H1.val ∧
    d0.event = .some ⟨.deliverSlow,[(0 : V),(0 : V)]⟩ ∧
    d1.event = .some ⟨.deliverSlow,[(1 : V),(1 : V)]⟩ ∧
    d0.place = 2 ∧ d1.place = 2 ∧
    UsesOnly (fun p => p ∈ base (0 : V)) d0 ∧
    UsesOnly (fun p => p ∈ base (1 : V)) d1 ∧
    HonestCone d0 ∧ HonestCone d1 ∧ AfterProposal σ d0 ∧ AfterProposal σ d1 ∧
    worldDepth d0 ≤ 3 ∧ worldDepth d1 ≤ 3

def Attains (proto : Protocol Sig P σ) (cap : Nat) : Prop :=
  ∀ target : Target T, ∃ M ∈ proto.executions, proto.env M ∧ proto.fair M ∧ Within cap target M

theorem earlyPair_of_attains {R : Nat → Prop} (proto : Protocol Sig P σ)
    (env : proto.env = standard R) (attains : Attains proto 3) : EarlyPair R proto := by
  obtain ⟨M0,exec0,env0,_,_,_,_,d0,mem0,del0,place0,only0,honest0,after0,depth0⟩ :=
    attains Lower.leftTarget
  obtain ⟨M1,exec1,env1,_,_,_,_,d1,mem1,del1,place1,only1,honest1,after1,depth1⟩ :=
    attains Lower.rightTarget
  have transfer {M : Mdl} (exec : M ∈ proto.executions) (henv : proto.env M) :
      Lower.model R M.history ∅ ∈ proto.executions := by
    have he : standard R M := env ▸ henv
    apply proto.local_closure
    intro w hw _ _
    exact ⟨M,exec,he.2.1,he.2.2.trans (Lower.model_corr R M.history ∅).symm,hw⟩
  exact ⟨M0.history,M1.history,d0,d1,transfer exec0 env0,transfer exec1 env1,
    mem0,mem1,(ofEvent_iff.mp del0).1,(ofEvent_iff.mp del1).1,
    place0,place1,only0,only1,honest0,honest1,after0,after1,depth0,depth1⟩

theorem not_earlyPair_of_hit (R : Nat → Prop) (hit : ∃ k, R k)
    (proto : Protocol Sig P σ) (correct : proto.Correct) (hide : proto.HidingCompletion)
    (env : proto.env = standard R) : ¬ EarlyPair R proto := by
  rintro ⟨H0,H1,d0,d1,exec0,exec1,mem0,mem1,del0,del1,place0,place1,
    only0,only1,honest0,honest1,after0,after1,depth0,depth1⟩
  have same := Lower.shallow_pair R proto correct hide env exec0 exec1 rfl rfl
    (Lower.model_corr R H0 ∅) (Lower.model_corr R H1 ∅) mem0 mem1
    (ofEvent_iff.mpr ⟨del0,mem0⟩) (ofEvent_iff.mpr ⟨del1,mem1⟩)
    place0 place1 only0 only1 honest0 honest1 after0 after1 depth0 depth1 (Or.inl hit)
  exact (by decide : (0 : V) ≠ 1) same

/-- Any protocol attaining every feasible cap has an enumerable early pair
exactly when the computation has no successful bounded test. -/
theorem earlyPair_iff_none (R : Nat → Prop) (proto : Protocol Sig P σ)
    (correct : proto.Correct) (hide : proto.HidingCompletion) (env : proto.env = standard R)
    (optimal : ∀ n, Realizable (standard R) (Within (T := T) n) → Attains proto n) :
    EarlyPair R proto ↔ ∀ k, ¬ R k := by
  constructor
  · intro early k hit
    exact not_earlyPair_of_hit R ⟨k,hit⟩ proto correct hide env early
  · intro none
    exact earlyPair_of_attains proto env (optimal 3 (upper_three R none))

/-- info: 'ModalDistribution.LowerBound.InvariantHistoryOptimality.realizable_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realizable_iff

/-- info: 'ModalDistribution.LowerBound.InvariantHistoryOptimality.earlyPair_iff_none' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms earlyPair_iff_none

end ModalDistribution.LowerBound.InvariantHistoryOptimality
