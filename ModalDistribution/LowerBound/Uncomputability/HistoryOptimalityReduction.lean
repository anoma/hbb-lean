import ModalDistribution.LowerBound.Uncomputability.HistoryOptimalityObstruction
import ModalDistribution.LowerBound.TopologyOptimum.TopologyDepthLocalUpper

/-! # Exact reduction from finite computation evidence to instance optimality

All instances have five participants, two values, the same principal quorums,
budget one, a nonempty standard environment, original scheduling stability and
null invariance. Only the bounded-computation predicate in the correlation
changes. Its first successful argument exists exactly when the optimum is five.
When there is no successful argument, one protocol serves all targets by four.
-/

namespace ModalDistribution.LowerBound.HistoryOptimalityObstruction.Finite

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples
open TopologyDepth.Synthesis
open scoped Formula PreHistory

abbrev standard (R : Nat → Prop) := HBB4.FrozenRecovery.Concrete.Environment T (κ R) 0

def primaryTarget : Target T where
  learner := 0
  value := 0
  quorum := Q
  quorum_ok := (principal 0 Q).mpr (by simpa [base] using (show Q ⊆ Q from fun _ h => h))
  deliverer := 1
  member := Or.inr rfl
  other := ⟨0,Or.inl rfl,by decide⟩

theorem upper_five (R : Nat → Prop) : Realizable (standard R) (Within (T := T) 5) := by
  have allFin (k : Nat) (p : Fin k) : p ∈ List.finRange k := List.mem_ofFn.mpr ⟨p,rfl⟩
  exact HBB4CLocal.upper T (κ R) 1 (stable R) (tickInvariant R)
    (List.finRange 5) (allFin 5) (List.finRange 2) (allFin 2) (seed R)

theorem cap_lower (R : Nat → Prop) (hit : ∃ k, R k) (n : Nat)
    (real : Realizable (standard R) (Within (T := T) n)) : 5 ≤ n := by
  obtain ⟨proto,_,hide,env,_,all⟩ := real
  obtain ⟨M,exec,henv,_,_,_,_,d,hd,del,_,only,hon,after,depth⟩ := all primaryTarget
  have hm : standard R M := env ▸ henv
  have lower := lower_bound R hit proto hide (fun N => by rw [env])
    exec hm.2.1 hm.2.2 hd del only hon after
  exact Nat.le_trans lower depth

/-- A depth-four solution exists exactly when the finite-computation trigger
never succeeds. This is a logical equivalence, not a decision procedure. -/
theorem feasible_four_iff (R : Nat → Prop) :
    Realizable (standard R) (Within (T := T) 4) ↔ ∀ k, ¬ R k := by
  constructor
  · intro real k hit
    have impossible := cap_lower R ⟨k,hit⟩ 4 real
    omega
  · exact upper_of_none R

/-- The original protocol supplies the upper bound, so the optimum exists in
the finite interval even though selecting it is not generally effective. -/
theorem optimum (R : Nat → Prop) :
    ∃ n, first (standard R) T 5 = some n ∧ n ≤ 5 ∧
      Realizable (standard R) (Within (T := T) n) ∧
      ∀ k, Realizable (standard R) (Within (T := T) k) → n ≤ k :=
  first_spec T (κ R) (standard R) (fun _ he => he.2) 5 (upper_five R)

theorem optimum_five_iff (R : Nat → Prop) :
    first (standard R) T 5 = some 5 ↔ ∃ k, R k := by
  constructor
  · intro eq
    classical
    by_cases hit : ∃ k, R k
    · exact hit
    · have none : ∀ k, ¬ R k := fun k hk => hit ⟨k,hk⟩
      obtain ⟨n,hn,_,_,minimal⟩ := optimum R
      have same : n = 5 := Option.some.inj (hn.symm.trans eq)
      have smaller := minimal 4 (upper_of_none R none)
      omega
  · intro hit
    obtain ⟨n,eq,bound,real,_⟩ := optimum R
    have lower := cap_lower R hit n real
    have same : n = 5 := Nat.le_antisymm bound lower
    simpa [same] using eq

theorem optimum_below_five_iff (R : Nat → Prop) :
    (∃ n, first (standard R) T 5 = some n ∧ n < 5) ↔ ∀ k, ¬ R k := by
  constructor
  · rintro ⟨n,eq,small⟩ k hit
    have five := (optimum_five_iff R).mpr ⟨k,hit⟩
    have same : n = 5 := Option.some.inj (eq.symm.trans five)
    omega
  · intro none
    obtain ⟨n,eq,_,_,minimal⟩ := optimum R
    exact ⟨n,eq,by have h := minimal 4 (upper_of_none R none); omega⟩

/-- The exact numerical formula would decide success of the bounded test.
The computability consequence follows by taking R to be bounded halting. -/
theorem detector_of_exact_depth
    (depth : (Nat → Prop) → Nat)
    (exactDepth : ∀ R, first (standard R) T 5 = some (depth R)) :
    ∀ R, depth R = 5 ↔ ∃ k, R k := by
  intro R
  constructor
  · intro h
    exact (optimum_five_iff R).mp (by simpa [h] using exactDepth R)
  · intro hit
    exact Option.some.inj ((exactDepth R).symm.trans ((optimum_five_iff R).mpr hit))

/-- Finite, directly checkable geometry. No fairness predicate or quantification
over extensions is tested by this search. The canonical model fixes the raw
topology/correlation and marks no participant live. Local closure permits this
choice of live interpretation for every finite execution history. -/
def EarlyPrefix (R : Nat → Prop) (Proto : Protocol Sig P σ) : Prop :=
  ∃ H : History P Sig.EventType,
    PaddedEcho.run T (κ R) ∅ H ∈ Proto.executions ∧
    ∃ d ∈ H.val, d.event = .some ⟨.deliverSlow,[(0 : Fin 2),(0 : Fin 2)]⟩ ∧
      UsesOnly Q d ∧ HonestCone d ∧ AfterProposal σ d ∧ worldDepth d ≤ 4

/-- Any proposed optimal rule compiler would make non-success of R enumerable:
enumerate finite executions and look for this early prefix. The exclusion uses
only hiding completion and exact environment equality. -/
theorem earlyPrefix_iff_none (R : Nat → Prop) (Proto : Protocol Sig P σ)
    (hide : Proto.HidingCompletion) (env : Proto.env = standard R)
    (attains : ∃ n, first (standard R) T 5 = some n ∧
      ∀ x : Target T, ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧ Within n x M) :
    EarlyPrefix R Proto ↔ ∀ k, ¬ R k := by
  constructor
  · rintro ⟨H,hx,d,hd,label,only,hon,after,depth⟩ k hit
    let M := PaddedEcho.run T (κ R) ∅ H
    have del : ⟪d⟫ ⊨[M] σ.deliver (0 : Fin 2) (0 : Fin 2) :=
      ofEvent_iff.mpr ⟨label,hd⟩
    have lower := lower_bound R ⟨k,hit⟩ Proto hide (fun N => by rw [env])
      hx rfl (PaddedEcho.run_corr ..) hd del only hon after
    omega
  · intro none
    obtain ⟨n,hn,good⟩ := attains
    obtain ⟨m,hm,_,_,minimal⟩ := optimum R
    have same : m = n := Option.some.inj (hm.symm.trans hn)
    have cap : n ≤ 4 := same ▸ minimal 4 (upper_of_none R none)
    obtain ⟨M,hx,he,_,_,_,_,d,hd,del,_,only,hon,after,depth⟩ := good primaryTarget
    have fixed : standard R M := env ▸ he
    let N := PaddedEcho.run T (κ R) ∅ M.history
    have hN : N ∈ Proto.executions := by
      apply Proto.local_closure
      intro w hw A hA
      exact ⟨M,hx,fixed.2.1,fixed.2.2.trans (PaddedEcho.run_corr ..).symm,hw⟩
    exact ⟨M.history,hN,d,hd,(ofEvent_iff.mp del).1,only,hon,after,Nat.le_trans depth cap⟩

/-- info: 'ModalDistribution.LowerBound.HistoryOptimalityObstruction.Finite.feasible_four_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms feasible_four_iff

/-- info: 'ModalDistribution.LowerBound.HistoryOptimalityObstruction.Finite.optimum_five_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms optimum_five_iff

/-- info: 'ModalDistribution.LowerBound.HistoryOptimalityObstruction.Finite.earlyPrefix_iff_none' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms earlyPrefix_iff_none

end ModalDistribution.LowerBound.HistoryOptimalityObstruction.Finite
