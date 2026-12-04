import ModalDistribution.LowerBound.Uncomputability.InvariantHistoryReduction
import ModalDistribution.LowerBound.Uncomputability.InvariantHistoryComputable

/-! # Explicit finite-machine endpoints for the invariant reduction

The finite binary transition interpreter is unchanged. Every generated
correlation satisfies the original stability and null invariance assumptions
and the required slow-delivery recoding invariance. Its exact slow optimum is
three without a halting computation and four with one.
-/

namespace ModalDistribution.LowerBound.InvariantHistoryOptimality.Computable.Machines

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples
open TopologyDepth.Synthesis

theorem optimum_four_iff_halts (program : Program) (input : List Bool) :
    first (standard (fun n => test program input n = true)) T 4 = some 4 ↔
      Halts program input := optimum_four_iff _

theorem optimum_three_iff_not_halts (program : Program) (input : List Bool) :
    first (standard (fun n => test program input n = true)) T 4 = some 3 ↔
      ¬ Halts program input := by
  rw [optimum_three_iff]
  exact ⟨fun none ⟨n,hit⟩ => none n hit,fun no n hit => no ⟨n,hit⟩⟩

theorem feasible_three_iff_not_halts (program : Program) (input : List Bool) :
    Feasible (standard (fun n => test program input n = true)) (Within (T := T) 3) ↔
      ¬ Halts program input := by
  rw [feasible_three_iff]
  exact ⟨fun none ⟨n,hit⟩ => none n hit,fun no n hit => no ⟨n,hit⟩⟩

theorem speedup_iff_not_halts (program : Program) (input : List Bool) :
    (∃ n, first (standard (fun k => test program input k = true)) T 4 = some n ∧ n < 4) ↔
      ¬ Halts program input := by
  constructor
  · rintro ⟨n,eq,small⟩ hit
    have same : n = 4 := Option.some.inj (eq.symm.trans ((optimum_four_iff_halts program input).mpr hit))
    omega
  · intro no
    exact ⟨3,(optimum_three_iff_not_halts program input).mpr no,by decide⟩

/-- A genuinely optimal executable output would enumerate an early pair
exactly for nonhalting inputs. The premise names attainment of the optimum;
it does not assume that the compiler supplies every larger cap separately. -/
theorem earlyPair_iff_not_halts (program : Program) (input : List Bool)
    (proto : Protocol Sig P σ) (correct : proto.Correct) (hide : proto.HidingCompletion)
    (env : proto.env = standard (fun n => test program input n = true))
    (optimal : ∃ n, first (standard (fun k => test program input k = true)) T 4 = some n ∧
      Attains proto n) :
    EarlyPair (fun n => test program input n = true) proto ↔ ¬ Halts program input := by
  let R := fun n => test program input n = true
  have allCaps : ∀ cap, Realizable (standard R) (Within (T := T) cap) → Attains proto cap := by
    obtain ⟨n,eq,attains⟩ := optimal
    obtain ⟨m,eqm,_,_,minimal⟩ := first_spec T (κ R) (standard R)
      (fun _ he => he.2) 4 (upper_four R)
    have same : m = n := Option.some.inj (eqm.symm.trans eq)
    intro cap real target
    have bound : n ≤ cap := same ▸ minimal cap real
    obtain ⟨M,exec,env,fair,within⟩ := attains target
    exact ⟨M,exec,env,fair,within_mono bound within⟩
  rw [earlyPair_iff_none R proto correct hide env allCaps]
  exact ⟨fun none ⟨n,hit⟩ => none n hit,fun no n hit => no ⟨n,hit⟩⟩

/-- Detected bounded halting determines the exact value. Otherwise this
total evaluator returns the sharp family-wide interval. -/
def bounds (program : Program) (input : List Bool) (fuel : Nat) : Nat × Nat :=
  if test program input fuel then (4,4) else (3,4)

theorem bounds_correct (program : Program) (input : List Bool) (fuel n : Nat)
    (exactDepth : first (standard (fun k => test program input k = true)) T 4 = some n) :
    (bounds program input fuel).1 ≤ n ∧ n ≤ (bounds program input fuel).2 := by
  let R := fun k => test program input k = true
  obtain ⟨m,eq,upper,real,_⟩ := first_spec T (κ R) (standard R)
    (fun _ he => he.2) 4 (upper_four R)
  have same : m = n := Option.some.inj (eq.symm.trans exactDepth)
  subst m
  have lower := Lower.lower_three R n real
  by_cases hit : test program input fuel = true
  · have four := (optimum_four_iff_halts program input).mpr ⟨fuel,hit⟩
    have eq : n = 4 := Option.some.inj (exactDepth.symm.trans four)
    simp [bounds,hit,eq]
  · simpa [bounds,hit] using And.intro lower upper

abbrev halt := HistoryOptimalityObstruction.Machines.halt
abbrev loop := HistoryOptimalityObstruction.Machines.loop

theorem halt_optimum :
    first (standard (fun n => test halt [] n = true)) T 4 = some 4 :=
  (optimum_four_iff_halts halt []).mpr HistoryOptimalityObstruction.Machines.halt_halts

theorem loop_optimum :
    first (standard (fun n => test loop [] n = true)) T 4 = some 3 :=
  (optimum_three_iff_not_halts loop []).mpr HistoryOptimalityObstruction.Machines.loop_not_halts

/-- info: (4, 4) -/
#guard_msgs in
#eval bounds halt [] 10

/-- info: (3, 4) -/
#guard_msgs in
#eval bounds loop [] 10

/-- info: 'ModalDistribution.LowerBound.InvariantHistoryOptimality.Computable.Machines.optimum_four_iff_halts'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms optimum_four_iff_halts

/-- info: 'ModalDistribution.LowerBound.InvariantHistoryOptimality.Computable.Machines.earlyPair_iff_not_halts'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms earlyPair_iff_not_halts

end ModalDistribution.LowerBound.InvariantHistoryOptimality.Computable.Machines

namespace ModalDistribution.LowerBound.InvariantHistoryOptimality.Computable

open TopologyDepth.Synthesis

/-- Agreement on every supplied bounded-height query does not determine the
optimum, even within the recoding-invariant, budget-one class. -/
theorem finite_cutoff_optimum_gap (k : Nat) :
    (∀ p h, PreHistory.height h ≤ k → κ (fun n => k ≤ n) p h = κ (fun _ => False) p h) ∧
    first (standard (fun n => k ≤ n)) T 4 = some 4 ∧
    first (standard (fun _ => False)) T 4 = some 3 :=
  ⟨finite_cutoff k,optimum_four _ ⟨k,Nat.le_refl _⟩,optimum_three _ (fun _ => id)⟩

end ModalDistribution.LowerBound.InvariantHistoryOptimality.Computable
