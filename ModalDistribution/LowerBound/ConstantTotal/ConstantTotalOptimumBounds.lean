import ModalDistribution.LowerBound.ConstantTotal.ConstantTotalOptimum
import ModalDistribution.LowerBound.TopologyOptimum.TopologyDepthZero

/-! # A bounded executable optimum for constant total correlation

The environment with an arbitrary per-learner advertised budget is exactly
the zero-budget environment on this class. Searching depths zero through
four therefore always returns a protocol parameter set attaining the
original instance optimum.
-/

namespace ModalDistribution.LowerBound.ConstantTotalOptimum

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open HBB4.HeterogeneousRecovery.Concrete (Environment LocalEnvStable)
open ExposureProfileEnvironment (Table QuorumBasis fromTable)
open TopologyDepth.Synthesis (Target Within Realizable)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

omit [Nonempty P] in
theorem correlation_eq_top (κ : Correlation (signature V) P)
    (total : ∀ p h a b, κ p h a b) : κ = κTop := by
  funext p h a b
  exact propext ⟨fun _ => trivial,fun _ => total p h a b⟩

theorem environment_eq_zero (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (B : V → Nat) (total : ∀ p h a b, κ p h a b) :
    Environment B T κ 0 = TopologyDepth.Synthesis.Zero.Environment T κTop := by
  rw [correlation_eq_top κ total]
  funext M
  apply propext
  constructor
  · intro valid
    exact ⟨HBB4.Local.ThreeAcceptors.env_of_envOK valid.1.1.correlationSeq valid.2.2,
      valid.2.1,valid.2.2⟩
  · intro valid
    refine ⟨HBB4.env_of_budget { symbols 0 with depthBound := B } (B := 0)
      (fun a => Nat.zero_le (B a)) M valid.1.1.correlationSeq
      ⟨valid.1.1.correlationSymm,valid.1.1.correlationTrans,valid.1.1.correlationPast,valid.1.2⟩
      ?_,valid.2.1,valid.2.2⟩
    intro a
    exact Nat.le_of_eq (HBB4.Local.ThreeAcceptors.maxDepth_zero valid.2.2 a)

theorem upper_four (T : Topology (signature V) P)
    (κ : Correlation (signature V) P) (B : V → Nat) (total : ∀ p h a b, κ p h a b)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values)
    (nonempty : ∃ M, Environment B T κ 0 M) :
    Realizable (Environment B T κ 0) (Within (T := T) 4) := by
  rw [environment_eq_zero T κ B total] at nonempty ⊢
  exact TopologyDepth.Synthesis.Zero.upper T κTop (HBB4.Local.Hiding.top_envStable T 0)
    HBB4.Local.Hiding.top_tickInvariant participants allP values allV nonempty

variable [DecidableEq P] [DecidableEq V]

/-- Executable synthesis returns the exact original optimum and a finite
history parameterizing the runnable local rules. For a nonempty target
family, the returned depth is two, three, or four. -/
theorem synthesize_optimum
    (T : Topology (signature V) P)
    (participants : List P) (allP : ∀ p, p ∈ participants)
    (values : List V) (allV : ∀ v, v ∈ values) (anchor : V)
    (bases : V → List (List P)) (basis : QuorumBasis T bases)
    (table : Table P V) (B : V → Nat) (stable : LocalEnvStable T (fromTable table) B)
    (total : ∀ p h a b, fromTable table p h a b)
    (nonempty : ∃ M, Environment B T (fromTable table) 0 M) :
    ∃ output : SeedOptimumSearch.Output P V,
      SeedOptimumSearch.synthesize participants values values bases table B 4 = some output ∧
      Realizable (Environment B T (fromTable table) 0) (Within (T := T) output.depth) ∧
      (∀ k, Realizable (Environment B T (fromTable table) 0) (Within (T := T) k) →
        output.depth ≤ k) ∧
      (Nonempty (Target T) → output.depth = 2 ∨ output.depth = 3 ∨ output.depth = 4) := by
  obtain ⟨n,first,bound,realized,minimal⟩ := TopologyDepth.Synthesis.first_spec T (fromTable table)
    (Environment B T (fromTable table) 0) (fun _ valid => valid.2) 4
    (upper_four T (fromTable table) B total participants allP values allV nonempty)
  have found : SeedOptimumSearch.firstCap participants values values bases table B 4 = some n :=
    (firstCap_eq_original T participants allP values allV anchor bases basis table B
      stable total nonempty 4).trans first
  have mapped := SeedOptimumSearch.synthesize_depth participants values values bases table B 4
  rw [found] at mapped
  cases result : SeedOptimumSearch.synthesize participants values values bases table B 4 with
  | none => rw [result] at mapped; cases mapped
  | some output =>
    rw [result] at mapped
    have depth : output.depth = n := Option.some.inj mapped
    refine ⟨output,rfl,depth.symm ▸ realized,depth.symm ▸ minimal,?_⟩
    rintro ⟨target⟩
    obtain ⟨_,_,_,_,_,targets⟩ := realized
    obtain ⟨_,_,_,_,_,_,_,d,_,_,_,_,_,after,cap⟩ := targets target
    have lower := Nat.le_trans (TopologyDepth.after_lower after) cap
    omega

/-- info: 'ModalDistribution.LowerBound.ConstantTotalOptimum.synthesize_optimum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms synthesize_optimum

end ModalDistribution.LowerBound.ConstantTotalOptimum
