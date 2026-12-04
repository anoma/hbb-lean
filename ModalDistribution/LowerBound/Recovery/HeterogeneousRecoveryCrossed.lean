import ModalDistribution.LowerBound.Recovery.HeterogeneousRecoveryEnvironment

/-! # Distinct budgets at two permanently correlated learners -/

namespace ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Concrete.Crossed

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature symbols)
open CrossedFuseStable (Sig P Learner T κ Q base)
open CrossedFuseStable.Learner
open CrossedFuseHiding.Participant
open FrozenRecovery.Concrete (GoodCase)
open FrozenRecovery.Concrete.Crossed (participants allP values allV)
open scoped Formula PreHistory

def budget (k : Nat) (a : Learner) : Nat := if a = a2 then k+2 else 1

theorem positive (k : Nat) (a : Learner) : 1 ≤ budget k a := by
  unfold budget; split <;> omega

theorem stable (k : Nat) : EnvStable (budget k) T κ 0 := by
  intro M he Live H keep
  have ha := (CrossedFuseStable.allowed_of_env he.2.1 he.2.2 he.1.1.correlationSeq).preserve keep
  have hk := PaddedEcho.run_corr T κ Live H
  exact env_of_budget _ (B := 1) (positive k) _ (CrossedFuseStable.env_of_allowed rfl hk ha)
    (CrossedFuseStable.coherent hk) (CrossedFuseStable.depth_one hk ha)

theorem nonempty (k : Nat) : ∃ M, Environment (budget k) T κ 0 M := by
  obtain ⟨M,he,hT,hκ⟩ := FrozenRecovery.Concrete.Crossed.nonempty
  have ha := CrossedFuseStable.allowed_of_env hT hκ he.1.correlationSeq
  exact ⟨M,env_of_budget _ (B := 1) (positive k) _ (CrossedFuseStable.env_of_allowed hT hκ ha)
    (CrossedFuseStable.coherent hκ) (CrossedFuseStable.depth_one hκ ha),hT,hκ⟩

/-- The same protocol admits quorum-only good witnesses of depths four and
`k + 5` at learners that are correlated at every observer and every time.
The example changes the advertised budgets while the topology itself admits
at most one actual change for either learner. -/
theorem paired_witnesses (k : Nat) :
    ∃ Proto : Protocol Sig P (symbols 0).toBase,
      Proto.Correct ∧ Proto.HidingCompletion ∧ Proto.env = Environment (budget k) T κ 0 ∧
      (∀ M, Proto.fair M → M ⊨ᵀ ThyLive (symbols 0).liveSymb) ∧
      (∀ M, Proto.env M → ∀ w, Correlated M (symbols 0).correlationSymb w c a2) ∧
      ∀ v, GoodCase (r := 0) Proto T κ Q y c v ∧
        GoodCase (r := k+1) Proto T κ (fun p => p ∈ base a2) t a2 v := by
  obtain ⟨proto,hc,hh,he,hf,hgood⟩ := exists_protocol T κ (budget k) participants allP
    values allV (stable k) CrossedFuseStable.tickInvariant (nonempty k)
  refine ⟨proto,hc,hh,he,hf,?_,?_⟩
  · intro M hm w
    change corrOf (symbols 0).toBase M _ _ _ _
    rw [he] at hm
    rw [hm.2.2]
    exact Or.inr ⟨trivial,trivial⟩
  · intro v
    constructor
    · exact hgood c v Q (fun _ h => h) x y (by change x ∈ base c; decide)
        (by change y ∈ base c; decide) (by decide)
    · have h := hgood a2 v (fun p => p ∈ base a2) (fun _ h => h) y t
        (by change y ∈ base a2; decide) (by change t ∈ base a2; decide) (by decide)
      simpa [budget] using h

/-- info: 'ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Concrete.Crossed.paired_witnesses'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paired_witnesses

end ModalDistribution.LowerBound.HBB4.HeterogeneousRecovery.Concrete.Crossed
