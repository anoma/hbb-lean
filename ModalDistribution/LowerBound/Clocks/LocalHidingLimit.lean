import ModalDistribution.LowerBound.HBB4Analysis.LocalHiding
import ModalDistribution.LowerBound.Clocks.ClockHBB4Protocol

/-!
# Hiding completion needs a stable environment

`LocalHiding.lean` proves hiding completion for the last-tuple rules under the
hypothesis `EnvStable`. This file shows that some such hypothesis is needed.

On the threshold-clock correlation of `HidingClock.lean` with threshold `N`, the
ordinary run of the rules (propose, echo, ranks `0, …, B`, deliver) delivers at
depth `B + 4`. If `B + 4 < N`, the exclusion theorem
`HidingClockExclusion.Finite.delivery_depth` forbids that delivery in any
protocol with hiding completion. So the rules do not have hiding completion
there (`not_hidingCompletion`). The reason is the correlation function, not the
rules: after a delivery below the threshold the adversary can complete the run so
that the environment rules fail, and no protocol can prevent it.
-/

namespace ModalDistribution.LowerBound.HBB4.Local.Hiding.Clock

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open Stable.Construction
open scoped Formula PreHistory
open HidingClockExclusion.Finite (Sig T Q κ)
open HBB4.Clock (Witness.rounds Witness.history Witness.delivery Witness.voters
  Witness.voters_Q Witness.quorum Witness.certificate Witness.sequential Witness.depth
  Witness.only Witness.after)

/-- The ordinary run is an execution, whatever the threshold. -/
theorem backward (N B : Nat) (v : Fin 2) :
    BackwardRules (model T (κ N) ∅ (Witness.history B v)) (symbols B) := by
  have hb : BackwardRules (model T (κ N) ∅ (Witness.rounds B v)) (symbols B) :=
    QuorumRounds.backward Witness.voters (0 : Fin 4) (0 : Fin 2) v
      Witness.voters_Q Witness.quorum B _ rfl rfl
  apply backward_of_local
  intro w hw
  rw [show corrOf (symbols B).toBase (model T (κ N) ∅ (Witness.history B v)) = κ N from
    model_correlation T (κ N) B _ _]
  rcases mem_append.mp hw with rfl | hw
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hE; cases hE
    · intro l u hE; cases hE
    · intro l u n hE; cases hE
    · intro l u hE
      have hu : (0 : Fin 2) = l ∧ v = u := by
        have hs := congrArg Signature.Event.args (MaybeEvent.some.inj hE)
        simp at hs
        exact hs
      obtain ⟨rfl, rfl⟩ := hu
      exact Witness.certificate B v
    · intro l u hE; cases hE
    · intro u z hE; cases hE
    · intro l b u z n hE; cases hE
  · have hlocal := local_of_backward hb hw
    rw [show corrOf (symbols B).toBase (model T (κ N) ∅ (Witness.rounds B v)) = κ N from
      model_correlation T (κ N) B _ _] at hlocal
    exact hlocal

/-- On the threshold clock with threshold above `B + 4`, the last-tuple rules
with budget `B` do not have hiding completion. -/
theorem not_hidingCompletion (N B : Nat) (hB : 1 ≤ B) (hN : B + 4 < N)
    (hcomp : Local.Completion (symbols B) Set.univ T (κ N)) :
    ¬ (localProtocol (symbols B) Set.univ (distinct_symbols B) T (κ N)
      hcomp).HidingCompletion := by
  intro hHide
  let H := Witness.history B (0 : Fin 2)
  let M := model T (κ N) ∅ H
  let d := Witness.delivery B (0 : Fin 2)
  have hd : d ∈ M.history.val := append_mem _ _ _
  have hhon : HonestCone d := by
    intro p
    apply isSequential_of_events_in (H' := H.val) ?_ (Witness.sequential B 0 p)
    intro t ht _
    rcases mem_cone.mp ht with rfl | ht
    · exact hd
    · exact H.time_subset hd t ht
  have h := HidingClockExclusion.Finite.delivery_depth N B hB
    (localProtocol (symbols B) Set.univ (distinct_symbols B) T (κ N) hcomp) hHide
    (fun M' hT hκ hE hC hD =>
      ⟨env_of_budget (symbols B) (B := B) (fun _ => Nat.le_refl _) M' hE hC hD, hT, hκ⟩)
    (fun M' he => he.1.1.correlationSeq)
    (M := M) (backward N B 0) rfl (model_correlation T (κ N) B _ _)
    hd (v := 0) (ofEvent_iff.mpr ⟨rfl, hd⟩) (Witness.only B 0) hhon (Witness.after B 0)
  have hdepth : worldDepth d = B + 4 := Witness.depth B 0
  omega

end ModalDistribution.LowerBound.HBB4.Local.Hiding.Clock
