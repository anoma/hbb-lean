import ModalDistribution.LowerBound.StaticExposureSynthesis

/-! # Executing the finite class optimizer and its local rules

These checks exercise the empty-row branch, which is outside the previous
constant-total compiler. The one-participant instance has no scored target
with another quorum member, so its exact optimum is zero. Its returned rules
still permit direct slow delivery and the original public-echo fast path.
-/

namespace ModalDistribution.LowerBound.StaticExposureExecution

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open BudgetDepth.Rounds (signature)
open scoped PreHistory

private def emptyCode : SeedClass.Code (Fin 1) where
  key := fun _ => none
  anchor := fun _ => 0
  classes := []
  cover := by intro a c impossible; cases impossible
  anchor_key := by intro c impossible; cases impossible

/-- info: some 0 -/
#guard_msgs in
#eval (SeedClassOptimumSearch.synthesize (P := Fin 1) (V := Fin 1)
  [0] [0] [0] (fun _ => [[0]]) (fun _ _ _ _ => false) (fun _ => 0)
  emptyCode 4).map SeedOptimumSearch.Output.depth

/-- info: some 2 -/
#guard_msgs in
#eval do
  let output ← SeedClassOptimumSearch.synthesize (P := Fin 1) (V := Fin 1)
    [0] [0] [0] (fun _ => [[0]]) (fun _ _ _ _ => false) (fun _ => 0) emptyCode 0
  let start ← SeedClassOptimumSearch.Fast.perform output [0] [0] [0] (fun _ => [[0]])
    (fun _ _ _ _ => false) (fun _ => 0) emptyCode emptyHist 0 ⟨.propose,[(0 : Fin 1)]⟩
  let _ ← SeedClassOptimumSearch.Fast.perform output [0] [0] [0] (fun _ => [[0]])
    (fun _ _ _ _ => false) (fun _ => 0) emptyCode start 0
    ⟨.deliverSlow,[(0 : Fin 1),(0 : Fin 1)]⟩
  pure (PreHistory.height start.val)

/-- info: some 3 -/
#guard_msgs in
#eval do
  let output ← SeedClassOptimumSearch.synthesize (P := Fin 1) (V := Fin 1)
    [0] [0] [0] (fun _ => [[0]]) (fun _ _ _ _ => false) (fun _ => 0) emptyCode 0
  let start ← SeedClassOptimumSearch.Fast.perform output [0] [0] [0] (fun _ => [[0]])
    (fun _ _ _ _ => false) (fun _ => 0) emptyCode emptyHist 0 ⟨.propose,[(0 : Fin 1)]⟩
  let echoed ← SeedClassOptimumSearch.Fast.perform output [0] [0] [0] (fun _ => [[0]])
    (fun _ _ _ _ => false) (fun _ => 0) emptyCode start 0 ⟨.echo,[(0 : Fin 1)]⟩
  let _ ← SeedClassOptimumSearch.Fast.perform output [0] [0] [0] (fun _ => [[0]])
    (fun _ _ _ _ => false) (fun _ => 0) emptyCode echoed 0
    ⟨.deliverFast,[(0 : Fin 1),(0 : Fin 1)]⟩
  pure (PreHistory.height echoed.val)

end ModalDistribution.LowerBound.StaticExposureExecution
