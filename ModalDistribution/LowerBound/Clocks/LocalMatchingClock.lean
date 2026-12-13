import ModalDistribution.LowerBound.Clocks.ClockHBB4Protocol
import ModalDistribution.LowerBound.HBB4Analysis.LocalCompletion

/-!
# The matching threshold clock also admits the local HBB4 protocol

The old completion preserves the entire execution and environment and satisfies
the stronger original forward rules. Weakening fairness to the last-tuple rules
therefore gives a hiding completion and the same exact witnesses. This clock
reads delivery depth and is distinct from exposure-only correlations.
-/

namespace ModalDistribution.LowerBound.HBB4.Local.MatchingClock

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open HidingClockExclusion.Finite (Sig T Q κ)
open scoped Formula PreHistory

theorem completion (B : Nat) (hB : 1 ≤ B) :
    Local.Completion (symbols B) Set.univ T (κ (B+4)) := by
  intro M hb he hT hκ Live hseq
  obtain ⟨N,hN,hf,hE,hT',hκ',hl,hs,hn⟩ := Clock.completion B hB M hb he hT hκ Live hseq
  exact ⟨N,hN,⟨hf.1,Local.ForwardRules.of_original hf.2 hE.1⟩,hE,hT',hκ',hl,hs,hn⟩

noncomputable def protocol (B : Nat) (hB : 1 ≤ B) : Protocol Sig (Fin 4) (symbols B).toBase :=
  localProtocol (symbols B) Set.univ (Stable.Construction.distinct_symbols B)
    T (κ (B+4)) (completion B hB)

theorem correct (B : Nat) (hB : 1 ≤ B) : (protocol B hB).Correct :=
  localProtocol_correct _ _ _ _ _

theorem hiding_completion (B : Nat) (hB : 1 ≤ B) : (protocol B hB).HidingCompletion := by
  intro M hM he Live Vis hseq hdown hvis
  obtain ⟨N,hN,hf,hE,hT,hκ,hl,hs,hn⟩ :=
    Clock.hiding_completion B hB M hM he Live Vis hseq hdown hvis
  exact ⟨N,hN,⟨hf.1,Local.ForwardRules.of_original hf.2 hE.1.1⟩,hE,hT,hκ,hl,hs,hn⟩

/-- Each of the two values has a fair exact good-case witness on the matching clock. -/
theorem fair_exact (B : Nat) (hB : 1 ≤ B) (v : Fin 2) :
    ∃ M ∈ (protocol B hB).executions, (protocol B hB).env M ∧ (protocol B hB).fair M ∧
      PaddedEcho.HappyCase M (0 : Fin 2) v ∧
      ∃ d ∈ M.history.val, (⟪d⟫ ⊨[M] (symbols B).deliverSlow (0 : Fin 2) v) ∧
        UsesOnly Q d ∧ HonestCone d ∧ AfterProposal (symbols B).toBase d ∧ worldDepth d = B+4 := by
  obtain ⟨M,hM,he,hf,hh,hd⟩ := Clock.fair_exact B hB v
  exact ⟨M,hM,he,⟨hf.1,Local.ForwardRules.of_original hf.2 he.1.1⟩,hh,hd⟩

/-- On this label-sensitive interpretation no competitor with hiding completion,
coverage and environment soundness has a shallow quorum-only honest delivery. -/
theorem lower_bound (B : Nat) (hB : 1 ≤ B) (Proto : Protocol Sig (Fin 4) (symbols B).toBase)
    (hide : Proto.HidingCompletion)
    (covers : ∀ M : Model Sig (Fin 4), M.learner = T → corrOf (symbols B).toBase M = κ (B+4) →
      EnvOK (symbols B).toBase M → Coherent (symbols B).toBase M →
      DepthLE (symbols B).toBase M B → Proto.env M)
    (sound : ∀ M, Proto.env M → EnvOK (symbols B).toBase M)
    {M : Model Sig (Fin 4)} (hM : M ∈ Proto.executions)
    (hT : M.learner = T) (hκ : corrOf (symbols B).toBase M = κ (B+4))
    {d : World (Fin 4) Sig.EventType} (hd : d ∈ M.history.val) {v : Fin 2}
    (hv : ⟪d⟫ ⊨[M] (symbols B).deliverSlow (0 : Fin 2) v)
    (hQ : UsesOnly Q d) (hh : HonestCone d) (ha : AfterProposal (symbols B).toBase d) :
    B+4 ≤ worldDepth d :=
  HidingClockExclusion.Finite.delivery_depth (B+4) B hB Proto hide covers sound hM hT hκ hd hv hQ hh ha

end ModalDistribution.LowerBound.HBB4.Local.MatchingClock
