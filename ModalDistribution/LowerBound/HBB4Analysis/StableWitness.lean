import ModalDistribution.LowerBound.HBB4Analysis.StableSaturation

/-!
# Exact-depth witnesses for the completed stable protocol

The round execution used for the budgeted depth bound also satisfies the
repaired fairness rules. It therefore realizes the exact `B + 4` depth inside
the unconditional finite abstract protocol, for every positive budget.
-/

namespace ModalDistribution.LowerBound.HBB4.Stable

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]

/-- Every repaired forward obligation has a live antecedent. -/
theorem forward_of_no_live {M : Model S P} {σ : ThyHBB4C.ProtocolSignature S}
    (hn : ∀ w : World P S.EventType, ¬ (⟪w⟫ ⊨[M] σ.live)) : ForwardRules M σ := by
  have hs : ∀ (w : World P S.EventType) (φ : Formula S),
      ¬ (⟪w⟫ ⊨[M] ↕ᶠ (σ.live ∧ᶠ φ)) := by
    intro w φ h
    obtain ⟨t, _, _, ht⟩ := (Sat.sometime M w _).mp h
    exact hn t ((Sat.and ..).mp ht).1
  exact {
    echo! := by intro w _ v h; exact (hs w _ h).elim
    vote0E! := by intro t _ l v h _ _; exact (hn t h).elim
    vote0V! := by intro t _ l s v h _ _ _; exact (hn t h).elim
    voteN! := by intro t _ l v n _ h _ _; exact (hn t h).elim
    deliverSlow! := by intro w _ l v h; exact (hs w _ h).elim
    deliverFast! := by intro w _ l v h; exact (hs w _ h).elim }

/-- Erasing liveness satisfies repaired fairness as well as the restricted
knowledge theory. This does not assert the original completion property. -/
theorem stripLive_fair (σ : ThyHBB4C.ProtocolSignature S) (M : Model S P) :
    Fair σ (stripLive σ M) :=
  ⟨stripLive_thyLive M, forward_of_no_live (stripLive_not_live M)⟩

theorem rounds_fair {V : Type} (π : Params (Rounds.signature V) P) (B : Nat) :
    Fair (Rounds.symbols B) (Rounds.model π B) :=
  stripLive_fair (Rounds.symbols B) (Rounds.rawModel π B)

/-- The previously constructed full round execution satisfies the repaired
backward, environment, forward and knowledge rules simultaneously. -/
theorem rounds_rules {V : Type} (π : Params (Rounds.signature V) P) (B : Nat)
    (hD : π.D = B + 1) : ProtocolRules (Rounds.model π B) (Rounds.symbols B) :=
  toRules (Rounds.backward π B) (Rounds.environment π B hD) (rounds_fair π B)

/-- A fair execution of the unconditional correct finite protocol attains the
budgeted bound, with exactly the hypotheses used by the general lower bound.
The designated delivery is by fuse `2`; fuse `1` makes the initial proposal. -/
theorem finite_fair_exact_witness (B : Nat) (hB : 1 ≤ B) :
    ∃ M ∈ (finiteProtocol B).executions,
      (finiteProtocol B).env M ∧ (finiteProtocol B).fair M ∧
      ∃ d ∈ M.history.val,
        (⟪d⟫ ⊨[M] (Rounds.symbols B).deliverSlow
          ((Rounds.finiteParams B).g 0) ((Rounds.finiteParams B).g 0)) ∧
        UsesOnly (Rounds.finiteParams B).Q d ∧ HonestCone d ∧
        AfterProposal (Rounds.symbols B).toBase d ∧ worldDepth d = B + 4 := by
  let π := Rounds.finiteParams B
  have h2 : 2 ≤ π.D := by change 2 ≤ B + 1; omega
  have hp : π.f 2 ∈ π.Q := π.mem_Q.mpr ⟨2, ⟨by omega, h2⟩, rfl⟩
  have hne : π.f 2 ≠ π.f 1 := π.f_ne h2 π.D_pos (by omega)
  refine ⟨Rounds.model π B, Rounds.backward π B,
    ⟨Rounds.environment π B rfl, Rounds.model_topology π B, Rounds.model_correlation π B⟩,
    rounds_fair π B, Rounds.event π B (B + 3) (π.f 2),
    Rounds.event_mem π B (by omega) ((Rounds.mem_actors_pos π (by omega)).mpr hp),
    Rounds.slow_actual π B hp, Rounds.uses_only π B hp, Rounds.honest_cone π B hp,
    Rounds.after_proposal π B hp hne, ?_⟩
  exact Rounds.height_time π B (B + 3)

/-- The same exact-depth event remains in a fair completion with precisely the
distinguished quorum live. Thus attaining the bound does not require an empty
live set. Completion only adds worlds; it preserves the measured causal cone. -/
theorem finite_live_exact_witness (B : Nat) (hB : 1 ≤ B) :
    ∃ M ∈ (finiteProtocol B).executions,
      (finiteProtocol B).env M ∧ (finiteProtocol B).fair M ∧
      (∀ p h, IsLive (Rounds.symbols B).toBase M p h ↔ p ∈ (Rounds.finiteParams B).Q) ∧
      ∃ d ∈ M.history.val,
        (⟪d⟫ ⊨[M] (Rounds.symbols B).deliverSlow
          ((Rounds.finiteParams B).g 0) ((Rounds.finiteParams B).g 0)) ∧
        UsesOnly (Rounds.finiteParams B).Q d ∧ HonestCone d ∧
        AfterProposal (Rounds.symbols B).toBase d ∧ worldDepth d = B + 4 := by
  let π := Rounds.finiteParams B
  have h2 : 2 ≤ π.D := by change 2 ≤ B + 1; omega
  have hp : π.f 2 ∈ π.Q := π.mem_Q.mpr ⟨2, ⟨by omega, h2⟩, rfl⟩
  have hne : π.f 2 ≠ π.f 1 := π.f_ne h2 π.D_pos (by omega)
  obtain ⟨M, hb, hf, he, hT, hκ, hlive, hsub, _⟩ :=
    Construction.finite_completion B (Rounds.model π B) (Rounds.backward π B)
      (Rounds.environment π B rfl) (Rounds.model_topology π B) (Rounds.model_correlation π B)
      π.Q (fun p _ => Rounds.sequential π B (B + 4) p)
  let d := Rounds.event π B (B + 3) (π.f 2)
  have hd : d ∈ (Rounds.model π B).history.val :=
    Rounds.event_mem π B (by omega) ((Rounds.mem_actors_pos π (by omega)).mpr hp)
  refine ⟨M, hb,
    ⟨he, hT.trans (Rounds.model_topology π B), hκ.trans (Rounds.model_correlation π B)⟩,
    hf, hlive, d, hsub d hd, ofEvent_transfer (Rounds.slow_actual π B hp) (hsub d hd),
    Rounds.uses_only π B hp, Rounds.honest_cone π B hp, Rounds.after_proposal π B hp hne, ?_⟩
  exact Rounds.height_time π B (B + 3)

end ModalDistribution.LowerBound.HBB4.Stable
