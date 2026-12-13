import ModalDistribution.LowerBound.Recovery.OwnVoteRecovery

/-!
# Exact honest depth for the own-vote protocol

The measured delivery is already in the round prefix. Completion preserves its
exact causal past while making the main quorum live and satisfying `ThyLive`.
-/

namespace ModalDistribution.LowerBound.HBB4.OwnVoteRecovery

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

theorem rounds_executions (π : Params (Rounds.signature V) P) (r : Nat) :
    Executions π r (Rounds.model π r) := by
  intro w hw
  refine ⟨Stable.Construction.local_of_backward (Rounds.backward π r) hw, ?_, ?_, ?_⟩
  · cases he : w.event with
    | none => exact he ▸ Form.null
    | some E =>
      obtain ⟨k, _, p, _, rfl, hlabel⟩ := Rounds.event_index π r (ofEvent_iff.mpr ⟨he, hw⟩)
      rcases Rounds.label_cases π r hlabel with ⟨_, rfl⟩ | ⟨_, rfl⟩ |
          ⟨n, _, _, rfl⟩ | ⟨_, rfl⟩
      · exact hlabel ▸ Form.propose _
      · exact hlabel ▸ Form.echo _
      · exact hlabel ▸ Form.vote n _ _
      · exact hlabel ▸ Form.deliver _ _
  · intro n l v he
    obtain ⟨p, heq, hl, _, _, hp⟩ := Rounds.vote_world π r (ofEvent_iff.mpr ⟨he, hw⟩)
    rw [heq, hl]
    exact hp
  · intro i hi n v _ _ he
    obtain ⟨_, _, hl, _⟩ := Rounds.vote_world π r (ofEvent_iff.mpr ⟨he, hw⟩)
    exact (π.g_fuse_ne_zero hi hl).elim

theorem rounds_environment (π : Params (Rounds.signature V) P) (r : Nat)
    (hD : π.D = r + 2) : Environment π r (Rounds.model π r) := by
  refine ⟨?_, Rounds.model_topology π r, Rounds.model_correlation π r⟩
  apply env_of_budget (Rounds.symbols (r + 1)) (B := r + 1)
    (fun _ => Nat.le_refl _) (Rounds.model π r) (Rounds.envOK π r)
    (π.coherent (Rounds.model_correlation π r))
  intro l
  have hd := π.depthLE_of_envOK (Rounds.model_topology π r)
    (Rounds.model_correlation π r) (Rounds.envOK π r) l
  simp only [hD] at hd; exact hd

theorem rounds_unique_proposal (π : Params (Rounds.signature V) P) (r : Nat) :
    UniqueOccurrence (Rounds.model π r) (Rounds.symbols r).propose := by
  refine ⟨π.g 0, ?_, ?_⟩
  · exact ⟨Rounds.event π r 0 (π.f 1),
      Rounds.event_mem π r (by omega) (Rounds.first_actor π 0),
      Rounds.actual π r (by omega) (Rounds.first_actor π 0) rfl⟩
  · intro u ⟨w, hw, hprop⟩
    obtain ⟨k, _, p, _, rfl, he⟩ := Rounds.event_index π r hprop
    rcases Rounds.label_cases π r he with ⟨_, he⟩ | ⟨_, he⟩ | ⟨n, _, _, he⟩ | ⟨_, he⟩ <;>
      simp [Rounds.symbols] at he
    exact he

/-- Every finite fuse topology with `D = r + 2` admits a fair, honest,
main-quorum-only delivery at exact depth `r + 4`. Its live main quorum sees the
unique proposed value, so the Happy Termination antecedent is nonvacuous. -/
theorem exact_witness (π : Params (Rounds.signature V) P) (r : Nat) (hD : π.D = r + 2)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    ∃ M ∈ (protocol π r hD participants hparticipants values hvalues).executions,
      (protocol π r hD participants hparticipants values hvalues).env M ∧
      (protocol π r hD participants hparticipants values hvalues).fair M ∧
      (∀ p h, IsLive (Rounds.symbols r).toBase M p h ↔ p ∈ π.Q) ∧
      UniqueOccurrence M (Rounds.symbols r).propose ∧
      (∃ e ∈ M.history.val, (⟪e⟫ ⊨[M] (Rounds.symbols r).live) ∧
        ObservedAt M e ((Rounds.symbols r).propose (π.g 0))) ∧
      ∃ d ∈ M.history.val,
        (⟪d⟫ ⊨[M] (Rounds.symbols r).deliverSlow (π.g 0) (π.g 0)) ∧
        UsesOnly π.Q d ∧ HonestCone d ∧ AfterProposal (Rounds.symbols r).toBase d ∧
        worldDepth d = r + 4 := by
  let M₀ := Rounds.model π r
  have h2 : 2 ≤ π.D := by omega
  have hp2 : π.f 2 ∈ π.Q := π.mem_Q.mpr ⟨2, ⟨by omega, h2⟩, rfl⟩
  have hne : π.f 2 ≠ π.f 1 := π.f_ne h2 π.D_pos (by omega)
  obtain ⟨M, hb, hf, he, hT, hκ, hlive, hsub, hnew⟩ := completion π r hD participants
    hparticipants values hvalues M₀ (rounds_executions π r) (rounds_environment π r hD)
    π.Q Set.univ (fun q _ => Rounds.sequential π r (r + 4) q)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial)
  let s := Rounds.event π r 0 (π.f 1)
  have hs : s ∈ M₀.history.val := Rounds.event_mem π r (by omega) (Rounds.first_actor π 0)
  have hsProp : ⟪s⟫ ⊨[M₀] (Rounds.symbols r).propose (π.g 0) :=
    Rounds.actual π r (by omega) (Rounds.first_actor π 0) rfl
  have hU : UniqueOccurrence M (Rounds.symbols r).propose := by
    obtain ⟨_, _, hOnly⟩ := rounds_unique_proposal π r
    refine ⟨π.g 0, ⟨s, hsub s hs, ofEvent_transfer hsProp (hsub s hs)⟩, ?_⟩
    intro u ⟨e, he, hProp⟩
    by_cases heold : e ∈ M₀.history.val
    · have hValue := hOnly u ⟨e, heold, ofEvent_transfer hProp heold⟩
      have hInitial := hOnly (π.g 0) ⟨s, hs, hsProp⟩
      exact hValue.trans hInitial.symm
    · exact ((hnew e he heold).2.1 u (ofEvent_iff.mp hProp).1).elim
  let e := Rounds.event π r 1 (π.f 2)
  have he₀ : e ∈ M₀.history.val := Rounds.event_mem π r (by omega)
    ((Rounds.mem_actors_pos π (by omega)).mpr hp2)
  have hO : ∃ e ∈ M.history.val, (⟪e⟫ ⊨[M] (Rounds.symbols r).live) ∧
      ObservedAt M e ((Rounds.symbols r).propose (π.g 0)) := by
    refine ⟨e, hsub e he₀, (hlive _ _).mpr hp2, s, ?_,
      ofEvent_transfer hsProp (hsub s hs)⟩
    exact Rounds.event_mem π r (by omega) (Rounds.first_actor π 0)
  let d := Rounds.event π r (r + 3) (π.f 2)
  have hd : d ∈ M₀.history.val := Rounds.event_mem π r (by omega)
    ((Rounds.mem_actors_pos π (by omega)).mpr hp2)
  exact ⟨M, hb, he, hf, hlive, hU, hO, d, hsub d hd,
    ofEvent_transfer (Rounds.slow_actual π r hp2) (hsub d hd),
    Rounds.uses_only π r hp2, Rounds.honest_cone π r hp2,
    Rounds.after_proposal π r hp2 hne, Rounds.height_time π r (r + 3)⟩

theorem delivery_lower_bound (π : Params (Rounds.signature V) P) (r : Nat)
    (hD : π.D = r + 2) (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    ∀ M ∈ (protocol π r hD participants hparticipants values hvalues).executionsOn π.T π.κ,
      ∀ d ∈ M.history.val, ∀ v : V,
        (⟪d⟫ ⊨[M] (Rounds.symbols r).deliverSlow (π.g 0) v) →
        UsesOnly π.Q d → HonestCone d → AfterProposal (Rounds.symbols r).toBase d →
        r + 4 ≤ worldDepth d := by
  intro M hM d hd v hDel hQ hHon hAfter
  have hh := fuse_depth_lower_bound_proposal
    (protocol π r hD participants hparticipants values hvalues)
    (protocol_correct π r hD participants hparticipants values hvalues) π (by omega)
    (fun N hT hκ hE hC hdepth => protocol_covers π r hD participants hparticipants values
      hvalues N hT hκ hE hC (by simp only [hD] at hdepth; exact hdepth))
    (fun _ he => he.1.1.correlationSeq) M hM d hd v hDel hQ hHon hAfter
  omega

open Rounds in
/-- The own-vote recovery protocol on the canonical finite fuse topology at any
positive budget. The decision rank is one below the budget. -/
def finiteProtocol (B : Nat) (hB : 1 ≤ B) :
    Protocol (signature (Fin (B + 3))) (Fin (B + 2)) (symbols (B - 1)).toBase :=
  protocol (finiteParams B) (B - 1) (by change B + 1 = B - 1 + 2; omega)
    (List.finRange (B + 2)) (fun p => List.mem_ofFn.mpr ⟨p, rfl⟩)
    (List.finRange (B + 3)) (fun v => List.mem_ofFn.mpr ⟨v, rfl⟩)

theorem finiteProtocol_correct (B : Nat) (hB : 1 ≤ B) : (finiteProtocol B hB).Correct :=
  protocol_correct _ _ _ _ _ _ _

theorem finiteProtocol_hidingCompletion (B : Nat) (hB : 1 ≤ B) :
    (finiteProtocol B hB).HidingCompletion := hidingCompletion _ _ _ _ _ _ _

/-- On the original communication interface, the fully correct protocol with
hiding completion attains `B + 3` with its main quorum live. -/
theorem finite_depth_tight (B : Nat) (hB : 1 ≤ B) :
    ∃ M ∈ (finiteProtocol B hB).executions,
      (finiteProtocol B hB).env M ∧ (finiteProtocol B hB).fair M ∧
      (∀ p h, IsLive (Rounds.symbols (B - 1)).toBase M p h ↔ p ∈ (Rounds.finiteParams B).Q) ∧
      UniqueOccurrence M (Rounds.symbols (B - 1)).propose ∧
      (∃ e ∈ M.history.val, (⟪e⟫ ⊨[M] (Rounds.symbols (B - 1)).live) ∧
        ObservedAt M e ((Rounds.symbols (B - 1)).propose ((Rounds.finiteParams B).g 0))) ∧
      ∃ d ∈ M.history.val,
        (⟪d⟫ ⊨[M] (Rounds.symbols (B - 1)).deliverSlow
          ((Rounds.finiteParams B).g 0) ((Rounds.finiteParams B).g 0)) ∧
        UsesOnly (Rounds.finiteParams B).Q d ∧ HonestCone d ∧
        AfterProposal (Rounds.symbols (B - 1)).toBase d ∧ worldDepth d = B + 3 := by
  have hdepth : B - 1 + 4 = B + 3 := by omega
  have hw := exact_witness (Rounds.finiteParams B) (B - 1)
    (by change B + 1 = B - 1 + 2; omega)
    (List.finRange (B + 2)) (fun p => List.mem_ofFn.mpr ⟨p, rfl⟩)
    (List.finRange (B + 3)) (fun v => List.mem_ofFn.mpr ⟨v, rfl⟩)
  simp only [hdepth] at hw
  exact hw

end ModalDistribution.LowerBound.HBB4.OwnVoteRecovery
