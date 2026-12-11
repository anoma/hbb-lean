import ModalDistribution.LowerBound.EarlyDelivery.ExposureProtocol
import ModalDistribution.LowerBound.FiniteHistories.QuorumRounds

/-! # Exact-depth live witnesses for every nonsingleton quorum -/
namespace ModalDistribution.LowerBound.Exposure
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open ModalDistribution.LowerBound.HBB4
open scoped Formula PreHistory
variable {P V : Type} [Nonempty P]

/-- Every nonsingleton quorum admits the claimed honest `B + 3` good case,
with precisely that quorum live and a unique proposal of the measured value. -/
theorem exact_witness (π : Context V P) (B : Nat)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values)
    (hExists : ∃ M : Model (signature V) P,
      Env (symbols B) M ∧ M.learner = π.T ∧ corrOf (symbols B).toBase M = π.κ)
    (l v : V) (Q : Set P) (hQ : Q ∈ (π.T l).quorums)
    (q₀ q₁ : P) (hq₀ : q₀ ∈ Q) (hq₁ : q₁ ∈ Q) (hne : q₁ ≠ q₀) :
    let Proto := protocol π B participants hparticipants values hvalues
    ∃ M ∈ Proto.executions, Proto.env M ∧ Proto.fair M ∧
      (∀ p h, IsLive (Early.deliverySymbols B) M p h ↔ p ∈ Q) ∧
      UniqueOccurrence M (Early.deliverySymbols B).propose ∧
      (∃ e ∈ M.history.val, (⟪e⟫ ⊨[M] (Early.deliverySymbols B).live) ∧
        ObservedAt M e ((Early.deliverySymbols B).propose v)) ∧
      ∃ d ∈ M.history.val,
        (⟪d⟫ ⊨[M] (Early.deliverySymbols B).deliver l v) ∧
        UsesOnly Q d ∧ HonestCone d ∧ AfterProposal (Early.deliverySymbols B) d ∧
        worldDepth d = B + 3 := by
  classical
  dsimp only
  let ps := participants.filter (fun p => decide (p ∈ Q))
  have hps : ∀ p, p ∈ ps ↔ p ∈ Q := by
    intro p
    simp only [ps, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hp => ⟨hparticipants p, hp⟩⟩
  let acts := QuorumRounds.actors ps q₀
  let lab := QuorumRounds.label l v
  let H := QuorumRounds.history ps q₀ l v (B + 3)
  let M₀ := Construction.run π B Q H
  have hseq : ∀ p, isSequential (Event := (signature V).EventType) p H.val :=
    Layers.sequential acts lab (B + 3)
  have hb : BackwardRules M₀ (symbols B) :=
    QuorumRounds.backward ps q₀ l v hps hQ B M₀ rfl rfl
  obtain ⟨Mbase, hebase, hTbase, hκbase⟩ := hExists
  have he : Env (symbols B) M₀ :=
    env_honest (S := signature V) π.F (M := M₀) hTbase.symm hκbase
      (Construction.run_correlation π B Q H) hebase hseq
  obtain ⟨M, hbM, hfM, heM, hTM, hκM, hlM, hsub, hnew⟩ :=
    Construction.completion π B participants hparticipants values hvalues
      M₀ hb he rfl (Construction.run_correlation π B Q H) Q (fun p _ => hseq p)
  have evmem (k : Nat) (hk : k < B + 3) (p : P) (hp : p ∈ acts k) :
      Layers.event acts lab k p ∈ M.history.val :=
    hsub _ (Layers.event_mem acts lab hk hp)
  have hp₀ : q₀ ∈ acts 0 := by simp [acts, QuorumRounds.actors]
  have positive (k : Nat) (hk : 0 < k) (p : P) (hp : p ∈ Q) : p ∈ acts k := by
    change p ∈ QuorumRounds.actors ps q₀ k
    rw [QuorumRounds.actors, ite_eq_right (by omega)]
    exact (hps p).mpr hp
  let prop := Layers.event acts lab 0 q₀
  have hprop : prop ∈ M.history.val := evmem 0 (by omega) q₀ hp₀
  have hpropE : prop.event = .some ⟨(symbols B).proposeSymb, [v]⟩ := rfl
  have hpropSat : ⟪prop⟫ ⊨[M] (symbols B).propose v := ofEvent_iff.mpr ⟨hpropE, hprop⟩
  have hUnique : UniqueOccurrence M (symbols B).propose := by
    refine ⟨v, ⟨prop, hprop, hpropSat⟩, ?_⟩
    intro u ⟨t, ht, hE⟩
    have ht₀ : t ∈ M₀.history.val := by
      by_cases hold : t ∈ M₀.history.val
      · exact hold
      · exact False.elim ((hnew t ht hold).2 u (ofEvent_iff.mp hE).1)
    obtain ⟨k, _, p, _, rfl⟩ := (Layers.mem_time acts lab t (B + 3)).mp ht₀
    have hk : lab k = .some ⟨.propose, [u]⟩ := (ofEvent_iff.mp hE).1
    rcases k with _ | _ | k
    · simpa [lab, QuorumRounds.label] using hk.symm
    · simp [lab, QuorumRounds.label] at hk
    · simp [lab, QuorumRounds.label] at hk
  let echo := Layers.event acts lab 1 q₁
  have hecho : echo ∈ M.history.val := evmem 1 (by omega) q₁ (positive 1 (by omega) q₁ hq₁)
  have hobs : ObservedAt M echo ((symbols B).propose v) :=
    ⟨prop, Layers.event_mem acts lab (by omega) hp₀, hpropSat⟩
  let d := Layers.event acts lab (B + 2) q₁
  have hd : d ∈ M₀.history.val := Layers.event_mem acts lab (by omega)
    (positive (B + 2) (by omega) q₁ hq₁)
  have cone_sub : cone d ⊆ H.val := by
    intro t ht
    rcases mem_cone.mp ht with rfl | ht
    · exact hd
    · exact Layers.time_subset acts lab (by omega) t ht
  refine ⟨M, hbM, ⟨heM, hTM, hκM.trans (Construction.run_correlation π B Q H)⟩, hfM, hlM, hUnique,
    ⟨echo, hecho, (hlM q₁ echo.time).mpr hq₁, hobs⟩,
    d, hsub d hd, ofEvent_iff.mpr ⟨rfl, hsub d hd⟩, ⟨hq₁, ?_⟩, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨k, _, p, hp, rfl⟩ := (Layers.mem_time acts lab t (B + 2)).mp ht
    by_cases hk : k = 0
    · subst k
      have hpeq : p = q₀ := by simpa [acts, QuorumRounds.actors] using hp
      exact hpeq ▸ hq₀
    · exact (hps p).mp (by simpa [acts, QuorumRounds.actors, hk] using hp)
  · intro p t u ht hu htp hup
    exact hseq p t u (cone_sub t ht) (cone_sub u hu) htp hup
  · intro t ht htp
    obtain ⟨k, _, p, hp, rfl⟩ := (Layers.mem_time acts lab t (B + 3)).mp (cone_sub t ht)
    have hpeq : p = q₁ := htp
    have hk : 0 < k := by
      by_cases hz : k = 0
      · subst k
        have hp₀' : p = q₀ := by simpa [acts, QuorumRounds.actors] using hp
        exact False.elim (hne (hpeq.symm.trans hp₀'))
      · omega
    exact ⟨prop, Layers.event_mem acts lab hk hp₀, v, hpropE⟩
  · change PreHistory.height (Layers.time acts lab (B + 2)) = B + 3
    have hneA : ∀ k, ∃ p, p ∈ acts k := by
      intro k
      by_cases hk : k = 0
      · subst k; exact ⟨q₀, hp₀⟩
      · exact ⟨q₀, positive k (by omega) q₀ hq₀⟩
    exact Layers.height_time acts lab hneA (B + 2)

end ModalDistribution.LowerBound.Exposure
