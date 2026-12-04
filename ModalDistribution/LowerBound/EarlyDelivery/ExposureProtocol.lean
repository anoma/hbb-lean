import ModalDistribution.LowerBound.EarlyDelivery.ExposureCompletion

/-! # A correct early-delivery protocol on finite exposure-based topologies -/
namespace ModalDistribution.LowerBound.Exposure
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open ModalDistribution.LowerBound.HBB4
open scoped Formula PreHistory
variable {P V : Type} [Nonempty P]
namespace Construction
variable (π : Context V P) (B : Nat) (Live : Set P)
theorem close_observed (M₀ : Model (signature V) P)
    (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (H : History P (signature V).EventType) (hg : Good π B M₀ Live H) :
    Good π B M₀ Live (ObservationClosure.twice H ps) ∧
      HBB4.Early.AllAtomsObserved (ObservationClosure.twice H ps) Live := by
  refine ⟨close_good π B Live M₀ H ps hps hg.backward hg.environment
    hg.subset hg.sequential hg.newOnly ?_, HBB4.Early.allAtomsObserved_twice H Live ps hps⟩
  intro p hp
  have hl := (run_live π B Live H (finalWorld (run π B Live H) p)).mpr hp
  exact thyLive_liveSeq hg.thyLive (PreHistory.happensBeforeEq_refl _) hl

/-- Finite saturation can preserve complete event dissemination in addition to
the repaired forward rules. No assumption is made on ranks in the prefix. -/
theorem fair_good_observed (M₀ : Model (signature V) P)
    (hb : BackwardRules M₀ (symbols B)) (he : Env (symbols B) M₀)
    (hT : M₀.learner = π.T) (hκ : corrOf (symbols B).toBase M₀ = π.κ)
    (hlive : ∀ p ∈ Live, isSequential (Event := (signature V).EventType) p M₀.history.val)
    (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (vs : List V) (hvs : ∀ v, v ∈ vs) :
    ∃ H, Good π B M₀ Live H ∧ Stable.Fair (symbols B) (run π B Live H) ∧
      HBB4.Early.AllAtomsObserved H Live := by
  let pairs := ps.flatMap (fun p => (actions vs B).map (fun a => (p, a)))
  let good := fun H => Good π B M₀ Live H ∧ HBB4.Early.AllAtomsObserved H Live
  have initial : ∃ H, good H :=
    ⟨ObservationClosure.twice M₀.history ps,
      initial_good π B Live M₀ hb he hT hκ hlive ps hps,
      HBB4.Early.allAtomsObserved_twice M₀.history Live ps hps⟩
  obtain ⟨H, hg, hsat⟩ := FiniteSaturation.exists_saturated pairs good
    (fun H x => Present H x.1 x.2) (fun H x => Eligible π B Live H x.1 x.2) initial (by
      intro H hg x _ hx _
      obtain ⟨K, hK, hsub, hpresent⟩ := grow_good π B Live M₀ ps hps H hg.1 x.1 x.2 hx
      have hclosed := close_observed π B Live M₀ ps hps K hK
      refine ⟨ObservationClosure.twice K ps, hclosed, ?_,
        present_mono (ObservationClosure.subset_twice K ps) hpresent⟩
      intro y hy
      exact present_mono (fun w hw => ObservationClosure.subset_twice K ps w (hsub w hw)) hy)
  refine ⟨H, hg.1, ⟨hg.1.thyLive, forward_of_saturated π B Live H ?_⟩, hg.2⟩
  intro p a ha
  apply hsat (p, a) _ ha
  exact List.mem_flatMap.mpr ⟨p, (hps p).mpr ha.1,
    List.mem_map.mpr ⟨a, actions_complete vs hvs B a, rfl⟩⟩



/-- The stronger dissemination fairness still admits finite completion on the
exposure-based topology. -/
theorem completion (π : Context V P) (B : Nat)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    HBB4.Early.Completion (symbols B) π.T π.κ := by
  classical
  intro M₀ hb he hT hκ Live hlive
  let ps := participants.filter (fun p => decide (p ∈ Live))
  have hps : ∀ p, p ∈ ps ↔ p ∈ Live := by
    intro p
    simp only [ps, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hparticipants p, h⟩⟩
  obtain ⟨H, hg, hf, ho⟩ := fair_good_observed π B Live M₀ hb he hT hκ hlive ps hps
    values hvalues
  refine ⟨run π B Live H, hg.backward, ⟨hf, ?_⟩, hg.environment, hT.symm,
    (run_correlation π B Live H).trans hκ.symm, π.mkModel_isLive (symbols B).toBase H Live, hg.subset, hg.newOnly⟩
  intro p hp s hs E hE
  exact ho p ((run_live π B Live H (finalWorld (run π B Live H) p)).mp hp) s hs E hE

theorem stable_completion (π : Context V P) (B : Nat)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    Stable.Completion (symbols B) π.T π.κ := by
  intro M hb he hT hκ Live hlive
  obtain ⟨N, hbN, hfN, heN, hTN, hκN, hlN, hsN, hnN⟩ :=
    completion π B participants hparticipants values hvalues M hb he hT hκ Live hlive
  exact ⟨N, hbN, hfN.1, heN, hTN, hκN, hlN, hsN, hnN⟩

end Construction

/-- The early-delivery protocol on a finite exposure-based topology. Its stronger fairness
is permitted by the literal five-property abstract `Protocol` definition. -/
def protocol (π : Context V P) (B : Nat)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    Protocol (signature V) P (HBB4.Early.deliverySymbols B) where
  executions := fun M => BackwardRules M (symbols B)
  env := fun M => Env (symbols B) M ∧ M.learner = π.T ∧ corrOf (symbols B).toBase M = π.κ
  fair := HBB4.Early.Fair (symbols B)
  fair_sequential := by
    intro M hf p hp
    have hax := thyLive_liveSeq hf.1.1 (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _)
    exact (Sat.seq M _).mp (Sat.imp_elim M _ hax hp)
  fair_observes := by
    intro M hf p hp w hw E hE _
    obtain ⟨t, ht, htp, hwt⟩ := hf.2 p hp w hw E hE
    exact ⟨t, ht, htp, w, hwt, ofEvent_iff.mpr ⟨hE, hw⟩⟩
  local_closure :=
    (Stable.stableProtocol (symbols B) (Construction.distinct_symbols B) π.T π.κ
      (Construction.stable_completion π B participants hparticipants values hvalues)).local_closure
  propose_free :=
    (Stable.stableProtocol (symbols B) (Construction.distinct_symbols B) π.T π.κ
      (Construction.stable_completion π B participants hparticipants values hvalues)).propose_free
  fair_completion := by
    intro M hb henv Live hlive
    obtain ⟨M', hb', hf, he, hT, hκ, hLive, hsub, hnew⟩ :=
      Construction.completion π B participants hparticipants values hvalues
        M hb henv.1 henv.2.1 henv.2.2 Live hlive
    exact ⟨M', hb', hf, ⟨he, hT.trans henv.2.1, hκ.trans henv.2.2⟩,
      hT, hκ, hLive, hsub, hnew⟩

theorem protocol_correct (π : Context V P) (B : Nat)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    (protocol π B participants hparticipants values hvalues).Correct := by
  refine ⟨?_, ?_, ?_⟩
  · intro M hb henv a b v u hab hv hu
    exact HBB4.Early.vote_agreement B hb henv.1 hab hv hu
  · intro M hb henv hf l v hQ hU hO p hp
    exact HBB4.Early.livenessOne_vote (Construction.distinct_symbols B)
      (Stable.toRules hb henv.1 hf.1) hQ hU hO p hp
  · intro M hb henv hf a b v hC hQ hv p hp
    exact HBB4.Early.livenessTwo_vote (Construction.distinct_symbols B)
      (Stable.toRules hb henv.1 hf.1) hf.2 hC hQ hv p hp


/-- Every standard model on the selected pair is covered by the environment. -/
theorem protocol_covers (π : Context V P) (B : Nat)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values)
    (M : Model (signature V) P) (hT : M.learner = π.T)
    (hκ : corrOf (Early.deliverySymbols B) M = π.κ)
    (he : EnvOK (Early.deliverySymbols B) M)
    (hc : Coherent (Early.deliverySymbols B) M)
    (hd : DepthLE (Early.deliverySymbols B) M B) :
    (protocol π B participants hparticipants values hvalues).env M :=
  ⟨env_of_budget (symbols B) (B := B) (fun _ => Nat.le_refl _) M he
    ⟨hc.symm, hc.trans, hc.past, hc.mono⟩ hd, hT, hκ⟩

end ModalDistribution.LowerBound.Exposure
