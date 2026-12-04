import ModalDistribution.LowerBound.Clocks.EchoProtocol

/-! # Echo completion before imposing an environment

The echo saturation proof needs no correlation assumptions. It preserves the
set of sequential participants, adds no proposals, and respects a hidden cut.
An environment can therefore be checked after this concrete completion, using
properties sharper than arbitrary-history scheduling stability.
-/

namespace ModalDistribution.LowerBound.PaddedEcho.Completion

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds (signature)
open HBB4.Stable.Construction (append mem_append append_subset append_mem)
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

/-- Complete every finite prefix while retaining any prescribed hidden worlds. -/
theorem complete_history (T : Topology (signature V) P) (κ : Correlation (signature V) P)
    (N : Nat)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values)
    (M : Model (signature V) P) (hr : Rules M.learner N M.history)
    (hT : M.learner = T) (hκ : corrOf symbols M = κ)
    (Live : Set P) (Vis : Set (World P (signature V).EventType))
    (hlive : ∀ p ∈ Live, isSequential (Event := (signature V).EventType) p M.history.val)
    (hdown : ∀ t ∈ M.history.val, t ∈ Vis → ∀ u, u ≪ t → u ∈ Vis)
    (hvisible : ∀ t ∈ M.history.val, t.place ∈ Live → t ∈ Vis) :
    ∃ M', Rules M'.learner N M'.history ∧ Fair M' ∧
      M'.learner = M.learner ∧ corrOf symbols M' = corrOf symbols M ∧
      (∀ p h, IsLive symbols M' p h ↔ p ∈ Live) ∧ M.history.val ⊆ M'.history.val ∧
      (∀ p, isSequential p M'.history.val ↔ isSequential p M.history.val) ∧
      ∀ w ∈ M'.history.val, w ∉ M.history.val → w.place ∈ Live ∧
        (∀ v, w.event ≠ .some ⟨.propose,[v]⟩) ∧
        ∀ u, u ≪ w → u ∈ M.history.val → u ∈ Vis := by
  classical
  let W := filterHist M.history Vis (fun t ht hv u hu => hdown t ht hv u hu)
  have hWA : W.val ⊆ M.history.val := fun t ht => (mem_filterHist.mp ht).1
  have hvis : ∀ t ∈ M.history.val, t.place ∈ Live → t ∈ W.val :=
    fun t ht hp => mem_filterHist.mpr ⟨ht,hvisible t ht hp⟩
  let ps := participants.filter (fun p => decide (p ∈ Live))
  have hps : ∀ p, p ∈ ps ↔ p ∈ Live := by
    intro p
    simp only [ps,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨hparticipants p,h⟩⟩
  have initial : Good T N M.history W Live W := by
    refine ⟨?_,fun _ ht => ht,fun _ ht _ => ht,?_,?_⟩
    · intro t ht E hE
      exact hT ▸ hr t (hWA t ht) E hE
    · intro t ht hn
      exact (hn (hWA t ht)).elim
    · intro p
      exact ⟨fun hs => isSequential_of_events_in
        (fun t ht _ => mem_unionHist.mpr (Or.inl ht)) hs,
        fun hs => isSequential_of_events_in (fun t ht _ => by
          rcases mem_unionHist.mp ht with ht | ht
          · exact ht
          · exact hWA t ht) hs⟩
  let pairs := ps.flatMap (fun p => (actions values).map (fun a => (p,a)))
  obtain ⟨H,hg,hsat⟩ := FiniteSaturation.exists_saturated pairs
    (Good T N M.history W Live) (fun H x => Present H x.1 x.2)
    (fun H x => Eligible T Live H x.1 x.2) ⟨W,initial⟩ (by
      intro H hg x _ hx _
      obtain ⟨K,hK,hsub,hnew⟩ := grow hg hvis hx
      exact ⟨K,hK,fun y hy => present_mono hsub hy,hnew⟩)
  have sat : ∀ p a, Eligible T Live H p a → Present H p a := by
    intro p a ha
    exact hsat (p,a) (List.mem_flatMap.mpr ⟨p,(hps p).mpr ha.1,
      List.mem_map.mpr ⟨a,actions_complete values hvalues a,rfl⟩⟩) ha
  let C := ObservationClosure.twice H ps
  let F := unionHist M.history C
  let M' := run T κ Live F
  have hC := good_twice hg hvis ps hps
  have hCF : C.val ⊆ F.val := fun t ht => mem_unionHist.mpr (Or.inr ht)
  have hliveC : ∀ t ∈ F.val, t.place ∈ Live → t ∈ C.val := by
    intro t ht hp
    rcases mem_unionHist.mp ht with ht | ht
    · exact hC.subset t (hvis t ht hp)
    · exact ht
  have hFR : Rules T N F := by
    intro t ht E hE
    rcases mem_unionHist.mp ht with ht | ht
    · exact hT ▸ hr t ht E hE
    · exact hC.rules t ht E hE
  have htLive : Theory.Valid (M := M') (ThyLive symbols.liveSymb) :=
    HiddenObservation.thyLive hCF
      (fun w => (run_live T κ Live F w).trans (hps w.place).symm)
      (fun t ht hp => hliveC t ht ((hps t.place).mp hp))
      (fun p hp => (hC.sequential p).mpr (hlive p ((hps p).mp hp)))
  have atomH : ∀ t ∈ F.val, t.place ∈ Live → ∀ u ∈ t.time, ∀ E,
      u.event = .some E → u ∈ H.val := by
    intro t ht hp u hu E hE
    exact ObservationClosure.twice_atom_original
      (C.time_subset (hliveC t ht hp) u hu) hE
  have present_occ : ∀ p a, Present H p a →
      OccursAt M' p (.ofEvent a.atom) := by
    rintro p a ⟨t,ht,htp,hE⟩
    have htM : t ∈ M'.history.val := hCF t (ObservationClosure.subset_twice H ps t ht)
    exact ⟨t,htM,htp,ofEvent_iff.mpr ⟨hE,htM⟩⟩
  have hfair : Fair M' := by
    refine ⟨htLive,?_,?_⟩
    · intro t ht hl v hprop
      have hp : t.place ∈ Live := (run_live T κ Live F t).mp hl
      by_cases he : ∃ u, Present H t.place (.echo u)
      · obtain ⟨u,hu⟩ := he
        exact ⟨u,present_occ _ _ hu⟩
      · obtain ⟨u,hu,hE⟩ := hprop
        have huH := atomH t ht hp u hu _ hE
        have ha : Eligible T Live H t.place (.echo v) :=
          ⟨hp,⟨u,huH,hE⟩,fun u hu => he ⟨u,hu⟩⟩
        exact ⟨v,present_occ _ _ (sat _ _ ha)⟩
    · intro t ht hl l v hcert
      have hp : t.place ∈ Live := (run_live T κ Live F t).mp hl
      have hc : HBB4.HasCert T l (t.place,†,H.val) ⟨.echo,[v]⟩ := by
        obtain ⟨Q,hQ,hall⟩ := hcert
        refine ⟨Q,hQ,fun q hq => ?_⟩
        obtain ⟨u,hu,hup,hE⟩ := hall q hq
        exact ⟨u,atomH t ht hp u hu _ hE,hup,hE⟩
      exact present_occ _ (.deliver l v) (sat _ (.deliver l v) ⟨hp,hc⟩)
  refine ⟨M',hFR,hfair,hT.symm,(run_corr T κ Live F).trans hκ.symm,
    fun p h => run_live T κ Live F (p,†,h),
    fun t ht => mem_unionHist.mpr (Or.inl ht),hC.sequential,?_⟩
  intro t ht hn
  have htC : t ∈ C.val := (mem_unionHist.mp ht).resolve_left hn
  obtain ⟨hp,hnotprop⟩ := hC.newOnly t htC hn
  refine ⟨hp,hnotprop,?_⟩
  intro u hu huA
  have huC := C.time_subset htC u hu
  exact (mem_filterHist.mp (hC.old u huC huA)).2

/-- info: 'ModalDistribution.LowerBound.PaddedEcho.Completion.complete_history' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms complete_history

end ModalDistribution.LowerBound.PaddedEcho.Completion
