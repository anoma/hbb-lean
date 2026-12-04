import ModalDistribution.LowerBound.HBB4Analysis.StableWitness
import ModalDistribution.LowerBound.EarlyDelivery.EarlyLiveness
import ModalDistribution.LowerBound.FuseLowerBound.OneRound

/-!
# Early delivery under complete event dissemination

The abstract protocol permits a fairness assumption stronger than `ThyLive`:
every live participant eventually observes every actual event atom, including
atoms made by nonlive participants. With this assumption the decision-rank vote
itself can be the delivery event. A quorum of such votes is unnecessary for
safety; its role in HBB4C is to provide a live witness for dissemination.
-/

namespace ModalDistribution.LowerBound.HBB4.Early

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open scoped Formula PreHistory

variable {P V : Type} [Nonempty P]

/-- Every live participant observes every actual atom world, including worlds
of nonlive participants. The relation preserves the particular source world. -/
def AllAtomsObserved (H : History P (signature V).EventType) (Live : Set P) : Prop :=
  ∀ p ∈ Live, ∀ s ∈ H.val, ∀ E : (signature V).EventType,
    s.event = .some E → ∃ t ∈ H.val, t.place = p ∧ s ≪ t

omit [Nonempty P] in
theorem allAtomsObserved_twice (H : History P (signature V).EventType) (Live : Set P)
    (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live) :
    AllAtomsObserved (ObservationClosure.twice H ps) Live := by
  intro p hp s hs E he
  refine ⟨ObservationClosure.tick H p,
    ObservationClosure.subset_layer (ObservationClosure.layer H ps) ps _
      (ObservationClosure.tick_mem ((hps p).mpr hp)), rfl, ?_⟩
  exact ObservationClosure.twice_atom_original hs he

namespace Construction

open Stable.Construction

variable (π : Params (signature V) P) (B : Nat) (Live : Set P)

theorem close_observed (hD : π.D = B + 1) (M₀ : Model (signature V) P)
    (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (H : History P (signature V).EventType) (hg : Good π B M₀ Live H) :
    Good π B M₀ Live (ObservationClosure.twice H ps) ∧
      AllAtomsObserved (ObservationClosure.twice H ps) Live := by
  refine ⟨close_good π B Live hD M₀ H ps hps hg.backward hg.environment
    hg.subset hg.sequential hg.newOnly ?_, allAtomsObserved_twice H Live ps hps⟩
  intro p hp
  have hl := (run_live π B Live H (finalWorld (run π B Live H) p)).mpr hp
  exact thyLive_liveSeq hg.thyLive (PreHistory.happensBeforeEq_refl _) hl

/-- Finite saturation can preserve complete event dissemination in addition to
the repaired forward rules. No assumption is made on ranks in the prefix. -/
theorem fair_good_observed (hD : π.D = B + 1) (M₀ : Model (signature V) P)
    (hb : BackwardRules M₀ (symbols B)) (he : Env (symbols B) M₀)
    (hT : M₀.learner = π.T) (hκ : corrOf (symbols B).toBase M₀ = π.κ)
    (hlive : ∀ p ∈ Live, isSequential (Event := (signature V).EventType) p M₀.history.val)
    (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (vs : List V) (hvs : ∀ v, v ∈ vs) :
    ∃ H, Good π B M₀ Live H ∧ Stable.Fair (symbols B) (run π B Live H) ∧
      AllAtomsObserved H Live := by
  let pairs := ps.flatMap (fun p => (actions vs B).map (fun a => (p, a)))
  let good := fun H => Good π B M₀ Live H ∧ AllAtomsObserved H Live
  have initial : ∃ H, good H :=
    ⟨ObservationClosure.twice M₀.history ps,
      initial_good π B Live hD M₀ hb he hT hκ hlive ps hps,
      allAtomsObserved_twice M₀.history Live ps hps⟩
  obtain ⟨H, hg, hsat⟩ := FiniteSaturation.exists_saturated pairs good
    (fun H x => Present H x.1 x.2) (fun H x => Eligible π B Live H x.1 x.2) initial (by
      intro H hg x _ hx _
      obtain ⟨K, hK, hsub, hpresent⟩ := grow_good π B Live hD M₀ ps hps H hg.1 x.1 x.2 hx
      have hclosed := close_observed π B Live hD M₀ ps hps K hK
      refine ⟨ObservationClosure.twice K ps, hclosed, ?_,
        present_mono (ObservationClosure.subset_twice K ps) hpresent⟩
      intro y hy
      exact present_mono (fun w hw => ObservationClosure.subset_twice K ps w (hsub w hw)) hy)
  refine ⟨H, hg.1, ⟨hg.1.thyLive, forward_of_saturated π B Live H ?_⟩, hg.2⟩
  intro p a ha
  apply hsat (p, a) _ ha
  exact List.mem_flatMap.mpr ⟨p, (hps p).mpr ha.1,
    List.mem_map.mpr ⟨a, actions_complete vs hvs B a, rfl⟩⟩

end Construction

variable {S : Signature}

/-- Fairness includes complete dissemination, explicitly stronger than the
restricted `ThyLive` guarantee for events made by live participants. -/
def Fair (σ : ThyHBB4C.ProtocolSignature S) (M : Model S P) : Prop :=
  Stable.Fair σ M ∧ FullObservation M σ

def Completion (σ : ThyHBB4C.ProtocolSignature S) (T : Topology S P) (κ : Correlation S P) : Prop :=
  ∀ M : Model S P, BackwardRules M σ → Env σ M → M.learner = T → corrOf σ.toBase M = κ →
    ∀ Live : Set P, (∀ p ∈ Live, isSequential (Event := S.EventType) p M.history.val) →
    ∃ M' : Model S P, BackwardRules M' σ ∧ Fair σ M' ∧ Env σ M' ∧
      M'.learner = M.learner ∧ corrOf σ.toBase M' = corrOf σ.toBase M ∧
      (∀ p h, IsLive σ.toBase M' p h ↔ p ∈ Live) ∧
      M.history.val ⊆ M'.history.val ∧
      ∀ w ∈ M'.history.val, w ∉ M.history.val →
        w.place ∈ Live ∧ ∀ v : S.Value, w.event ≠ .some ⟨σ.proposeSymb, [v]⟩

namespace Construction

open Stable.Construction

/-- The stronger dissemination fairness still admits finite completion on the
fuse topology. -/
theorem completion (π : Params (signature V) P) (B : Nat) (hD : π.D = B + 1)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    Early.Completion (symbols B) π.T π.κ := by
  classical
  intro M₀ hb he hT hκ Live hlive
  let ps := participants.filter (fun p => decide (p ∈ Live))
  have hps : ∀ p, p ∈ ps ↔ p ∈ Live := by
    intro p
    simp only [ps, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hparticipants p, h⟩⟩
  obtain ⟨H, hg, hf, ho⟩ := fair_good_observed π B Live hD M₀ hb he hT hκ hlive ps hps
    values hvalues
  refine ⟨run π B Live H, hg.backward, ⟨hf, ?_⟩, hg.environment, hT.symm,
    (run_correlation π B Live H).trans hκ.symm, π.mkModel_isLive H Live, hg.subset, hg.newOnly⟩
  intro p hp s hs E hE
  exact ho p ((run_live π B Live H (finalWorld (run π B Live H) p)).mp hp) s hs E hE

theorem finite_completion (B : Nat) :
    Early.Completion (symbols B) (finiteParams B).T (finiteParams B).κ :=
  completion (finiteParams B) B rfl
    (List.finRange (B + 2)) (fun p => List.mem_ofFn.mpr ⟨p, rfl⟩)
    (List.finRange (B + 3)) (fun v => List.mem_ofFn.mpr ⟨v, rfl⟩)

end Construction

/-- The abstract delivery is the rank-`B` vote. The underlying execution still
uses all the original backward rules and distinct event constructors. -/
def deliverySymbols (B : Nat) : ThyHBB4.ProtocolSignature (signature V) :=
  { (symbols B).toBase with deliverSymb := (symbols B).voteSymb B }

/-- Single decision-rank votes already satisfy Agreement. The extra certificate
of the original slow delivery is needed for its weaker dissemination premise. -/
theorem vote_agreement (B : Nat) {M : Model (signature V) P}
    (hb : BackwardRules M (symbols B)) (he : Env (symbols B) M) {a b v u : V}
    (hab : ∀ p, Correlated M (symbols B).correlationSymb (finalWorld M p) a b)
    (hv : Occurs M ((symbols B).vote a v B)) (hu : Occurs M ((symbols B).vote b u B)) :
    v = u := by
  have hsafe := Stable.safety_model (Stable.Construction.distinct_symbols B) hb he
  let p : P := Classical.ofNonempty
  let w := finalWorld (stripLive (symbols B) M) p
  have hw : w.time ⪯ (stripLive (symbols B) M).history.val := PreHistory.happensBeforeEq_refl _
  have hab' : Correlated (stripLive (symbols B) M) (symbols B).correlationSymb w a b :=
    (stripLive_correlated M _ _ a b).mpr (hab p)
  have haa := hsafe.correlationTrans hw hab' (hsafe.correlationSymm hw hab')
  have hd := hsafe.depthBound_dominates a
  by_cases hvu : v = u
  · exact hvu
  · have hlt := ThyHBB4C.VM.conflicting_rank_lt hsafe hw haa hab' hvu hd hv hu
    change maxDepth (stripLive (symbols B) M)
      (Correlated (stripLive (symbols B) M) (symbols B).correlationSymb) a ≤ B at hd
    omega

/-- The early-delivery protocol on a finite fuse topology. Its stronger fairness
is permitted by the literal five-property abstract `Protocol` definition. -/
def protocol (π : Params (signature V) P) (B : Nat) (hD : π.D = B + 1)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    Protocol (signature V) P (deliverySymbols B) where
  executions := fun M => BackwardRules M (symbols B)
  env := fun M => Env (symbols B) M ∧ M.learner = π.T ∧ corrOf (symbols B).toBase M = π.κ
  fair := Fair (symbols B)
  fair_sequential := by
    intro M hf p hp
    have hax := thyLive_liveSeq hf.1.1 (t := finalWorld M p) (PreHistory.happensBeforeEq_refl _)
    exact (Sat.seq M _).mp (Sat.imp_elim M _ hax hp)
  fair_observes := by
    intro M hf p hp w hw E hE _
    obtain ⟨t, ht, htp, hwt⟩ := hf.2 p hp w hw E hE
    exact ⟨t, ht, htp, w, hwt, ofEvent_iff.mpr ⟨hE, hw⟩⟩
  local_closure :=
    (Stable.stableProtocol (symbols B) (Stable.Construction.distinct_symbols B) π.T π.κ
      (Stable.Construction.completion π B hD participants hparticipants values hvalues)).local_closure
  propose_free :=
    (Stable.stableProtocol (symbols B) (Stable.Construction.distinct_symbols B) π.T π.κ
      (Stable.Construction.completion π B hD participants hparticipants values hvalues)).propose_free
  fair_completion := by
    intro M hb henv Live hlive
    obtain ⟨M', hb', hf, he, hT, hκ, hLive, hsub, hnew⟩ :=
      Construction.completion π B hD participants hparticipants values hvalues
        M hb henv.1 henv.2.1 henv.2.2 Live hlive
    exact ⟨M', hb', hf, ⟨he, hT.trans henv.2.1, hκ.trans henv.2.2⟩,
      hT, hκ, hLive, hsub, hnew⟩

theorem protocol_correct (π : Params (signature V) P) (B : Nat) (hD : π.D = B + 1)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) :
    (protocol π B hD participants hparticipants values hvalues).Correct := by
  refine ⟨?_, ?_, ?_⟩
  · intro M hb henv a b v u hab hv hu
    exact vote_agreement B hb henv.1 hab hv hu
  · intro M hb henv hf l v hQ hU hO p hp
    exact livenessOne_vote (Stable.Construction.distinct_symbols B)
      (Stable.toRules hb henv.1 hf.1) hQ hU hO p hp
  · intro M hb henv hf a b v hC hQ hv p hp
    exact livenessTwo_vote (Stable.Construction.distinct_symbols B)
      (Stable.toRules hb henv.1 hf.1) hf.2 hC hQ hv p hp

/-- An unconditional correct early-delivery protocol, over finite participants
and a finite value/learner sort, for every budget. -/
def finiteProtocol (B : Nat) :
    Protocol (signature (Fin (B + 3))) (Fin (B + 2)) (deliverySymbols B) :=
  protocol (finiteParams B) B rfl
    (List.finRange (B + 2)) (fun p => List.mem_ofFn.mpr ⟨p, rfl⟩)
    (List.finRange (B + 3)) (fun v => List.mem_ofFn.mpr ⟨v, rfl⟩)

theorem finiteProtocol_correct (B : Nat) : (finiteProtocol B).Correct :=
  protocol_correct (finiteParams B) B rfl
    (List.finRange (B + 2)) (fun p => List.mem_ofFn.mpr ⟨p, rfl⟩)
    (List.finRange (B + 3)) (fun v => List.mem_ofFn.mpr ⟨v, rfl⟩)

/-- The early protocol covers exactly the standard admissible fuse environments
at budget `B`, as required by the general depth lower bound. -/
theorem finiteProtocol_covers (B : Nat)
    (M : Model (signature (Fin (B + 3))) (Fin (B + 2)))
    (hT : M.learner = (finiteParams B).T)
    (hκ : corrOf (deliverySymbols B) M = (finiteParams B).κ)
    (he : EnvOK (deliverySymbols B) M) (hc : Coherent (deliverySymbols B) M)
    (hd : DepthLE (deliverySymbols B) M B) : (finiteProtocol B).env M := by
  refine ⟨env_of_budget (symbols B) (B := B) (fun _ => Nat.le_refl _) M he ?_ hd, hT, hκ⟩
  exact ⟨hc.symm, hc.trans, hc.past, hc.mono⟩

/-- The general fuse lower bound applies to the early protocol without any
completion or correctness assumption left to discharge. -/
theorem finiteProtocol_depth_bound_proposal (B : Nat) (hB : 1 ≤ B) :
    ∀ M ∈ (finiteProtocol B).executionsOn (finiteParams B).T (finiteParams B).κ,
      ∀ d ∈ M.history.val, ∀ v : Fin (B + 3),
        (⟪d⟫ ⊨[M] (deliverySymbols B).deliver ((finiteParams B).g 0) v) →
        UsesOnly (finiteParams B).Q d → HonestCone d →
        AfterProposal (deliverySymbols B) d → B + 3 ≤ worldDepth d := by
  intro M hM d hd v hdel hQ hhon hafter
  have h := fuse_depth_lower_bound_proposal (finiteProtocol B) (finiteProtocol_correct B)
    (finiteParams B) (by change 2 ≤ B + 1; omega)
    (fun N hT hκ hE hC hD =>
      finiteProtocol_covers B N hT hκ hE hC (by simpa [finiteParams] using hD))
    (fun _ he => he.1.1.correlationSeq) M hM d hd v hdel hQ hhon hafter
  change B + 1 + 2 ≤ worldDepth d at h
  omega

theorem vote_actual (π : Params (signature V) P) (B : Nat) {p : P} (hp : p ∈ π.Q) :
    ⟪event π B (B + 2) p⟫ ⊨[model π B]
      (deliverySymbols B).deliver (π.g 0) (π.g 0) := by
  apply actual π B (by omega) ((mem_actors_pos π (by omega)).mpr hp)
  simp [label, deliverySymbols, symbols]

omit [Nonempty P] in
theorem vote_cone_properties (π : Params (signature V) P) (B : Nat) {p : P}
    (hp : p ∈ π.Q) (hne : p ≠ π.f 1) :
    UsesOnly π.Q (event π B (B + 2) p) ∧
      HonestCone (event π B (B + 2) p) ∧
      AfterProposal (deliverySymbols B) (event π B (B + 2) p) := by
  have hsub : cone (event π B (B + 2) p) ⊆ time π B (B + 4) := by
    intro t ht
    rcases mem_cone.mp ht with rfl | ht
    · exact event_mem π B (by omega) ((mem_actors_pos π (by omega)).mpr hp)
    · exact time_subset π B (by omega) t ht
  refine ⟨⟨hp, ?_⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨k, _, q, hq, rfl⟩ := (mem_time π B t (B + 2)).mp ht
    exact actor_in_Q π hq
  · intro q t u ht hu htp hup
    exact sequential π B (B + 4) q t u (hsub t ht) (hsub u hu) htp hup
  · intro t ht htp
    obtain ⟨k, _, q, hq, rfl⟩ := (mem_time π B t (B + 4)).mp (hsub t ht)
    have hqp : q = p := htp
    have hk : 0 < k := by
      by_cases hk0 : k = 0
      · subst k
        have hq1 := (mem_actors_zero π).mp hq
        exact (hne (hqp.symm.trans hq1)).elim
      · omega
    exact ⟨event π B 0 (π.f 1), event_mem π B hk (first_actor π 0), π.g 0, rfl⟩

/-- Exact depth `B + 3`, in a fair execution of an unconditional correct
protocol, with precisely the distinguished quorum live. The measured event's
causal cone is honest, quorum-local, and satisfies `AfterProposal`. -/
theorem finite_live_exact_witness (B : Nat) (hB : 1 ≤ B) :
    ∃ M ∈ (finiteProtocol B).executions,
      (finiteProtocol B).env M ∧ (finiteProtocol B).fair M ∧
      (∀ p h, IsLive (deliverySymbols B) M p h ↔ p ∈ (finiteParams B).Q) ∧
      ∃ d ∈ M.history.val,
        (⟪d⟫ ⊨[M] (deliverySymbols B).deliver
          ((finiteParams B).g 0) ((finiteParams B).g 0)) ∧
        UsesOnly (finiteParams B).Q d ∧ HonestCone d ∧
        AfterProposal (deliverySymbols B) d ∧ worldDepth d = B + 3 := by
  let π := finiteParams B
  have h2 : 2 ≤ π.D := by change 2 ≤ B + 1; omega
  have hp : π.f 2 ∈ π.Q := π.mem_Q.mpr ⟨2, ⟨by omega, h2⟩, rfl⟩
  have hne : π.f 2 ≠ π.f 1 := π.f_ne h2 π.D_pos (by omega)
  obtain ⟨M, hb, hf, he, hT, hκ, hlive, hsub, _⟩ :=
    Construction.finite_completion B (model π B) (backward π B)
      (environment π B rfl) (model_topology π B) (model_correlation π B)
      π.Q (fun p _ => sequential π B (B + 4) p)
  let d := event π B (B + 2) (π.f 2)
  have hd : d ∈ (model π B).history.val :=
    event_mem π B (by omega) ((mem_actors_pos π (by omega)).mpr hp)
  have hc := vote_cone_properties π B hp hne
  refine ⟨M, hb,
    ⟨he, hT.trans (model_topology π B), hκ.trans (model_correlation π B)⟩,
    hf, hlive, d, hsub d hd, ofEvent_transfer (vote_actual π B hp) (hsub d hd),
    hc.1, hc.2.1, hc.2.2, ?_⟩
  exact height_time π B (B + 2)

/-- The literal abstract model has exact fuse depth `B + 3`: a correct protocol
satisfies the universal lower bound and has a fair, live-quorum witness attaining
it. Its fairness includes dissemination of nonlive participants' event atoms. -/
theorem finite_depth_tight (B : Nat) (hB : 1 ≤ B) :
    (finiteProtocol B).Correct ∧
    (∀ M ∈ (finiteProtocol B).executionsOn (finiteParams B).T (finiteParams B).κ,
      ∀ d ∈ M.history.val, ∀ v : Fin (B + 3),
        (⟪d⟫ ⊨[M] (deliverySymbols B).deliver ((finiteParams B).g 0) v) →
        UsesOnly (finiteParams B).Q d → HonestCone d →
        AfterProposal (deliverySymbols B) d → B + 3 ≤ worldDepth d) ∧
    (∃ M ∈ (finiteProtocol B).executions,
      (finiteProtocol B).env M ∧ (finiteProtocol B).fair M ∧
      (∀ p h, IsLive (deliverySymbols B) M p h ↔ p ∈ (finiteParams B).Q) ∧
      ∃ d ∈ M.history.val,
        (⟪d⟫ ⊨[M] (deliverySymbols B).deliver
          ((finiteParams B).g 0) ((finiteParams B).g 0)) ∧
        UsesOnly (finiteParams B).Q d ∧ HonestCone d ∧
        AfterProposal (deliverySymbols B) d ∧ worldDepth d = B + 3) :=
  ⟨finiteProtocol_correct B, finiteProtocol_depth_bound_proposal B hB,
    finite_live_exact_witness B hB⟩

/-- Complete event dissemination excludes hiding completion. In the prefix with
one proposal by fuse `1`, the hub can be the only live participant while the
visible set is empty. Hiding completion would forbid every new hub world from
observing that proposal; the protocol's fairness requires such a world. -/
theorem finiteProtocol_not_hiding_completion (B : Nat) :
    ¬ (finiteProtocol B).HidingCompletion := by
  intro hhide
  let π := finiteParams B
  let H : History (Fin (B + 2)) (signature (Fin (B + 3))).EventType :=
    singleHist (π.f 1) (.some ⟨(symbols B).proposeSymb, [π.g 0]⟩)
  let M := Stable.Construction.run π B (fun _ => False) H
  let s := event π B 0 (π.f 1)
  have hmem : ∀ t, t ∈ H.val ↔ t = s := fun _ => mem_singleHist
  have hs : s ∈ H.val := (hmem s).mpr rfl
  have hseq : ∀ p, isSequential (Event := (signature (Fin (B + 3))).EventType) p H.val := by
    intro p t u ht hu _ _
    exact Or.inr (Or.inr (((hmem t).mp ht).trans ((hmem u).mp hu).symm))
  have hκ : corrOf (deliverySymbols B) M = π.κ :=
    Stable.Construction.run_correlation π B (fun _ => False) H
  have hb : M ∈ (finiteProtocol B).executions := by
    apply (finiteProtocol B).local_closure
    intro w hw _ _
    have hw' : w = s := (hmem w).mp hw
    subst w
    exact ⟨model π B, backward π B, rfl, (model_correlation π B).trans hκ.symm,
      event_mem π B (by omega) (first_actor π 0)⟩
  have he : (finiteProtocol B).env M := by
    refine ⟨?_, rfl, hκ⟩
    exact Stable.Construction.environment_of_final π B (fun _ => False) rfl
      (model π B) (environment π B rfl) (model_topology π B) (model_correlation π B)
      H (fun p _ => hseq p)
  let Live : Set (Fin (B + 2)) := fun p => p = π.f 0
  let Vis : Set (World (Fin (B + 2)) (signature (Fin (B + 3))).EventType) := fun _ => False
  have hne : π.f 1 ≠ π.f 0 := π.f_fuse_ne_zero ⟨Nat.le_refl _, π.D_pos⟩
  obtain ⟨N, _, hf, _, _, _, hlive, hsub, hnew⟩ := hhide M hb he Live Vis
    (fun p _ => hseq p) (by intro t _ ht; exact ht.elim) (by
      intro t ht hp
      have htp : t.place = π.f 1 := congrArg World.place ((hmem t).mp ht)
      exact (hne (htp.symm.trans hp)).elim)
  have hhub : ⟪finalWorld N (π.f 0)⟫ ⊨[N] (symbols B).live :=
    (hlive (π.f 0) N.history.val).mpr rfl
  obtain ⟨t, ht, htp, hst⟩ := hf.2 (π.f 0) hhub s (hsub s hs)
    ⟨(symbols B).proposeSymb, [π.g 0]⟩ rfl
  have htnew : t ∉ M.history.val := by
    intro htold
    have htf : t.place = π.f 1 := congrArg World.place ((hmem t).mp htold)
    exact hne (htf.symm.trans htp)
  exact (hnew t ht htnew).2 s hst hs

end ModalDistribution.LowerBound.HBB4.Early
