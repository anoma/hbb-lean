import ModalDistribution.LowerBound.HBB4Analysis.LocalFairness
import ModalDistribution.LowerBound.HBB4Analysis.StableSaturation
import ModalDistribution.LowerBound.HBB4Analysis.StableWitness

/-!
# Fair completion for voting obligations judged at the last tuple

`LocalFairness.lean` states the forward rules of `ThyHBB4C` with the voting
obligations asked at the participant's own last tuple, and proves agreement and
both liveness properties. This file proves that those rules have **fair
completion** on every finite fuse topology, so that they give a correct
`Protocol` to which the lower bound applies.

The fair extension is the one built for `HBB4.Stable` in `StableCompletion.lean`
and `StableSaturation.lean`. Every history that construction produces ends with
two layers of null observations by the live participants. The last tuple of a
live participant therefore has every labelled event of the model in its past
(`seesAll_twice`), so `UoO` at that tuple and `UoO` at the end of time coincide
(`ForwardRules.of_stable`), and the model is fair in both senses.
-/

namespace ModalDistribution.LowerBound.HBB4.Local

open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound.BudgetDepth.Rounds
open scoped Formula PreHistory

section Generic

variable {S : Signature} {P : Type} [Nonempty P]
variable {M : Model S P} {σ : ThyHBB4C.ProtocolSignature S} {Λ : Set S.Value}

/-- The tuple `t` has in view every vote of the model, and every correlation
that holds at `t` still holds at the end. -/
def SeesAll (M : Model S P) (σ : ThyHBB4C.ProtocolSignature S)
    (t : World P S.EventType) : Prop :=
  (∀ b u n, ObservedAt M (finalWorld M t.place) (σ.vote b u n) → ObservedAt M t (σ.vote b u n)) ∧
  (∀ a b, Correlated M σ.correlationSymb t a b →
    Correlated M σ.correlationSymb (finalWorld M t.place) a b)

/-- At a tuple that sees everything, `UoO` implies `UoO` at the end of time. -/
theorem uoo_final_of_seesAll (he : EnvRules M σ) {t : World P S.EventType}
    (ht : t ∈ M.history.val) (hsee : SeesAll M σ t) {l v : S.Value}
    (hu : UncontestedOrOutranked M σ t l v) :
    UncontestedOrOutranked M σ (finalWorld M t.place) l v := by
  intro b u n hb hne ho
  have hbt : Correlated M σ.correlationSymb t b l :=
    he.correlationPast (w := finalWorld M t.place) (PreHistory.happensBeforeEq_refl _) hb ht rfl
  obtain ⟨c, m, hm, hc, e, het, hev⟩ := hu b u n hbt hne (hsee.1 b u n ho)
  exact ⟨c, m, hm, hsee.2 c l hc, e, M.history.time_subset ht e het, hev⟩

/-- If the last tuple of every live participant sees everything, the obligations
of `HBB4.Stable` imply those judged at the last tuple. -/
theorem ForwardRules.of_stable (h : Stable.ForwardRules M σ) (he : EnvRules M σ)
    (hsee : ∀ t, Terminal M t → (⟪t⟫ ⊨[M] σ.live) → SeesAll M σ t) :
    ForwardRules M σ Λ where
  echo! := h.echo!
  vote0E! := by
    intro t ht l v _ hl hu hc
    exact h.vote0E! ht.1 hl (uoo_final_of_seesAll he ht.1 (hsee _ ht hl) hu) hc
  vote0V! := by
    intro t ht l s v _ hl hu hcorr ho
    exact h.vote0V! ht.1 hl (uoo_final_of_seesAll he ht.1 (hsee _ ht hl) hu)
      ((hsee _ ht hl).2 _ _ hcorr) ho
  voteN! := by
    intro t ht l v n _ hn hl hu hc
    exact h.voteN! ht.1 hn hl (uoo_final_of_seesAll he ht.1 (hsee _ ht hl) hu) hc
  deliverSlow! := by
    intro w hw l v _ hs
    exact h.deliverSlow! hw hs
  deliverFast! := by
    intro w hw l v _ hs
    exact h.deliverFast! hw hs

/-- Fair completion for the rules of this theory, with learners `Λ`. -/
def Completion (σ : ThyHBB4C.ProtocolSignature S) (Λ : Set S.Value) (T : Topology S P)
    (κ : Correlation S P) : Prop :=
  ∀ M : Model S P, BackwardRules M σ → Env σ M → M.learner = T → corrOf σ.toBase M = κ →
    ∀ Live : Set P, (∀ p ∈ Live, isSequential (Event := S.EventType) p M.history.val) →
    ∃ M' : Model S P, BackwardRules M' σ ∧ Fair σ Λ M' ∧ Env σ M' ∧
      M'.learner = M.learner ∧ corrOf σ.toBase M' = corrOf σ.toBase M ∧
      (∀ p h, IsLive σ.toBase M' p h ↔ p ∈ Live) ∧
      M.history.val ⊆ M'.history.val ∧
      ∀ w ∈ M'.history.val, w ∉ M.history.val →
        w.place ∈ Live ∧ ∀ v : S.Value, w.event ≠ .some ⟨σ.proposeSymb, [v]⟩

theorem toRules (hb : BackwardRules M σ) (he : Env σ M) (hf : Fair σ Λ M) :
    ProtocolRules M σ Λ :=
  { toBackwardRules := hb, toEnvRules := he.1, toForwardRules := hf.2,
    thyLive := hf.1, causalMonotone := he.2 }

/-- `Protocol.Correct` with the two liveness properties asked only for the
learners in `Λ`. Agreement is asked for all values. -/
def CorrectOn {τ : ThyHBB4.ProtocolSignature S} (Proto : Protocol S P τ)
    (Λ : Set S.Value) : Prop :=
  Proto.Agreement ∧
  (∀ M ∈ Proto.executions, Proto.env M → Proto.fair M → ∀ (l v : S.Value), l ∈ Λ →
    (∃ Q ∈ (M.learner l).quorums, ∀ p ∈ Q, ⟪finalWorld M p⟫ ⊨[M] τ.live) →
    UniqueOccurrence M τ.propose →
    (∃ e ∈ M.history.val, (⟪e⟫ ⊨[M] τ.live) ∧ ObservedAt M e (τ.propose v)) →
    ∀ p : P, (⟪finalWorld M p⟫ ⊨[M] τ.live) → OccursAt M p (τ.deliver l v)) ∧
  (∀ M ∈ Proto.executions, Proto.env M → Proto.fair M → ∀ (a b v : S.Value), b ∈ Λ →
    (∀ p, Correlated M τ.correlationSymb (finalWorld M p) a b) →
    (∃ Q ∈ (M.learner b).quorums, ∀ p ∈ Q, ⟪finalWorld M p⟫ ⊨[M] τ.live) →
    Occurs M (τ.deliver a v) →
    ∀ p : P, (⟪finalWorld M p⟫ ⊨[M] τ.live) → OccursAt M p (τ.deliver b v))

/-- When every value is a learner, this is `Protocol.Correct`. -/
theorem correct_of_correctOn_univ {τ : ThyHBB4.ProtocolSignature S} {Proto : Protocol S P τ}
    (h : CorrectOn Proto Set.univ) : Proto.Correct :=
  ⟨h.1, fun M hM he hf l v => h.2.1 M hM he hf l v trivial,
    fun M hM he hf a b v => h.2.2 M hM he hf a b v trivial⟩

variable (σ) (Λ)

/-- The theory as an abstract protocol, given its completion property. The
executions and the environment are those of `Stable.stableProtocol`; only the
notion of fairness differs. -/
def localProtocol (hdist : DistinctSymbols σ) (T : Topology S P) (κ : Correlation S P)
    (hcomp : Completion σ Λ T κ) : Protocol S P σ.toBase where
  executions := fun M => BackwardRules M σ
  env := fun M => Env σ M ∧ M.learner = T ∧ corrOf σ.toBase M = κ
  fair := Fair σ Λ
  fair_sequential := by
    intro N hf p hl
    have hax := thyLive_liveSeq hf.1 (t := (p, †, N.history.val))
      (PreHistory.happensBeforeEq_refl _)
    exact (Sat.seq N _).mp (Sat.imp_elim N (p, †, N.history.val) hax hl)
  fair_observes := by
    intro N hf p hl w hw E hE hlw
    have hax := thyLive_knowledgeDiamond hf.1 [] (Formula.ofEvent E) (KnowledgeBody.event E)
      (t := (p, †, N.history.val)) (PreHistory.happensBeforeEq_refl _)
    have hprem : ⟪(p, †, N.history.val)⟫ ⊨[N]
        ⤒ᶠ (♢ᶠ↓[[]] ((Formula.predicate0 σ.liveSymb) ∧ᶠ Formula.ofEvent E)) := by
      apply (Sat.atEnd N _ _).mpr
      apply observedAt_iff.mp
      exact ⟨w, hw, Sat.and_intro N w hlw (ofEvent_iff.mpr ⟨hE, hw⟩)⟩
    have h1 := Sat.imp_elim N _ hax hprem
    have h2 := Sat.imp_elim N _ h1 hl
    obtain ⟨e, he, hep, hs⟩ := (Sat.sometime N _ _).mp h2
    exact ⟨e, he, hep, observedAt_iff.mpr hs⟩
  local_closure := by
    intro N h
    refine backwardRules_of_cover hdist N fun w hw E hE _ => ?_
    obtain ⟨N', hN', hT, hκ, hwN'⟩ := h w hw E hE
    exact ⟨N', hN', hT, hκ, hwN'⟩
  propose_free := by
    intro N N' hN hT hpred w v hev hiff
    have hκ : corrOf σ.toBase N = corrOf σ.toBase N' := by
      funext p h a b
      show ((⟨σ.correlationSymb, [a, b]⟩ : S.AtomicPredType) ∈ N.predInterp p h) =
        ((⟨σ.correlationSymb, [a, b]⟩ : S.AtomicPredType) ∈ N'.predInterp p h)
      rw [hpred]
    refine backwardRules_of_cover hdist N' fun t ht E hE hsym => ⟨N, hN, hT.symm, hκ, ?_⟩
    rcases (hiff t).mp ht with ht | rfl
    · exact ht
    · exfalso
      rw [hev] at hE
      exact hsym (congrArg Signature.Event.sym (MaybeEvent.some.inj hE)).symm
  fair_completion := by
    intro N hN henv Live hLive
    obtain ⟨N', hN', hfair, henv', hT, hκ, hlive, hsub, hnew⟩ :=
      hcomp N hN henv.1 henv.2.1 henv.2.2 Live hLive
    exact ⟨N', hN', hfair, ⟨henv', hT.trans henv.2.1, hκ.trans henv.2.2⟩,
      hT, hκ, hlive, hsub, hnew⟩

/-- Agreement for all values, and both liveness properties for the learners. -/
theorem localProtocol_correctOn (hdist : DistinctSymbols σ) (T : Topology S P)
    (κ : Correlation S P) (hcomp : Completion σ Λ T κ) :
    CorrectOn (localProtocol σ Λ hdist T κ hcomp) Λ := by
  refine ⟨?_, ?_, ?_⟩
  · intro N hb henv a b v u hab hv hu
    exact agreement hdist hb henv.1 hab hv hu
  · intro N hb henv hfair l v hl hQ hU hO p hp
    exact livenessOne hdist (toRules hb henv.1 hfair) hl hQ hU hO p hp
  · intro N hb henv hfair a b v hl hC hQ hD p hp
    exact livenessTwo hdist (toRules hb henv.1 hfair) hl hC hQ hD p hp

/-- When every value is a learner the protocol is correct in the sense of
`Statement.lean`. -/
theorem localProtocol_correct (hdist : DistinctSymbols σ) (T : Topology S P)
    (κ : Correlation S P) (hcomp : Completion σ Set.univ T κ) :
    (localProtocol σ Set.univ hdist T κ hcomp).Correct :=
  correct_of_correctOn_univ (localProtocol_correctOn σ Set.univ hdist T κ hcomp)

end Generic

/-! ## The construction -/

namespace Construction

open Stable.Construction

variable {P V : Type} [Nonempty P]
variable (π : Params (signature V) P) (B : Nat) (Live : Set P)

/-- In a history closed by two layers of null observations, the last tuple of a
live participant sees every vote and every exposed fuse. -/
theorem seesAll_twice (J : History P (signature V).EventType) (ps : List P)
    (hps : ∀ p, p ∈ ps ↔ p ∈ Live) {t : World P (signature V).EventType}
    (ht : Terminal (run π B Live (ObservationClosure.twice J ps)) t)
    (hl : ⟪t⟫ ⊨[run π B Live (ObservationClosure.twice J ps)] (symbols B).live) :
    SeesAll (run π B Live (ObservationClosure.twice J ps)) (symbols B) t := by
  let K := ObservationClosure.twice J ps
  let M := run π B Live K
  have hmem : t ∈ K.val := ht.1
  have hp : t.place ∈ ps := (hps _).mpr ((run_live π B Live K t).mp hl)
  -- the participant's second null observation, which has all of `J` in its past
  let k : World P (signature V).EventType := ObservationClosure.tick (ObservationClosure.layer J ps) t.place
  have hk : k ∈ K.val := ObservationClosure.tick_mem hp
  have hJ : ∀ e ∈ J.val, e ≪ t := by
    intro e he
    have hek : e ≪ k := ObservationClosure.subset_layer J ps e he
    rcases ht.2 k hk rfl with hlt | heq
    · exact accessible_trans (H := K) (M.time_le_of_mem hmem) hek hlt
    · rw [← heq]; exact hek
  constructor
  · rintro b u n ⟨e, he, hv⟩
    have hev := (ofEvent_iff.mp hv).1
    exact ⟨e, hJ e (ObservationClosure.twice_atom_original he hev), hv⟩
  · intro a b hab
    have hκt : π.κ t.place t.time a b := by
      have h := hab
      change corrOf (symbols B).toBase M t.place t.time a b at h
      rw [run_correlation] at h
      exact h
    change corrOf (symbols B).toBase M t.place K.val a b
    rw [run_correlation]
    have hok : ∀ x, π.fuseOk t.time x → π.fuseOk K.val x := by
      rintro x (hx | ⟨i, hi, hx, hseq⟩)
      · exact Or.inl hx
      · refine Or.inr ⟨i, hi, hx, ObservationClosure.sequential_twice_iff.mpr ?_⟩
        intro t₁ t₂ h₁ h₂ hp₁ hp₂
        exact hseq t₁ t₂ (hJ t₁ h₁) (hJ t₂ h₂) hp₁ hp₂
    rcases hκt with h | ⟨h₁, h₂⟩
    · exact Or.inl h
    · exact Or.inr ⟨hok a h₁, hok b h₂⟩

/-- `Stable.Construction.grow_good`, naming the extension it builds. -/
theorem grow_twice (hD : π.D = B + 1) (M₀ : Model (signature V) P)
    (ps : List P) (hps : ∀ p, p ∈ ps ↔ p ∈ Live)
    (H : History P (signature V).EventType) (hg : Good π B M₀ Live H)
    (p : P) (a : Action V B) (ha : Eligible π B Live H p a) :
    Good π B M₀ Live (ObservationClosure.twice (append H p (.some a.atom)) ps) ∧
      H.val ⊆ (ObservationClosure.twice (append H p (.some a.atom)) ps).val ∧
      Present (ObservationClosure.twice (append H p (.some a.atom)) ps) p a := by
  let J := append H p (.some a.atom)
  have hsub : H.val ⊆ J.val := append_subset H p _
  have hb : BackwardRules (run π B Live J) (symbols B) :=
    append_backward π B Live H p a hg.backward (eligible_local π B Live H p a hg.environment ha)
  have he : Env (symbols B) (run π B Live J) :=
    environment_of_final π B Live hD (run π B Live H) hg.environment rfl
      (run_correlation π B Live H) J (fun _ hp => append_sequential_iff.mpr hp)
  have hseq : ∀ q, isSequential (Event := (signature V).EventType) q J.val ↔
      isSequential (Event := (signature V).EventType) q M₀.history.val :=
    fun q => append_sequential_iff.trans (hg.sequential q)
  have hnew : ∀ w ∈ J.val, w ∉ M₀.history.val →
      w.place ∈ Live ∧ ∀ v : V, w.event ≠ .some ⟨(symbols B).proposeSymb, [v]⟩ := by
    intro w hw hn
    rcases mem_append.mp hw with rfl | hw
    · refine ⟨ha.1, ?_⟩
      intro v
      cases a <;> simp [World.event, Action.atom, symbols]
    · exact hg.newOnly w hw hn
  have hlive : ∀ q ∈ Live, isSequential (Event := (signature V).EventType) q J.val := by
    intro q hq
    apply append_sequential_iff.mpr
    have hl := (run_live π B Live H (finalWorld (run π B Live H) q)).mpr hq
    exact thyLive_liveSeq hg.thyLive (PreHistory.happensBeforeEq_refl _) hl
  refine ⟨close_good π B Live hD M₀ J ps hps hb he
    (fun w hw => hsub w (hg.subset w hw)) hseq hnew hlive,
    fun w hw => ObservationClosure.subset_twice J ps w (hsub w hw), ?_⟩
  exact ⟨(p, .some a.atom, H.val), ObservationClosure.subset_twice J ps _ (append_mem H p _),
    rfl, rfl⟩

/-- **Fair completion.** On every finite fuse topology at its prescribed budget,
every execution extends to one that is fair for the obligations judged at the
last tuple. The extension is also fair in the sense of `HBB4.Stable`. -/
theorem completion (π : Params (signature V) P) (B : Nat) (hD : π.D = B + 1)
    (participants : List P) (hparticipants : ∀ p, p ∈ participants)
    (values : List V) (hvalues : ∀ v, v ∈ values) (Λ : Set V) :
    Completion (symbols B) Λ π.T π.κ := by
  classical
  intro M₀ hb he hT hκ Live hlive
  let ps := participants.filter (fun p => decide (p ∈ Live))
  have hps : ∀ p, p ∈ ps ↔ p ∈ Live := by
    intro p
    simp only [ps, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hparticipants p, h⟩⟩
  let pairs := ps.flatMap (fun p => (actions values B).map (fun a => (p, a)))
  obtain ⟨H, ⟨hg, J, hHJ⟩, hsat⟩ := FiniteSaturation.exists_saturated pairs
    (fun H => Good π B M₀ Live H ∧ ∃ J, H = ObservationClosure.twice J ps)
    (fun H x => Present H x.1 x.2) (fun H x => Eligible π B Live H x.1 x.2)
    ⟨ObservationClosure.twice M₀.history ps,
      initial_good π B Live hD M₀ hb he hT hκ hlive ps hps, M₀.history, rfl⟩
    (by
      intro H hh x _ he _
      obtain ⟨hk, hsub, hp⟩ := grow_twice π B Live hD M₀ ps hps H hh.1 x.1 x.2 he
      exact ⟨_, ⟨hk, _, rfl⟩, fun _ hs => present_mono hsub hs, hp⟩)
  subst hHJ
  have hstable : Stable.ForwardRules (run π B Live (ObservationClosure.twice J ps)) (symbols B) :=
    forward_of_saturated π B Live _ (by
      intro p a he
      apply hsat (p, a) _ he
      exact List.mem_flatMap.mpr ⟨p, (hps p).mpr he.1,
        List.mem_map.mpr ⟨a, actions_complete values hvalues B a, rfl⟩⟩)
  refine ⟨run π B Live (ObservationClosure.twice J ps), hg.backward,
    ⟨hg.thyLive, ForwardRules.of_stable hstable hg.environment.1
      (fun t ht hl => seesAll_twice π B Live J ps hps ht hl)⟩,
    hg.environment, hT.symm, (run_correlation π B Live _).trans hκ.symm, ?_,
    hg.subset, hg.newOnly⟩
  exact π.mkModel_isLive _ Live

/-- Explicit finite instances for every budget and every set of learners. -/
theorem finite_completion (B : Nat) (Λ : Set (Fin (B + 3))) :
    Completion (symbols B) Λ (finiteParams B).T (finiteParams B).κ :=
  completion (finiteParams B) B rfl
    (List.finRange (B + 2)) (fun p => List.mem_ofFn.mpr ⟨p, rfl⟩)
    (List.finRange (B + 3)) (fun v => List.mem_ofFn.mpr ⟨v, rfl⟩) Λ

end Construction

/-- A correct abstract protocol on the finite fuse topology whose voting
obligations are those of `ThyHBB4C` judged at the participant's last tuple. -/
def finiteProtocol (B : Nat) :
    Protocol (signature (Fin (B + 3))) (Fin (B + 2)) (symbols B).toBase :=
  localProtocol (symbols B) Set.univ (Stable.Construction.distinct_symbols B)
    (finiteParams B).T (finiteParams B).κ (Construction.finite_completion B Set.univ)

theorem finiteProtocol_correct (B : Nat) : (finiteProtocol B).Correct :=
  localProtocol_correct (symbols B) (Stable.Construction.distinct_symbols B)
    (finiteParams B).T (finiteParams B).κ (Construction.finite_completion B Set.univ)

/-- The protocol covers every admissible environment on the fuse topology with
budget `B`; this is the hypothesis used by the lower bound. -/
theorem finiteProtocol_covers (B : Nat)
    (M : Model (signature (Fin (B + 3))) (Fin (B + 2)))
    (hT : M.learner = (finiteParams B).T)
    (hκ : corrOf (symbols B).toBase M = (finiteParams B).κ)
    (he : EnvOK (symbols B).toBase M) (hc : Coherent (symbols B).toBase M)
    (hd : DepthLE (symbols B).toBase M B) : (finiteProtocol B).env M :=
  ⟨env_of_budget (symbols B) (B := B) (fun _ => Nat.le_refl _) M he hc hd, hT, hκ⟩

/-- The lower bound applies: a slow delivery for `L` by the quorum `Q`, with an
honest cone and after a proposal, has depth at least `B + 3`. -/
theorem finiteProtocol_depth_bound_proposal (B : Nat) (hB : 1 ≤ B) :
    ∀ M ∈ (finiteProtocol B).executionsOn (finiteParams B).T (finiteParams B).κ,
      ∀ d ∈ M.history.val, ∀ v : Fin (B + 3),
        (⟪d⟫ ⊨[M] (symbols B).deliverSlow ((finiteParams B).g 0) v) →
        UsesOnly (finiteParams B).Q d → HonestCone d →
        AfterProposal (symbols B).toBase d → B + 3 ≤ worldDepth d := by
  intro M hM d hd v hdel hQ hhon hafter
  have h := fuse_depth_lower_bound_proposal (finiteProtocol B) (finiteProtocol_correct B)
    (finiteParams B) (by change 2 ≤ B + 1; omega)
    (fun N hT hκ hE hC hD =>
      finiteProtocol_covers B N hT hκ hE hC (by simpa [finiteParams] using hD))
    (fun _ he => he.1.1.correlationSeq) M hM d hd v hdel hQ hhon hafter
  change B + 1 + 2 ≤ worldDepth d at h
  omega

/-- A fair execution with exactly the quorum `Q` live in which such a delivery
has depth exactly `B + 4`: the same witness as `Stable.finite_live_exact_witness`. -/
theorem finite_live_exact_witness (B : Nat) (hB : 1 ≤ B) :
    ∃ M ∈ (finiteProtocol B).executions,
      (finiteProtocol B).env M ∧ (finiteProtocol B).fair M ∧
      (∀ p h, IsLive (symbols B).toBase M p h ↔ p ∈ (finiteParams B).Q) ∧
      ∃ d ∈ M.history.val,
        (⟪d⟫ ⊨[M] (symbols B).deliverSlow ((finiteParams B).g 0) ((finiteParams B).g 0)) ∧
        UsesOnly (finiteParams B).Q d ∧ HonestCone d ∧
        AfterProposal (symbols B).toBase d ∧ worldDepth d = B + 4 := by
  let π := finiteParams B
  have h2 : 2 ≤ π.D := by change 2 ≤ B + 1; omega
  have hp : π.f 2 ∈ π.Q := π.mem_Q.mpr ⟨2, ⟨by omega, h2⟩, rfl⟩
  have hne : π.f 2 ≠ π.f 1 := π.f_ne h2 π.D_pos (by omega)
  obtain ⟨M, hb, hf, he, hT, hκ, hlive, hsub, _⟩ :=
    Construction.finite_completion B Set.univ (model π B) (backward π B)
      (environment π B rfl) (model_topology π B) (model_correlation π B)
      π.Q (fun p _ => sequential π B (B + 4) p)
  let d := event π B (B + 3) (π.f 2)
  have hd : d ∈ (model π B).history.val :=
    event_mem π B (by omega) ((mem_actors_pos π (by omega)).mpr hp)
  refine ⟨M, hb,
    ⟨he, hT.trans (model_topology π B), hκ.trans (model_correlation π B)⟩,
    hf, hlive, d, hsub d hd, ofEvent_transfer (slow_actual π B hp) (hsub d hd),
    uses_only π B hp, honest_cone π B hp, after_proposal π B hp hne, ?_⟩
  exact height_time π B (B + 3)

end ModalDistribution.LowerBound.HBB4.Local
