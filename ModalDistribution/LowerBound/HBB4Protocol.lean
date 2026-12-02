import ModalDistribution.LowerBound.Theorem
import ModalDistribution.Examples.ThyHBB4C

/-!
# `ThyHBB4C` as a `Protocol`

The three groups of rules of `ThyHBB4C` (`Examples/ThyHBB4C/Axioms.lean`) are
exactly the three components of a protocol in the sense of `Statement.lean`:

* `executions := BackwardRules` — the models all of whose events satisfy the
  backward and non-equivocation rules. These are local to an event, so the set
  is closed under grafting (`local_closure`) and under adding proposals
  (`propose_free`); both follow from one lemma, `backwardRules_of_cover`.
* `env := EnvRules ∧ CausalMonotonicity`, on a fixed topology `T` and correlation
  relation `κ` — the environment assumptions.
* `fair := ThyLive ∧ ForwardRules` — the obligations of live participants.

The protocol is `ThyHBB4C` *on a given topology and correlation relation*
(`hbb4Protocol σ hdist T κ hcomp`): its environment assumptions include
`M.learner = T` and `corrOf M = κ`, so that fair completion is needed on `(T, κ)`
only. This is what the lower bound asks for (`fuse_depth_lower_bound` puts its
environment hypothesis on the fuse topology alone), and it is the most one can
hope for: for an arbitrary correlation relation the events added by a completion
may change rows beyond the budget, in which case no completion satisfies the
`Depth` rule.

The protocol's delivery event is `deliverSlow`. Fast deliveries are permitted
events of the executions (`DeliverFast?` is a local rule), but the protocol's
correctness properties — and hence the lower bound — concern slow deliveries:
fast deliveries are only safe for learners with `seqQuorum`, an assumption the
adversary's environments do not meet.

Correctness (`Protocol.Correct`) is `ThyHBB4C.VM.agreementSlow`, `.livenessOne`
and `.livenessTwoSlow`. For agreement, which must hold without fairness, the
model's `live` designation is first erased (`stripLive`): with nobody live,
`ThyLive` and the forward rules hold vacuously.

What is **not** proved here is `fair_completion` — that every `env` execution
extends to a fair one with a prescribed live set — a nonvacuity theorem about
the protocol. It is the hypothesis `Completion σ T κ` of `hbb4Protocol`, under
which `hbb4_protocol_depth_bound` follows from `fuse_depth_lower_bound`. The
property can only hold when there are finitely many participants and values
(`Vacuity.lean`).

**Caveat.** As stated, `Completion` is false even then (a hand argument, see
`docs/depth-gap.md`, Section 8.6): it quantifies over all sets of *sequential*
participants, and a sequential participant may have skipped an obligation and
then voted in a way that makes it impossible to meet. So the two depth bounds at
the end of this file are vacuous until `Protocol.fair_completion` is restricted
to participants that have followed the protocol so far.
-/

namespace ModalDistribution.LowerBound.HBB4
open ModalDistribution.Logic ModalDistribution.Logic.Formula
open ModalDistribution.Examples
open ModalDistribution.Examples.ThyHBB4C
open ModalDistribution.LowerBound
open scoped Formula PreHistory

variable {S : Signature} {P : Type} [Nonempty P]

/-- The reading of the vocabulary the protocol notion of `Statement.lean` is
stated over: the protocol's delivery is the slow delivery. Formulas built from
either reading coincide definitionally. -/
def _root_.ModalDistribution.Examples.ThyHBB4C.ProtocolSignature.toBase
    (σ : ThyHBB4C.ProtocolSignature S) : ThyHBB4.ProtocolSignature S where
  liveSymb := σ.liveSymb
  correlationSymb := σ.correlationSymb
  proposeSymb := σ.proposeSymb
  echoSymb := σ.echoSymb
  voteSymb := σ.voteSymb
  deliverSymb := σ.deliverSlowSymb

/-- Proposals are distinct from the protocol's own events. -/
structure DistinctSymbols (σ : ProtocolSignature S) : Prop where
  propose_ne_echo : σ.proposeSymb ≠ σ.echoSymb
  propose_ne_vote : ∀ n, σ.proposeSymb ≠ σ.voteSymb n
  propose_ne_deliverSlow : σ.proposeSymb ≠ σ.deliverSlowSymb
  propose_ne_deliverFast : σ.proposeSymb ≠ σ.deliverFastSymb

variable (σ : ProtocolSignature S)

/-- The environment assumptions: the environment rules and causal monotonicity. -/
def Env (M : Model S P) : Prop := EnvRules M σ ∧ CausalMonotonicity M σ

/-- Fairness: the liveness theory and the forward rules. -/
def Fair (M : Model S P) : Prop := (M ⊨ᵀ ThyLive σ.liveSymb) ∧ ForwardRules M σ

variable {σ}

/-! ## Satisfaction of the rule bodies is local -/

/-- A quorum of participants each with an event `E` in the past of `w`. -/
def HasCert (T : Topology S P) (l : S.Value) (w : World P S.EventType) (E : S.EventType) : Prop :=
  ∃ O ∈ (T l).quorums, ∀ p ∈ O, ∃ t ∈ w.time, t.place = p ∧ t.event = .some E

theorem ofEvent_iff' {M : Model S P} {t : World P S.EventType} {E : S.EventType} :
    (⟪t⟫ ⊨[M] Formula.ofEvent E) ↔ t.event = .some E ∧ t ∈ M.history.val := ofEvent_iff

/-- At a possible world, events of the past are in the history. -/
theorem past_mem {M : Model S P} {w t : World P S.EventType} (hw : w.time ⪯ M.history.val)
    (ht : t ≪ w) : t ∈ M.history.val := by
  rcases (PreHistory.happensBeforeEq_iff _ _).1 hw with hlt | heq
  · exact History.subset_of_happensBefore (H := M.history) hlt t ht
  · rw [← heq]; exact ht

theorem observed_iff {M : Model S P} {w : World P S.EventType} (hw : w.time ⪯ M.history.val)
    (E : S.EventType) :
    (⟪w⟫ ⊨[M] ♢ᶠ↓[[]] (Formula.ofEvent E)) ↔ ∃ t ∈ w.time, t.event = .some E := by
  rw [← observedAt_iff]
  constructor
  · rintro ⟨t, ht, hs⟩; exact ⟨t, ht, (ofEvent_iff.mp hs).1⟩
  · rintro ⟨t, ht, he⟩; exact ⟨t, ht, ofEvent_iff.mpr ⟨he, past_mem hw ht⟩⟩

theorem cert_iff {M : Model S P} {w : World P S.EventType} (hw : w.time ⪯ M.history.val)
    (l : S.Value) (E : S.EventType) :
    (⟪w⟫ ⊨[M] □ᶠ↓[[l]] (Formula.ofEvent E)) ↔ HasCert M.learner l w E := by
  rw [quorum_exists_iff]
  constructor
  · rintro ⟨O, hO, h⟩
    refine ⟨O, hO, fun p hp => ?_⟩
    obtain ⟨u, hu, hup, hs⟩ := h p hp
    exact ⟨u, hu, hup, (ofEvent_iff.mp hs).1⟩
  · rintro ⟨O, hO, h⟩
    refine ⟨O, hO, fun p hp => ?_⟩
    obtain ⟨u, hu, hup, he⟩ := h p hp
    exact ⟨u, hu, hup, ofEvent_iff.mpr ⟨he, past_mem hw hu⟩⟩

theorem past_iff {M : Model S P} {w : World P S.EventType} (hw : w.time ⪯ M.history.val)
    (E : S.EventType) :
    (⟪w⟫ ⊨[M] ↓ᶠ (Formula.ofEvent E)) ↔ ∃ t ∈ w.time, t.place = w.place ∧ t.event = .some E := by
  rw [Sat.past]
  constructor
  · rintro ⟨t, ht, htp, hs⟩; exact ⟨t, ht, htp, (ofEvent_iff.mp hs).1⟩
  · rintro ⟨t, ht, htp, he⟩; exact ⟨t, ht, htp, ofEvent_iff.mpr ⟨he, past_mem hw ht⟩⟩

theorem seqEchoes_iff {M : Model S P} {w : World P S.EventType} (hw : w.time ⪯ M.history.val)
    (v : S.Value) :
    (⟪w⟫ ⊨[M] σ.seqEchoes v) ↔ ∀ q, isSequential (Event := S.EventType) q w.time →
      ∃ t ∈ w.time, t.place = q ∧ t.event = .some ⟨σ.echoSymb, [v]⟩ := by
  rw [sequentialEchoes_iff]
  constructor
  · intro h q hq
    obtain ⟨t, ht, htq, hs⟩ := h q hq
    exact ⟨t, ht, htq, (ofEvent_iff.mp hs).1⟩
  · intro h q hq
    obtain ⟨t, ht, htq, he⟩ := h q hq
    exact ⟨t, ht, htq, ofEvent_iff.mpr ⟨he, past_mem hw ht⟩⟩

theorem correlated_corrOf {M : Model S P} (w : World P S.EventType) (a b : S.Value) :
    Correlated M σ.correlationSymb w a b ↔ corrOf σ.toBase M w.place w.time a b := Iff.rfl

/-- **Locality of the backward rules.** If every non-proposal event of `M` occurs
in some model of the backward rules with the same topology and correlation, then
`M` is a model of the backward rules. -/
theorem backwardRules_of_cover (hdist : DistinctSymbols σ) (M : Model S P)
    (h : ∀ w ∈ M.history.val, ∀ E : S.EventType, w.event = .some E → E.sym ≠ σ.proposeSymb →
      ∃ N : Model S P, BackwardRules N σ ∧ N.learner = M.learner ∧
        corrOf σ.toBase N = corrOf σ.toBase M ∧ w ∈ N.history.val) :
    BackwardRules M σ := by
  -- the model covering an event satisfied at a world
  have get : ∀ {w : World P S.EventType} {E : S.EventType}, (⟪w⟫ ⊨[M] Formula.ofEvent E) →
      E.sym ≠ σ.proposeSymb →
      ∃ N : Model S P, BackwardRules N σ ∧ N.learner = M.learner ∧
        corrOf σ.toBase N = corrOf σ.toBase M ∧ w.time ⪯ N.history.val ∧
        (⟪w⟫ ⊨[N] Formula.ofEvent E) := by
    intro w E hs hne
    obtain ⟨hev, hmem⟩ := ofEvent_iff.mp hs
    obtain ⟨N, hN, hT, hκ, hw⟩ := h w hmem E hev hne
    exact ⟨N, hN, hT, hκ, N.time_le_of_mem hw, ofEvent_iff.mpr ⟨hev, hw⟩⟩
  have corr : ∀ {N : Model S P}, corrOf σ.toBase N = corrOf σ.toBase M →
      ∀ (w : World P S.EventType) (a b : S.Value),
      Correlated N σ.correlationSymb w a b ↔ Correlated M σ.correlationSymb w a b := by
    intro N hκ w a b
    rw [correlated_corrOf, correlated_corrOf, hκ]
  exact {
    echo? := by
      intro w hw v hs
      obtain ⟨N, hN, _, _, hwN, hsN⟩ := get hs hdist.propose_ne_echo.symm
      exact (observed_iff hw _).mpr ((observed_iff hwN _).mp (hN.echo? hwN hsN))
    vote0? := by
      intro w hw l v hs
      obtain ⟨N, hN, hT, hκ, hwN, hsN⟩ := get hs (hdist.propose_ne_vote 0).symm
      rcases hN.vote0? hwN hsN with hc | ⟨s, m, hls, ho⟩
      · exact Or.inl ((cert_iff hw _ _).mpr (hT ▸ (cert_iff hwN _ _).mp hc))
      · exact Or.inr ⟨s, m, (corr hκ w l s).mp hls,
          (observed_iff hw _).mpr ((observed_iff hwN _).mp ho)⟩
    voteN? := by
      intro w hw l v n hs
      obtain ⟨N, hN, hT, _, hwN, hsN⟩ := get hs (hdist.propose_ne_vote (n + 1)).symm
      exact (cert_iff hw _ _).mpr (hT ▸ (cert_iff hwN _ _).mp (hN.voteN? hwN hsN))
    deliverSlow? := by
      intro w hw l v hs
      obtain ⟨N, hN, hT, _, hwN, hsN⟩ := get hs hdist.propose_ne_deliverSlow.symm
      exact (cert_iff hw _ _).mpr (hT ▸ (cert_iff hwN _ _).mp (hN.deliverSlow? hwN hsN))
    deliverFast? := by
      intro w hw l v hs
      obtain ⟨N, hN, _, _, hwN, hsN⟩ := get hs hdist.propose_ne_deliverFast.symm
      exact (seqEchoes_iff hw v).mpr ((seqEchoes_iff hwN v).mp (hN.deliverFast? hwN hsN))
    echoNE := by
      intro w hw v u hs hpast
      obtain ⟨N, hN, _, _, hwN, hsN⟩ := get hs hdist.propose_ne_echo.symm
      exact hN.echoNE hwN hsN ((past_iff hwN _).mpr ((past_iff hw _).mp hpast))
    voteNE := by
      intro w hw l b v u n hs hpast hlb hne
      obtain ⟨N, hN, _, hκ, hwN, hsN⟩ := get hs (hdist.propose_ne_vote n).symm
      obtain ⟨c, m, hm, hlc, ho⟩ := hN.voteNE hwN hsN
        ((past_iff hwN _).mpr ((past_iff hw _).mp hpast)) ((corr hκ w l b).mpr hlb) hne
      exact ⟨c, m, hm, (corr hκ w l c).mp hlc,
        (observed_iff hw _).mpr ((observed_iff hwN _).mp ho)⟩ }

/-! ## Erasing the live designation -/

variable (σ)

/-- The model with nobody live. -/
def stripLive (M : Model S P) : Model S P :=
  { M with predInterp := fun p h => fun x => x ∈ M.predInterp p h ∧ x ≠ ⟨σ.liveSymb, []⟩ }

variable {σ}

theorem stripLive_corrOf (M : Model S P) : corrOf σ.toBase (stripLive σ M) = corrOf σ.toBase M := by
  funext p h a b
  apply propext
  show (⟨σ.correlationSymb, [a, b]⟩ : S.AtomicPredType) ∈ M.predInterp p h ∧
      (⟨σ.correlationSymb, [a, b]⟩ : S.AtomicPredType) ≠ ⟨σ.liveSymb, []⟩ ↔
    (⟨σ.correlationSymb, [a, b]⟩ : S.AtomicPredType) ∈ M.predInterp p h
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, fun e => absurd (congrArg Signature.AtomicPred.args e) (by simp)⟩

theorem stripLive_correlated (M : Model S P) (s : S.PredSymb) (w : World P S.EventType)
    (a b : S.Value) : Correlated (stripLive σ M) s w a b ↔ Correlated M s w a b := by
  show (⟨s, [a, b]⟩ : S.AtomicPredType) ∈ M.predInterp w.place w.time ∧
      (⟨s, [a, b]⟩ : S.AtomicPredType) ≠ ⟨σ.liveSymb, []⟩ ↔
    (⟨s, [a, b]⟩ : S.AtomicPredType) ∈ M.predInterp w.place w.time
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, fun e => absurd (congrArg Signature.AtomicPred.args e) (by simp)⟩

theorem stripLive_correlated_eq (M : Model S P) (s : S.PredSymb) :
    Correlated (stripLive σ M) s = Correlated M s := by
  funext w a b
  exact propext (stripLive_correlated M s w a b)

theorem stripLive_not_live (M : Model S P) (w : World P S.EventType) :
    ¬ (⟪w⟫ ⊨[stripLive σ M] σ.live) := by
  rintro ⟨_, h⟩
  exact h rfl

theorem stripLive_thyLive (M : Model S P) :
    Theory.Valid (M := stripLive σ M) (ThyLive σ.liveSymb) := by
  intro ax hax w _
  rcases hax with rfl | rfl | ⟨ls, φ, _, rfl⟩ | ⟨ls, φ, _, rfl⟩
  · show ⟪w⟫ ⊨[stripLive σ M] ((Formula.predicate0 σ.liveSymb) ⇔ᶠ ⤒ᶠ (Formula.predicate0 σ.liveSymb))
    apply Sat.and_intro
    · apply Sat.imp_intro
      intro h
      exact absurd h (stripLive_not_live M w)
    · apply Sat.imp_intro
      intro h
      exact absurd ((Sat.atEnd _ _ _).mp h) (stripLive_not_live M _)
  · apply Sat.imp_intro
    intro h
    exact absurd h (stripLive_not_live M w)
  · apply Sat.imp_intro
    intro _
    apply Sat.imp_intro
    intro h
    exact absurd h (stripLive_not_live M w)
  · apply Sat.imp_intro
    intro _
    apply Sat.imp_intro
    intro h
    exact absurd h (stripLive_not_live M w)

/-- With nobody live, `↕(live ∧ φ)` never holds. -/
theorem stripLive_not_sometime_live (M : Model S P) (w : World P S.EventType) (φ : Formula S) :
    ¬ (⟪w⟫ ⊨[stripLive σ M] ↕ᶠ (σ.live ∧ᶠ φ)) := by
  intro h
  obtain ⟨t, _, _, hs⟩ := (Sat.sometime _ w _).mp h
  exact stripLive_not_live M t ((Sat.and _ t _ _).mp hs).1

theorem stripLive_forward (M : Model S P) : ForwardRules (stripLive σ M) σ where
  echo! := by intro w _ v h; exact absurd h (stripLive_not_sometime_live M w _)
  vote0E! := by intro t _ l v h _ _; exact absurd h (stripLive_not_live M t)
  vote0V! := by intro t _ l s v h _ _ _; exact absurd h (stripLive_not_live M t)
  voteN! := by intro t _ l v n _ h _ _; exact absurd h (stripLive_not_live M t)
  deliverSlow! := by intro w _ l v h; exact absurd h (stripLive_not_sometime_live M w _)
  deliverFast! := by intro w _ l v h; exact absurd h (stripLive_not_sometime_live M w _)

theorem stripLive_maxDepth (M : Model S P) (l : S.Value) :
    maxDepth (stripLive σ M) (Correlated (stripLive σ M) σ.correlationSymb) l =
      maxDepth M (Correlated M σ.correlationSymb) l := by
  rw [stripLive_correlated_eq]
  apply Nat.le_antisymm
  · exact le_maxDepth (M := M) (maxDepth_attained (stripLive σ M) _ l)
  · exact le_maxDepth (M := stripLive σ M) (maxDepth_attained M _ l)

theorem stripLive_backward (hdist : DistinctSymbols σ) {M : Model S P}
    (h : BackwardRules M σ) : BackwardRules (stripLive σ M) σ :=
  backwardRules_of_cover hdist _ fun _ hw _ _ _ => ⟨M, h, rfl, (stripLive_corrOf M).symm, hw⟩

theorem stripLive_env {M : Model S P} (h : Env σ M) : Env σ (stripLive σ M) := by
  refine ⟨{
    depthBound_dominates := fun l => by rw [stripLive_maxDepth]; exact h.1.depthBound_dominates l
    correlationSeq := ?_
    correlationSymm := ?_
    correlationTrans := ?_
    correlationPast := ?_ }, ?_⟩
  · intro w hw a b hab
    exact h.1.correlationSeq hw ((stripLive_correlated M _ w a b).mp hab)
  · intro w hw a b hab
    rw [stripLive_correlated] at hab ⊢
    exact h.1.correlationSymm hw hab
  · intro w hw a b c h1 h2
    rw [stripLive_correlated] at h1 h2 ⊢
    exact h.1.correlationTrans hw h1 h2
  · intro w hw a b hab u hu hp
    rw [stripLive_correlated] at hab ⊢
    exact h.1.correlationPast hw hab hu hp
  · intro w hw a b hab u hu
    rw [stripLive_correlated] at hab ⊢
    exact h.2 hw hab hu

/-- The three groups of rules, `ThyLive` and causal monotonicity make a
`ThyHBB4C.ProtocolVM` model. -/
theorem toVM {M : Model S P} (hb : BackwardRules M σ) (he : Env σ M) (hf : Fair σ M) :
    ProtocolVM M σ :=
  ProtocolCM.toVM
    { toBackwardRules := hb, toEnvRules := he.1, toForwardRules := hf.2, thyLive := hf.1,
      causalMonotone := he.2 }

/-! ## The protocol -/

/-- The fair-completion property on the topology `T` and correlation relation `κ`,
assumed: every execution on `(T, κ)` meeting the environment assumptions extends,
for any set `Live` of participants sequential in it, to a fair execution meeting
them in which exactly `Live` is live, only `Live` acts further, and nothing new is
proposed. -/
def Completion (σ : ThyHBB4C.ProtocolSignature S) (T : Topology S P) (κ : Correlation S P) :
    Prop :=
  ∀ M : Model S P, BackwardRules M σ → Env σ M → M.learner = T → corrOf σ.toBase M = κ →
    ∀ Live : Set P, (∀ p ∈ Live, isSequential (Event := S.EventType) p M.history.val) →
    ∃ M' : Model S P, BackwardRules M' σ ∧ Fair σ M' ∧ Env σ M' ∧
      M'.learner = M.learner ∧ corrOf σ.toBase M' = corrOf σ.toBase M ∧
      (∀ p h, IsLive σ.toBase M' p h ↔ p ∈ Live) ∧
      M.history.val ⊆ M'.history.val ∧
      ∀ w ∈ M'.history.val, w ∉ M.history.val →
        w.place ∈ Live ∧ ∀ v : S.Value, w.event ≠ .some ⟨σ.proposeSymb, [v]⟩

variable (σ)

/-- **`ThyHBB4C` on `(T, κ)` as a protocol**, given its fair-completion property
there. -/
def hbb4Protocol (hdist : DistinctSymbols σ) (T : Topology S P) (κ : Correlation S P)
    (hcomp : Completion σ T κ) : Protocol S P σ.toBase where
  executions := fun M => BackwardRules M σ
  env := fun M => Env σ M ∧ M.learner = T ∧ corrOf σ.toBase M = κ
  fair := Fair σ
  fair_sequential := by
    intro M hf p hl
    have hax := thyLive_liveSeq hf.1 (t := (p, †, M.history.val)) (PreHistory.happensBeforeEq_refl _)
    have hs := Sat.imp_elim M (p, †, M.history.val) hax hl
    exact (Sat.seq M _).mp hs
  fair_observes := by
    intro M hf p hl w hw E hE hlw
    have hax := thyLive_knowledgeDiamond hf.1 [] (Formula.ofEvent E) (KnowledgeBody.event E)
      (t := (p, †, M.history.val)) (PreHistory.happensBeforeEq_refl _)
    have hprem : ⟪(p, †, M.history.val)⟫ ⊨[M] ⤒ᶠ (♢ᶠ↓[[]] ((Formula.predicate0 σ.liveSymb) ∧ᶠ Formula.ofEvent E)) := by
      apply (Sat.atEnd M _ _).mpr
      apply observedAt_iff.mp
      exact ⟨w, hw, Sat.and_intro M w hlw (ofEvent_iff.mpr ⟨hE, hw⟩)⟩
    have h1 := Sat.imp_elim M _ hax hprem
    have h2 := Sat.imp_elim M _ h1 hl
    obtain ⟨e, he, hep, hs⟩ := (Sat.sometime M _ _).mp h2
    exact ⟨e, he, hep, observedAt_iff.mpr hs⟩
  local_closure := by
    intro M h
    refine backwardRules_of_cover hdist M fun w hw E hE _ => ?_
    obtain ⟨N, hN, hT, hκ, hwN⟩ := h w hw E hE
    exact ⟨N, hN, hT, hκ, hwN⟩
  propose_free := by
    intro M M' hM hT hpred w v hev hiff
    have hκ : corrOf σ.toBase M = corrOf σ.toBase M' := by
      funext p h a b
      show ((⟨σ.correlationSymb, [a, b]⟩ : S.AtomicPredType) ∈ M.predInterp p h) =
        ((⟨σ.correlationSymb, [a, b]⟩ : S.AtomicPredType) ∈ M'.predInterp p h)
      rw [hpred]
    refine backwardRules_of_cover hdist M' fun t ht E hE hsym => ⟨M, hM, hT.symm, hκ, ?_⟩
    rcases (hiff t).mp ht with ht | rfl
    · exact ht
    · exfalso
      rw [hev] at hE
      exact hsym (congrArg Signature.Event.sym (MaybeEvent.some.inj hE)).symm
  fair_completion := by
    intro M hM henv Live hLive
    obtain ⟨M', hM', hfair, henv', hT, hκ, hlive, hsub, hnew⟩ :=
      hcomp M hM henv.1 henv.2.1 henv.2.2 Live hLive
    exact ⟨M', hM', hfair, ⟨henv', hT.trans henv.2.1, hκ.trans henv.2.2⟩, hT, hκ, hlive, hsub,
      hnew⟩

/-- `ThyHBB4C` is correct in the sense of `Protocol.Correct`. -/
theorem hbb4Protocol_correct (hdist : DistinctSymbols σ) (T : Topology S P)
    (κ : Correlation S P) (hcomp : Completion σ T κ) :
    (hbb4Protocol σ hdist T κ hcomp).Correct := by
  refine ⟨?_, ?_, ?_⟩
  · -- Agreement, via the live-free model
    intro M hb henv a b v u hab hv hu
    have hVM := toVM (stripLive_backward hdist hb) (stripLive_env henv.1)
      ⟨stripLive_thyLive M, stripLive_forward M⟩
    have hab' : ∀ p, Correlated (stripLive σ M) σ.correlationSymb
        (finalWorld (stripLive σ M) p) a b :=
      fun p => (stripLive_correlated M _ _ a b).mpr (hab p)
    have hv' : Occurs (stripLive σ M) (σ.deliverSlow a v) := by
      obtain ⟨e, he, hs⟩ := hv
      exact ⟨e, he, ofEvent_transfer hs he⟩
    have hu' : Occurs (stripLive σ M) (σ.deliverSlow b u) := by
      obtain ⟨e, he, hs⟩ := hu
      exact ⟨e, he, ofEvent_transfer hs he⟩
    exact ThyHBB4C.VM.agreementSlow hVM hab' hv' hu'
  · intro M hb henv hfair l v hQ hU hO p hp
    exact ThyHBB4C.VM.livenessOne (toVM hb henv.1 hfair) hQ hU hO p hp
  · intro M hb henv hfair a b v hC hQ hD p hp
    exact ThyHBB4C.VM.livenessTwoSlow (toVM hb henv.1 hfair) hC hQ hD p hp

/-- The environment assumptions of `ThyHBB4C` with budget at least `B` hold in every
model with `correlationSeq`, a coherent correlation relation and realized depth at
most `B`. -/
theorem env_of_budget {B : Nat} (hbudget : ∀ l, B ≤ σ.depthBound l) (M : Model S P)
    (hE : EnvOK σ.toBase M) (hC : Coherent σ.toBase M) (hD : DepthLE σ.toBase M B) :
    Env σ M :=
  ⟨{ depthBound_dominates := fun l => Nat.le_trans (hD l) (hbudget l)
     correlationSeq := hE
     correlationSymm := hC.symm
     correlationTrans := hC.trans
     correlationPast := hC.past },
   fun {_} hw {_ _} h {_} hu => hC.mono hw h hu⟩

/-- **Depth lower bound for `ThyHBB4C`.** Let `π` be fuse parameters with `B + 1`
fuses, `B ≥ 1`, and let `ThyHBB4C` have a depth budget of at least `B` and the
fair-completion property on the fuse topology `(π.T, π.κ)`. Then in every
execution on that topology meeting the environment assumptions, every honest
`Q`-only slow delivery for `L = π.g 0` has causal depth at least `B + 2`.

Under `correlationSeq` one of the `B + 1` fuses stays sequential, so the realized
depth is at most `B` (`Params.depthLE_of_envOK`) and the budget covers it.
`ThyHBB4C` itself delivers there at depth `B + 4` (propose, echo, `B + 1` vote
ranks, deliver). -/
theorem hbb4_protocol_depth_bound (hdist : DistinctSymbols σ) (π : Params S P)
    (B : Nat) (hB : 1 ≤ B) (hπ : π.D = B + 1) (hbudget : ∀ l, B ≤ σ.depthBound l)
    (hcomp : Completion σ π.T π.κ) :
    ∀ M ∈ (hbb4Protocol σ hdist π.T π.κ hcomp).executionsOn π.T π.κ,
      ∀ d ∈ M.history.val, ∀ v : S.Value,
        (⟪d⟫ ⊨[M] σ.deliverSlow (π.g 0) v) → UsesOnly π.Q d → HonestCone d →
        B + 2 ≤ worldDepth d := by
  intro M hM d hd v hdel hu hh
  have h := fuse_depth_lower_bound (hbb4Protocol σ hdist π.T π.κ hcomp)
    (hbb4Protocol_correct σ hdist π.T π.κ hcomp) π (by omega)
    (fun N hT hκ hE hC hD =>
      ⟨env_of_budget σ hbudget N hE hC (fun l => by have := hD l; omega), hT, hκ⟩)
    (fun _ h => h.1.1.correlationSeq) M hM d hd v hdel hu hh
  omega

/-- The same with a proposal: in branches where everything the deliverer does
follows a proposal, the bound is `B + 3`, one less than `ThyHBB4C`'s `B + 4`. -/
theorem hbb4_protocol_depth_bound_proposal (hdist : DistinctSymbols σ) (π : Params S P)
    (B : Nat) (hB : 1 ≤ B) (hπ : π.D = B + 1) (hbudget : ∀ l, B ≤ σ.depthBound l)
    (hcomp : Completion σ π.T π.κ) :
    ∀ M ∈ (hbb4Protocol σ hdist π.T π.κ hcomp).executionsOn π.T π.κ,
      ∀ d ∈ M.history.val, ∀ v : S.Value,
        (⟪d⟫ ⊨[M] σ.deliverSlow (π.g 0) v) → UsesOnly π.Q d → HonestCone d →
        AfterProposal σ.toBase d → B + 3 ≤ worldDepth d := by
  intro M hM d hd v hdel hu hh ha
  have h := fuse_depth_lower_bound_proposal (hbb4Protocol σ hdist π.T π.κ hcomp)
    (hbb4Protocol_correct σ hdist π.T π.κ hcomp) π (by omega)
    (fun N hT hκ hE hC hD =>
      ⟨env_of_budget σ hbudget N hE hC (fun l => by have := hD l; omega), hT, hκ⟩)
    (fun _ h => h.1.1.correlationSeq) M hM d hd v hdel hu hh ha
  omega

end ModalDistribution.LowerBound.HBB4
